import Blanc.Lift.CheckFast
import Blanc.Lift.LogStep
import Blanc.Lift.SpineCall

/-! # Small lifted programs

`example`s only, so this module declares nothing. Each exercises a rule that no registered
certificate needs: the zero test of `checkNode` (`nextFrames`), and two walks that carry the logs
from a frame's start to its end, one through a `LOG1` to a `RETURN` and one through a `STATICCALL`
and a `LOG0` to a `STOP`. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The shape of solc's legacy `try`/`catch` in 22 bytes (the producer's output for
`scripts/lift/test-zero-tests.py`). The call value is tested at `0x05`. Zero jumps to `0x09` with
one word on the stack; a nonzero word goes there with two. `0x09` tests the word again, and the
side for a nonzero word pops two words, so on the jump's side it must be known to be dead. -/
example : Cert.check
    ⟨#[0x34, 0x80, 0x15, 0x60, 0x09, 0x57, 0x60, 0x63, 0x90, 0x5b, 0x80, 0x15, 0x60, 0x14, 0x57,
      0x90, 0x50, 0x50, 0x00, 0xfe, 0x5b, 0x00]⟩
    [(⟨0x0, [], 0⟩,
      .next (.plain .callvalue) (.next (.plain (.dup 0)) (.next (.plain .iszero)
        (.next (.push [0x09] (by decide)) (.branch
          (.next (.push [0x63] (by decide)) (.next (.plain (.swap 0))
            (.dest (.next (.plain (.dup 0)) (.next (.plain .iszero)
              (.next (.push [0x14] (by decide)) (.branch
                (.next (.plain (.swap 0)) (.next (.plain .pop) (.next (.plain .pop) (.last .stop))))
                (.dest (.last .stop)))))))))
          (.dest (.next (.plain (.dup 0)) (.next (.plain .iszero)
            (.next (.push [0x14] (by decide)) (.branch .undefined (.dest (.last .stop))))))))))))] = true := by
  decide +kernel

/-- A zero test that jumps back to an entry whose frame keeps the zero (`--zero-tests`, same
test file): a nonzero word does not jump, so `checkNode` does not ask
its frame to match. -/
example : Cert.check ⟨#[0x5f, 0x5b, 0x50, 0x34, 0x80, 0x15, 0x60, 0x01, 0x57, 0x00]⟩
    [(⟨0x0, [], 0⟩, .next (.push [] (by decide)) (.dest (.next (.plain .pop)
        (.next (.plain .callvalue) (.next (.plain (.dup 0)) (.next (.plain .iszero)
          (.next (.push [0x01] (by decide)) (.branchTo (.last .stop) 1)))))))),
      (⟨0x1, [.const 0], 0⟩, .dest (.next (.plain .pop)
        (.next (.plain .callvalue) (.next (.plain (.dup 0)) (.next (.plain .iszero)
          (.next (.push [0x01] (by decide)) (.branchTo (.last .stop) 1)))))))] = true := by
  decide +kernel

/-- A frame that logs the word `7` as its one topic, with the first 32 bytes of its memory as data,
and returns nothing: once it finishes, its logs are the ones it started with and that entry. -/
example {c : Cert} {F : Frame.Run.Node} {mem : Memory}
    (hs : SFunc.RunPrefix c F (.next (.push [0x07] (by decide)) (.next (.push [0x20] (by decide))
      (.next (.push [0x00] (by decide)) (.next (.plain (.log 1)) (.next (.push [0x00] (by decide))
        (.next (.push [0x00] (by decide)) (.last .return_))))))) none)
    (hst : F.start.state.stack = []) (hm : F.start.state.memory.ByteEq mem)
    (fin : Frame.rawFinished F.exit = true) :
    ∃ out st, F.exit = .ok (.finished out st) ∧ st.substate.logs = F.start.state.substate.logs ++
      [⟨F.start.context.recipient, [Bytes.toU256 [0x07]],
        (mem.read (Bytes.toU256 [0x00]).toNat (Bytes.toU256 [0x20]).toNat).1⟩] := by
  suffices walk : ∀ x, SFunc.RunPrefix c x _ none → x.start.context = F.start.context →
      x.start.state.stack = [] → x.start.state.memory.ByteEq mem →
      x.start.state.world = F.start.state.world →
      WithLogs F.start.state.substate.logs (Ends F _) x none from
    walk F hs rfl hst hm rfl rfl List.suffix_rfl fin
  clear hs hst hm
  intro x hs hc hst hm hw
  iterate 3 step_spine
  refine cpsPre_log_entry (topics := [_]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  iterate 2 step_spine
  intro hl
  exact Ends.returned hs hst hm hw fun st hx _ hsub => ⟨_, st, hx, by rw [hsub, hl]⟩

/-- A frame that makes a static call, logs an entry with no topic and stops: once it finishes, its
logs are the ones it started with and that entry. Nothing is assumed of the code it calls. -/
example {c : Cert} {F : Frame.Run.Node} {gas target ii size oi os : U256}
    (hs : SFunc.RunPrefix c F (.next (.message .staticcall) (.next (.push [0x20] (by decide))
      (.next (.push [0x00] (by decide)) (.next (.plain (.log 0)) (.last .stop))))) none)
    (hst : F.start.state.stack = [gas, target, ii, size, oi, os])
    (rules : F.start.context.block.rules.stateGas = none)
    (fin : Frame.rawFinished F.exit = true) :
    ∃ data st, F.exit = .ok (.finished [] st) ∧ st.substate.logs = F.start.state.substate.logs ++
      [⟨F.start.context.recipient, [], data⟩] := by
  cases hs with
  | cut hop last =>
    exact Ends.last (F := F) (e := none) last
      (not_finish_of_op hop fun _ h => by cases h) List.suffix_rfl fin
  | @next _ nx _ _ _ hop _ next _ hs =>
    obtain ⟨flag, hst⟩ : ∃ flag, nx.start.state.stack = [flag] := by
      rcases staticCallNode_effects hop next rules hst with ⟨h, -⟩ | ⟨_, -, -, -, -, -, -, -, h, -⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    suffices walk : ∀ x, SFunc.RunPrefix c x _ none → x.start.context = F.start.context →
        x.start.state.stack = [flag] →
        WithLogs F.start.state.substate.logs (Ends F _) x none from
      WithLogs.staticcall hop rules next (Ends.cons next)
        (walk nx hs (parentNext_context next).1 hst) rfl List.suffix_rfl fin
    clear hs hst
    intro x hs hc hst
    have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
    have hw : x.start.state.world = x.start.state.world := rfl
    iterate 2 step_spine
    refine cpsPre_log_entry (topics := []) hs hc hst rfl hm hw ?_
    intro nx hs _ _ _ _ hl
    exact Ends.stopped hs fun hx => ⟨_, _, hx, hl⟩

end Blanc.Lift

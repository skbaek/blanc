import Blanc.Lift.CallDataTrackStep
import Blanc.Lift.SpinePred

/-! # The message at a checked call

The four header bytes can be known even when the size is not. A short payload receives the
corresponding initial bytes. A first argument is reported only when all 32 argument bytes are
known to fit. The recipient and argument reports record masked storage reads.
-/

namespace Blanc.Lift.CallDataTrack

open Jaune

structure Report where
  header : Bytes
  size : Option U256
  argumentSlot : Option U256
  recipientSlot : Option U256

def Report.Matches (r : Report) (s : Frame.Running) (call : CallContext) : Prop :=
  call.calldata.take 4 = r.header.take call.calldata.length ∧
    (∀ size, r.size = some size → call.calldata.length = size.toNat) ∧
    (∀ k, r.argumentSlot = some k →
      Bytes.toU256 ((call.calldata.drop 4).take 32) =
        (storageAt s.context.recipient s.state).get k &&& addressMask) ∧
    (∀ k, r.recipientSlot = some k →
      call.recipient =
        ((storageAt s.context.recipient s.state).get k &&& addressMask).toAddress)

def Value.argSlot : Value → Option U256
  | .addressSlot k => some k
  | _ => none

private theorem Value.argSlot_eq {v : Value} {k : U256} (h : v.argSlot = some k) :
    v = .addressSlot k := by
  cases v <;> simp only [Value.argSlot, reduceCtorEq, Option.some.injEq] at h
  subst k
  rfl

/-- The packet must start exactly at the pointer whose header write was tracked. -/
def Packet.report (p : Packet) : Option Report := do
  let head ← p.header
  if atWord p.stack 3 = .relative 0 then
    let size := match atWord p.stack 4 with
      | .constant sz => some sz
      | _ => none
    let arg := match size with
      | some sz => if 36 ≤ sz.toNat then p.argument.argSlot else none
      | none => none
    some ⟨head, size, arg, (atWord p.stack 1).argSlot⟩
  else none

private theorem take_call_header (m : Memory) (off sz : Nat) :
    (m.read off sz).1.take 4 = (m.read off 4).1.take sz := by
  simp only [Memory.read_eq_map, ← List.map_take, List.take_range, Nat.min_comm]

private theorem take_call_argument (m : Memory) (off sz : Nat) (h : 36 ≤ sz) :
    Bytes.toU256 (((m.read off sz).1.drop 4).take 32) = m.wordAt (off + 4) := by
  have hs : sz = 4 + (32 + (sz - 36)) := by omega
  conv => lhs; rw [hs]
  rw [Memory.read_append, List.drop_left' (Memory.read_length _ _ _), Memory.read_append,
    List.take_left' (Memory.read_length _ _ _)]
  rfl

theorem Packet.report_sound {p : Packet} {r : Report} {s : Frame.Running}
    {frame : Frame} {pending : Pending}
    (hm : p.Matches s.context.recipient s.state) (hr : p.report = some r)
    (hn : s.context.block.rules.stateGas = none)
    (hspawn : MessageOp.step s.context s.state .call = .spawn frame pending) :
    r.Matches s frame.message.context := by
  obtain ⟨g, target, value, input, len, oi, ol, rest, hstack⟩ := call_spawn_stack hn hspawn
  have hstart := hm.1 3 input (hstack ▸ rfl)
  have htarget := hm.1 1 target (hstack ▸ rfl)
  have hsize := hm.1 4 len (hstack ▸ rfl)
  obtain ⟨_, _, hrecipient, _, _, _, hcd⟩ := call_spawn_message hstack hn hspawn
  unfold Packet.report at hr
  cases hh : p.header with
  | none => simp only [hh, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at hr
  | some bs =>
    simp only [hh, Option.bind_eq_bind, Option.bind_some] at hr
    split at hr
    · rename_i hstart'
      rw [hstart'] at hstart
      have heq : input = s.state.memory.wordAt 64 := by
        have e := hstart.2
        rwa [U256.add_zero] at e
      cases hr
      unfold Report.Matches
      rw [hcd, heq, Memory.read_length]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [take_call_header, (hm.2.1 _ hh).2]
      · intro k hk
        cases hv : atWord p.stack 4 <;> simp only [hv, reduceCtorEq, Option.some.injEq] at hk
        case constant w =>
          rw [hv] at hsize
          exact congrArg U256.toNat (hsize.trans hk)
      · intro k hk
        cases hv : atWord p.stack 4 <;> simp only [hv, reduceCtorEq] at hk
        case constant w =>
          split at hk
          · rename_i hwlen
            rw [hv] at hsize
            have hlen : 36 ≤ len.toNat := by rw [show len = w from hsize]; exact hwlen
            rw [take_call_argument _ _ _ hlen]
            have harg := hm.2.2.1
            rw [Value.argSlot_eq hk] at harg
            exact harg
          · cases hk
      · intro k hk
        rw [hrecipient]
        rw [Value.argSlot_eq hk] at htarget
        exact congrArg U256.toAddress htarget
    · cases hr

end Blanc.Lift.CallDataTrack

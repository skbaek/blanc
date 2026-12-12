import Blanc.Lift.Usdc.Impl.Cert
import Blanc.Lift.SpineArguments
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureDelegate

/-! # The tests on the result of the V2.2 signature delegation -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {fork : Fork} {act : Action} {a : Address} {m : Memory}
  {b c d flag : U256} {rest : List U256}

/-- The two callers test the same library reply. A permit then sets an
allowance. A signed payment returns to the replay and transfer helpers. -/
inductive Resume where
  | permit (rest : List U256)
  | pay (sig hash raw ret : U256) (tail : List U256)

def Resume.stack : Resume → List U256
  | .permit rest => rest
  | .pay sig hash raw ret tail => sig :: hash :: raw :: ret :: tail

def Resume.claim (k : Resume) (F : Frame.Run.Node) (a : Address) (z : Frame.Run.Node) : Prop :=
  match k with
  | .permit _ => Accepted F a
  | .pay _ _ _ _ tail => Accepted F a ∧ z.start.state.stack = tail

def Resume.pick (k : Resume) (grant pay : UInt8 × UInt8) : UInt8 × UInt8 :=
  match k with
  | .permit _ => grant
  | .pay .. => pay

def Resume.positive : Resume → SFunc
  | .permit _ => .branch t_48dd_c9 t_4943_c9
  | .pay .. => .branchTo t_4fa0_c11 4

def Resume.load (k : Resume) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain .mload)
    (.next (tag (k.pick (0x49,0x43) (0x34,0x93))) k.positive))))

def Resume.lengthTest (k : Resume) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop)
    (.next (.plain .pop) (.next (byte 64) (.next (.plain .mload) (.next (.plain .returndatasize)
    (.next (byte 32) (.next (.plain (.dup 1)) (.next (.plain .lt) (.next (.plain .iszero)
    (.next (tag (k.pick (0x48,0xd6) (0x4f,0x99))) (.branch t_48d2_c9 k.load))))))))))))))

def afterDelegate (k : Resume) : SFunc :=
  (.next (.plain .iszero) (.next (.plain (.dup 0)) (.next (.plain .iszero)
    (.next (tag (k.pick (0x48,0xc0) (0x4f,0x83))) (.branch t_48b7_c9 k.lengthTest)))))

variable {k : Resume}

theorem noReturnTable : entriesNoRet cert.prog (List.replicate cert.prog.length false) = true :=
  by decide +kernel

private theorem tests (hs : SFunc.RunSpine cert x (afterDelegate k) (some y))
    (hst : x.start.state.stack = flag :: b :: c :: d :: k.stack)
    (hm : x.start.state.memory.ByteEq m)
    (valid : flag ≠ 0 → 32 ≤ x.start.state.machine.returnData.length →
      m.wordAt (m.wordAt 64).toNat ≠ 0 → Accepted F a) :
    AtReturn (k.claim F a) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  have hs := hs.toPrefix
  unfold afterDelegate at hs
  apply WithReply.here
  generalize x.start.state.machine.returnData = out at valid ⊢
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.toSpine.noRet_some_false noReturnTable rfl).elim
  intro nx success hs hc hst hm hw
  unfold Resume.lengthTest at hs
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.toSpine.noRet_some_false noReturnTable rfl).elim
  intro nx fits hs hc hst hm hw
  unfold Resume.load at hs
  step_spine_all
  have enough : 32 ≤ out.length := by
    have ge := U256.ltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp fits)
    apply Nat.le_of_not_lt
    intro short
    apply ge
    apply U256.lt_of_toNat_lt_toNat
    rw [U256.toNat_toU256_of_lt (by omega)]
    exact short
  have ok := valid (U256.eqCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp success)) enough
  cases k with
  | permit tail =>
    unfold Resume.positive at hs
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro nx _ run _ _ _ _
      exact (run.toSpine.noRet_some_false noReturnTable rfl).elim
    intro nx yes _ _ _ _ _ _ _ _
    exact ok yes
  | pay sig hash raw ret tail =>
    unfold Resume.positive at hs
    refine cpsPre_branchTo hs hc hst hm hw ?_ ?_
    · intro nx _ run _ _ _ _
      exact (run.toSpine.noRet_some_false noReturnTable rfl).elim
    intro n g yes got run context stack memory world _
    cases Option.some.inj (got.symm.trans (show cert.prog[4]? = some t_3493_c4 from rfl))
    have hs := run.toSpine
    unfold t_3493_c4 at hs
    change n.start.state.stack = sig :: hash :: raw :: ret :: tail at stack
    have hc := context
    have hst := stack
    have hm := memory
    have hw := world
    step_spine_all
    intro z eq
    cases Option.some.inj eq
    refine ⟨ok yes, ?_⟩
    rw [hs.ret_tail.1, hst]
    rfl

theorem tested {gas ptr size : U256}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 act)
    (hs : SFunc.RunSpine cert x (.next (.message .delegatecall) (afterDelegate k)) (some y))
    (hst : x.start.state.stack = gas :: usdcSignatureChecker.toU256 :: ptr :: size :: ptr :: 32 ::
      b :: c :: d :: k.stack)
    (hm : x.start.state.memory.ByteEq m) (ptrEq : m.wordAt 64 = ptr)
    (above : 128 ≤ ptr.toNat) (fits : 36 ≤ size.toNat)
    (owner : (m.wordAt (ptr.toNat + 4)).toAddress = a) :
    LocatedReturn F (k.claim F a) x (some y) := by
  intro loc
  cases hs with
  | @next _ n _ _ _ hop run next _ tail =>
    obtain ⟨flag, stack⟩ := NextOp.delegatecall_run_stack hst run
    change AtReturn (k.claim F a) n (some y)
    exact tests tail stack (m := n.start.state.memory) (fun _ => rfl)
      (delegated scope frame guard ((loc F rfl).subset (spine_self_mem x)) hop next hst hm
        ptrEq above fits owner stack)

end Blanc.V4.Usdc.Authorization.Signature

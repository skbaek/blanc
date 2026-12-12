import Blanc.Lift.Usdc.Impl.Cert
import Blanc.Uniswap.V4.Usdc.V22SignatureDelegate

/-! # The tests on the result of the V2.2 signature delegation -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {fork : Fork} {a : Address} {m : Memory}
  {b c d flag : U256} {rest : List U256}

def afterDelegate : SFunc :=
  (.next (.plain .iszero) (.next (.plain (.dup 0)) (.next (.plain .iszero)
    (.next (tag (0x48,0xc0)) (.branch t_48b7_c9 t_48c0_c9)))))

theorem noReturnTable : entriesNoRet cert.prog (List.replicate cert.prog.length false) = true :=
  by decide +kernel

private theorem tests (hs : SFunc.RunSpine cert x afterDelegate (some y))
    (hst : x.start.state.stack = flag :: b :: c :: d :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (valid : flag ≠ 0 → 32 ≤ x.start.state.machine.returnData.length →
      m.wordAt (m.wordAt 64).toNat ≠ 0 → Accepted F a) :
    AtReturn (fun _ => Accepted F a) x (some y) := by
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
  unfold t_48c0_c9 at hs
  step_spine_all
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.toSpine.noRet_some_false noReturnTable rfl).elim
  intro nx fits hs hc hst hm hw
  unfold t_48d6_c9 at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.toSpine.noRet_some_false noReturnTable rfl).elim
  intro nx yes _ _ _ _ _ _ _ _
  refine valid (U256.eqCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp success)) ?_ yes
  have ge := U256.ltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp fits)
  apply Nat.le_of_not_lt
  intro short
  apply ge
  apply U256.lt_of_toNat_lt_toNat
  rw [U256.toNat_toU256_of_lt (by omega)]
  exact short

theorem tested {gas ptr size : U256}
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant)
    (hs : SFunc.RunSpine cert x (.next (.message .delegatecall) afterDelegate) (some y))
    (hst : x.start.state.stack = gas :: usdcSignatureChecker.toU256 :: ptr :: size :: ptr :: 32 ::
      b :: c :: d :: rest)
    (hm : x.start.state.memory.ByteEq m) (ptrEq : m.wordAt 64 = ptr)
    (above : 128 ≤ ptr.toNat) (fits : 36 ≤ size.toNat)
    (owner : (m.wordAt (ptr.toNat + 4)).toAddress = a) :
    LocatedReturn F (fun _ => Accepted F a) x (some y) := by
  intro loc
  cases hs with
  | @next _ n _ _ _ hop run next _ tail =>
    obtain ⟨flag, stack⟩ := NextOp.delegatecall_run_stack hst run
    change AtReturn (fun _ => Accepted F a) n (some y)
    exact tests tail stack (m := n.start.state.memory) (fun _ => rfl)
      (delegated scope frame guard ((loc F rfl).subset (spine_self_mem x)) hop next hst hm
        ptrEq above fits owner stack)

end Blanc.V4.Usdc.Authorization.Signature

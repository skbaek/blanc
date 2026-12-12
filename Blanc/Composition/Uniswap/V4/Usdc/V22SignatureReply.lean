import Blanc.Uniswap.V4.Proof.ManagerRejectsValidation
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureRecovery

/-! # The V2.2 library checks both success and a full ERC-1271 reply -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib

variable {F x y : Frame.Run.Node} {m : Memory}
  {p digest raw ret ptr flag ok z len u v : U256} {rest : List U256}

def Reply (F : Frame.Run.Node) (raw flag ptr : U256) (m : Memory) : Prop :=
  flag ≠ 0 → 32 ≤ (m.wordAt ptr.toNat).toNat →
    (m.wordAt (ptr + 32).toNat).toNat = magic1271 → Approved1271 F raw.toAddress

private theorem magicValue :
    (Bytes.toU256 ([0x16, 0x26, 0xba, 0x7e] ++ List.replicate 28 0)).toNat = magic1271 := by
  exact Eq.trans (b := 0x1626ba7e * 2 ^ 224) (by decide +kernel)
    (congrArg (fun n : Nat => n * 2 ^ 224) Blanc.V4.Proof.isValidSignature_selector_eq.symm)

private theorem magic (hs : SFunc.RunSpine cert x t_03e9_c4 (some y))
    (hst : x.start.state.stack = ok :: ptr :: flag :: z :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (scratch : m.wordAt 0 = 0)
    (valid : (m.wordAt (ptr + 32).toNat).toNat = magic1271 → Approved1271 F raw.toAddress) :
    AtReturn (Answer F raw.toAddress rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_03e9_c4 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false Recover.library.table rfl).elim) ?_
  intro n _ hs hc hst hm hw
  unfold t_0420_c4 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  refine ⟨_, stack, Safe.of_eq (.inr scratch) mem, fun yes => .inr (valid ?_)⟩
  have same := U256.eqCheck_ne_zero_iff.mp yes
  exact (congrArg U256.toNat same).trans magicValue

private theorem checkedReply {target : U256}
    (hs : SFunc.RunSpine cert x (.branch t_03e9_c4 t_01f9_c4) (some y))
    (hst : x.start.state.stack = target :: U256.eqCheck ok 0 :: ok :: ptr :: flag :: z :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (scratch : m.wordAt 0 = 0)
    (valid : ok ≠ 0 → (m.wordAt (ptr + 32).toNat).toNat = magic1271 → Approved1271 F raw.toAddress) :
    AtReturn (Answer F raw.toAddress rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro n yes run _ stack mem _
    exact magic run stack mem scratch (valid (U256.eqCheck_eq_zero_iff.mp yes))
  intro n no hs hc hst hm hw
  unfold t_01f9_c4 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨_, stack, Safe.of_eq (.inr scratch) mem, fun yes => (yes (U256.eqCheck_ne_zero_iff.mp no)).elim⟩

theorem reply (hs : SFunc.RunSpine cert x t_03ce_c3 (some y))
    (hst : x.start.state.stack = len :: ptr :: flag :: u :: v :: z :: p :: digest :: raw ::
      ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (scratch : m.wordAt 0 = 0) (valid : Reply F raw flag ptr m) :
    AtReturn (Answer F raw.toAddress rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_03ce_c3 at hs
  step_spine_all
  refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
  · intro n yes hs hc hst hm hw
    unfold t_03db_c3 at hs
    step_spine_all
    refine checkedReply hs hst hm scratch ?_
    intro nz
    have ge := U256.ltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp nz)
    exact valid (U256.eqCheck_eq_zero_iff.mp yes)
      (Nat.le_of_not_lt fun h => ge (U256.lt_of_toNat_lt_toNat h))
  intro n g no got hs hc hst hm hw
  cases Option.some.inj (got.symm.trans (show cert.prog[4]? = some t_03e2_c4 from rfl))
  unfold t_03e2_c4 at hs
  step_spine_all
  exact checkedReply hs hst hm scratch (fun nz => (nz (U256.eqCheck_ne_zero_iff.mp no)).elim)

end Blanc.V4.Usdc.Authorization.Signature

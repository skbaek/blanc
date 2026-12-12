import Blanc.Chain.PlaceCarry
import Blanc.Composition.Uniswap.V4.Usdc.TraceOther
import Blanc.Composition.Uniswap.V4.Usdc.TraceUsable
import Blanc.Composition.Uniswap.V4.Usdc.TraceAccounting

/-! # USDC availability across local administration and approvals -/

namespace Blanc.V4.Usdc.Trace.Usable

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r : Address} {F : Frame.Run.Node}
    {fork : Fork} {w : World} {act : Action}

theorem localOpen (frame : UsdcFrame mainnetCodes .v22 fork F)
    (ops : LocalOps F none) (exit : exitWorld? F.exit = some w)
    (clear : SpineSStoreP F NoPause)
    (start : sload usdc F.start.state.world 1 / 2 ^ 160 % 2 ^ 8 = 0) :
    sload usdc w 1 / 2 ^ 160 % 2 ^ 8 = 0 := by
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  refine invariant_of_local_frame (P := fun v => sload usdc v 1 / 2 ^ 160 % 2 ^ 8 = 0)
    ops ?_ start ?_ finished
  · intro u z eq prior
    unfold sload
    rw [eq]
    exact prior
  · intro x mem y next prior
    by_cases hit : IsSStoreNode x ∧ SStoreKey x = (1 : Nat).toU256
    · have who : x.start.context.recipient = usdc := by
        rw [spine_context F.run x mem]
        exact beq_iff_eq.mp frame.runsAs
      have changed := (PlaceCarry.sstore_post_world hit.1 next who).1
      rw [hit.2] at changed
      unfold sload
      rw [changed]
      exact clear x mem hit.1 (by rw [hit.2]; rfl) (by rw [who]; exact prior)
    · unfold sload
      rw [storage_of_local_next (ops x mem) next (fun st eq => hit ⟨st, eq⟩)]
      exact prior

theorem localFrame (frame : UsdcFrame mainnetCodes .v22 fork F) (ops : LocalOps F none)
    (exit : exitWorld? F.exit = some w) (spared : SpineSStoreP F (Spared hist run r))
    (clear : SpineSStoreP F NoPause) (h : UsdcUsable F.start.state.world r) : UsdcUsable w r := by
  have eq (k : Nat) (hk : LedgerKey hist run r k) : sload usdc w k = sload usdc F.start.state.world k := by
    refine localKeeps frame ops exit k ?_
    intro x mem st key
    exact spared x mem st k hk (by rw [key, U256.toNat_toU256_of_lt hk.bound])
  refine ⟨⟨localOpen frame ops exit clear h.1.1, ?_, ?_⟩, ?_⟩
  · exact lt_of_eq_of_lt (eq _ (.balance (a := manager) (.inr (.inl rfl)))) h.1.2.1
  · exact lt_of_eq_of_lt (eq _ (.balance (a := r) (.inr (.inr rfl)))) h.1.2.2
  · exact lt_of_eq_of_lt (eq _ .supply) h.2

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart t

theorem signedCall (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (exit : exitWorld? F.exit = some w) (checked : Guard F .v22 act) (noPay : act ≠ .pay)
    (h : UsdcUsable F.start.state.world r) : UsdcUsable w r := by
  have eq (k : Nat) (hk : LedgerKey hist run r k) :=
    checked.keeps scope frame exit k hk.bound (fun _ path => (signed apart t noPay path).1 k hk)
  exact kept h (checked.keeps scope frame exit 1 (by decide)
    (fun _ path => (signed apart t noPay path).2.symm))
    (eq _ .supply) (fun b hb => eq _ (.balance (.inr hb)))

theorem payment : PaymentInvariant (fun w => UsdcUsable w r) F Blanc.Lift.Usdc.Impl.cert 93 where
  keep h eq := kept h (eq _ (by decide)) (eq _ (by decide)) fun _ _ => eq _ (Nat.mod_lt _ (by decide))
  mark marked h := by
    obtain ⟨owner, nonce, _, inner, outer, written⟩ := marked
    exact mapping apart (U256.length_toBytes nonce) (Nat.mod_lt _ (by decide))
      (nested_ne (key := owner) apart t inner)
      (t.seen (by rw [mapPre, List.length_append, U256.length_toBytes, wordOf,
        U256.length_toBytes]) outer) written.toWordStore h
  move found hs hc asUsdc loc h := by
    have entry : Blanc.Lift.Usdc.Impl.cert.prog[93]? = some Blanc.Lift.Usdc.Impl.t_3f98_c93 := rfl
    cases Option.some.inj (found.symm.trans entry)
    obtain ⟨_, _, _, _, stack⟩ := hs.three_inputs
    exact transfer apart t (Packed.transferWords entry hs hc asUsdc stack rfl loc).2 h

end Blanc.V4.Usdc.Trace.Usable

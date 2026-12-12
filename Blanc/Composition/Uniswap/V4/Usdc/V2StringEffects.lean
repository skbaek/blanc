import Blanc.Composition.Uniswap.V4.Usdc.V2StringHeader
import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceBound

/-! # Allowance and balance effects of USDC string initializers

Clears can only decrease a word. A copy must be disjoint from the
watched mapping because the first preimage is one word and the second
is two. After assigning the symbol the packed blacklist migration can
also update the balance mapping. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline Upgrade

variable {F x : Frame.Run.Node} {codes : UsdcCodes} {v : UsdcVersion} {fork : Fork}
  {w : World} {refs : List (Bytes × Nat)}

theorem Upgrade.Effect.supply (hit : Effect F x) (apart : UsdcFrameApart F refs) :
    (SStoreKey x).toNat ≠ 11 := by
  cases hit with
  | plain _ other => exact other
  | clear above _ => exact Nat.ne_of_gt (lt_of_lt_of_le (by decide) above)
  | copy _ _ seen key | migration _ _ _ _ seen key _ =>
    rw [key]
    exact apart.2 _ (List.mem_append_left _ seen) _ (by decide)

theorem Upgrade.Effect.mapping {a : Address} {base : Nat} (hit : Effect F x)
    (apart : UsdcFrameApart F refs) (seen : (mapPre (addrWord a) base, 0) ∈ refs)
    (bound : base < 2 ^ 256)
    (key : SStoreKey x = (hashSlot (mapPre (addrWord a) base) 0).toU256) :
    SStoreVal x = 0 ∨ word F.start.context.calldata = 0x430239b4 ∧
      (base = 3 ∨ base = 9) ∧ Packed.MoveFlags.Safe x := by
  have atKey : (SStoreKey x).toNat = hashSlot (mapPre (addrWord a) base) 0 := by
    rw [key]
    exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
  have watched := List.mem_append_right (usdcFrameRefs F) seen
  cases hit with
  | plain small _ => exact (apart.2 _ watched _ small atKey.symm).elim
  | clear _ zero => exact .inl zero
  | copy p i used slot =>
    have pre := congrArg Prod.fst (apart.1 _ watched _ (List.mem_append_left _ used) (atKey.symm.trans slot))
    have size : (mapPre (addrWord a) base).length = (wordOf p).length := congrArg List.length pre
    rw [mapPre_length, wordOf, U256.length_toBytes] at size
    cases size
  | migration sym owner n kind used slot safe =>
    have pre := congrArg Prod.fst (apart.1 _ watched _ (List.mem_append_left _ used) (atKey.symm.trans slot))
    have eq : base = n := Blanc.V4.Proof.mapPre_base_eq (addrWord_length a)
      (U256.length_toBytes owner) bound (by omega) pre
    exact .inr ⟨sym, eq.symm ▸ kind, safe⟩

private theorem throughWord {k : U256} {P : U256 → Prop} (scope : StringFrame F)
    (frame : UsdcFrame codes v fork F) (apart : UsdcFrameApart F refs)
    (out : exitWorld? F.exit = some w)
    (start : P ((F.start.state.world.state.get usdc).storage.get k))
    (keep : ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x → Effect F x → SStoreKey x = k →
      P ((x.start.state.world.state.get usdc).storage.get k) → P (SStoreVal x)) :
    P ((w.state.get usdc).storage.get k) := by
  have exit := out
  obtain ⟨_, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  exact local_word scope.ops (beq_iff_eq.mp frame.runsAs) start
    (fun x mem st => keep x mem st (effect scope frame apart out mem st)) finished

theorem StringFrame.allowance {a b : Address} (scope : StringFrame F)
    (frame : UsdcFrame codes v fork F) (out : exitWorld? F.exit = some w)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (zero : usdcBook.allowance F.start.state.world a b = 0) :
    usdcBook.allowance w a b = 0 := by
  refine throughWord (P := fun n => n.toNat = 0) (k := (hashSlot (usdcAllowancePre a b) 0).toU256)
    scope frame apart out zero ?_
  intro x _ _ hit key _
  rcases hit.mapping (a := b) (base := hashSlot (mapPre (addrWord a) 10) 0)
    apart (List.Mem.tail _ List.mem_cons_self) (Nat.mod_lt _ (by decide)) key with cleared | ⟨_, eq, _⟩
  · rw [cleared, U256.toNat_zero]
  · exact (apart.2 _ (List.mem_append_right _ List.mem_cons_self) _
      (by rcases eq with h | h <;> rw [h] <;> decide) rfl).elim

theorem StringFrame.supply (scope : StringFrame F)
    (frame : UsdcFrame codes v fork F) (out : exitWorld? F.exit = some w)
    (apart : UsdcFrameApart F refs) : sload usdc w 11 = sload usdc F.start.state.world 11 := by
  refine localKeeps frame scope.ops out _ ?_
  intro x mem st same
  exact (effect scope frame apart out mem st).supply apart (by rw [same]; rfl)

theorem StringFrame.nameLedger (scope : StringFrame F)
    (name : word F.start.context.calldata ≠ 0x430239b4)
    (frame : UsdcFrame codes v fork F) (out : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (prior : BalancesWithin (usdcTokenOf v) F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf v) w (sload usdc w 11) := by
  rw [scope.supply frame out (apart usdc)]
  apply prior.of_nonincrease
  intro a
  let k := (hashSlot (mapPre (addrWord a) 9) 0).toU256
  let initial := (F.start.state.world.state.get usdc).storage.get k
  have kept : (w.state.get usdc).storage.get k = initial ∨ (w.state.get usdc).storage.get k = 0 := by
    refine throughWord (P := fun n => n = initial ∨ n = 0) scope frame (apart a) out (.inl rfl) ?_
    intro x _ _ hit key _
    exact .inr ((hit.mapping (apart a) List.mem_cons_self (by decide) key).resolve_right
      (fun h => name h.1))
  have words : usdcWord w a = usdcWord F.start.state.world a ∨ usdcWord w a = 0 :=
    kept.imp (congrArg U256.toNat) (fun h => (congrArg U256.toNat h).trans U256.toNat_zero)
  rcases words with same | cleared
  · cases v <;> first | exact le_of_eq same | exact le_of_eq (congrArg (· % 2 ^ 255) same)
  · have low := (congrArg (· % 2 ^ 255) cleared).trans (Nat.zero_mod _)
    cases v <;> first
      | exact Nat.le_trans (le_of_eq cleared) (Nat.zero_le _)
      | exact Nat.le_trans (le_of_eq low) (Nat.zero_le _)

/-- In V2.2 the symbol initializer can set the blacklist bit. No store
in either metadata initializer can increase the low 255 bits. -/
theorem StringFrame.packedLedger (scope : StringFrame F)
    (frame : UsdcFrame codes .v22 fork F) (out : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (prior : BalancesWithin usdcToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcToken w (sload usdc w 11) := by
  rw [scope.supply frame out (apart usdc)]
  apply prior.of_nonincrease
  intro a
  refine throughWord (P := fun u => u.toNat % 2 ^ 255 ≤ usdcToken.balance F.start.state.world a)
    (k := (hashSlot (mapPre (addrWord a) 9) 0).toU256) scope frame (apart a) out (Nat.le_refl _) ?_
  intro x mem _ hit key bound
  rcases hit.mapping (apart a) List.mem_cons_self (by decide) key with cleared | ⟨_, _, safe⟩
  · rw [cleared, U256.toNat_zero, Nat.zero_mod]
    exact Nat.zero_le _
  rcases safe with version | step
  · have atKey : (SStoreKey x).toNat = hashSlot (mapPre (addrWord a) 9) 0 := by
      rw [key]
      exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
    exact ((apart a).2 _ (List.mem_append_right _ List.mem_cons_self) 18
      (by decide) (atKey.symm.trans version)).elim
  · have recipient : x.start.context.recipient = usdc := by
      rw [spine_context F.run x mem]
      exact beq_iff_eq.mp frame.runsAs
    rw [recipient, key] at step
    exact Nat.le_trans step bound

end Blanc.V4.Usdc

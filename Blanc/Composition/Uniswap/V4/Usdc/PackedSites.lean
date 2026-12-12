import Blanc.Lift.StoreCoverage
import Blanc.Composition.Uniswap.V4.Usdc.PackedCount
import Blanc.Composition.Uniswap.V4.Usdc.PackedTransferFrame

/-! # The stores executed by USDC V2.2 transfers

The balance setters retain their individual pre- and post-worlds, including when a transfer
uses the same balance key twice. The full-spine count gives exhaustiveness. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

/-- The two actual balance stores, with the same accounting and intermediate world as
`Transfer`. The source and target preimages both occur in this frame. -/
structure TransferSites (F : Frame.Run.Node) (before after : World)
    (source target : Address) (amount : Nat) (x y : Frame.Run.Node) : Prop where
  distinct : x ≠ y
  sourceSeen : (mapPre (addrWord source) 9, 0) ∈ usdcFrameRefs F
  targetSeen : (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F
  effect : ∃ mid debit credit,
    StoreSite F (v1BalanceSlot source) debit before mid x ∧
    StoreSite F (v1BalanceSlot target) credit mid after y ∧
    debit + amount = usdcToken.balance before source ∧
    credit = usdcToken.balance mid target + amount ∧
    Store F source debit before mid ∧ Store F target credit mid after

variable {F x y z : Frame.Run.Node} {before after w : World} {source target : Address}
  {amount : Nat} {fork : Fork}

/-- Distinct return tags identify the debit and credit even when their keys and values agree. -/
theorem Transfer.sites (effect : Transfer F before after source target amount) :
    ∃ x y, TransferSites F before after source target amount x y := by
  obtain ⟨mid, debit, credit, first, second, less, more⟩ := effect
  obtain ⟨x, hx, debitTag⟩ := first.tagged
  obtain ⟨y, hy, creditTag⟩ := second.tagged
  refine ⟨x, y, ?_, first.seen, second.seen, mid, debit, credit, hx, hy, less, more,
    first.toStore, second.toStore⟩
  rintro rfl
  exact (by decide : (0x40e8 : U256) ≠ 0x40f9) (Option.some.inj (debitTag.symm.trans creditTag))

theorem TransferSites.cover (sites : TransferSites F before after source target amount x y)
    (bound : (Frame.Run.spine F.run).countP isSStore ≤ 2) :
    ((Frame.Run.spine F.run).filter isSStore).Perm [x, y] := by
  obtain ⟨_, _, _, first, second, _, _⟩ := sites.effect
  refine spine_sstores_perm ?_ ?_ bound
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      sites.distinct, not_false_eq_true, and_self]
  · intro node member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨first.mem, first.store⟩
    · exact ⟨second.mem, second.store⟩

/-- A third successful write at another key fills the three-store bound. Its place in the
execution is unconstrained by this permutation. -/
theorem TransferSites.cover_with (sites : TransferSites F before after source target amount x y)
    {key value : Nat} {pre post : World} (third : StoreSite F key value pre post z)
    (sourceApart : v1BalanceSlot source ≠ key) (targetApart : v1BalanceSlot target ≠ key)
    (bound : (Frame.Run.spine F.run).countP isSStore ≤ 3) :
    [x, y, z].Nodup ∧ ((Frame.Run.spine F.run).filter isSStore).Perm [x, y, z] := by
  obtain ⟨_, _, _, first, second, _, _⟩ := sites.effect
  have distinct : [x, y, z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      sites.distinct, first.ne_of_key_ne third sourceApart, second.ne_of_key_ne third targetApart,
      not_false_eq_true, and_self]
  refine ⟨distinct, spine_sstores_perm distinct ?_ bound⟩
  intro node member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨first.mem, first.store⟩
  · exact ⟨second.mem, second.store⟩
  · exact ⟨third.mem, third.store⟩

/-- The direct transfer writes its caller's and decoded recipient's balances. -/
theorem directSites (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some w) :
    ∃ x y, TransferSites F F.start.state.world w F.start.context.caller (BoolFrame.account F)
      (BoolFrame.quantity F).toNat x y ∧
      ((Frame.Run.spine F.run).filter isSStore).Perm [x, y] := by
  obtain ⟨x, y, sites⟩ := Transfer.sites (directResult frame rfl selector exit)
  exact ⟨x, y, sites, sites.cover (transferStoreCount frame selector)⟩

/-- The delegated transfer writes two balances, then writes the caller's remaining allowance
from the world that contains both balance updates. -/
def DelegatedSites (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ source target amount mid left x y z,
    TransferSites F F.start.state.world mid source target amount x y ∧
    StoreSite F (hashSlot (usdcAllowancePre source F.start.context.caller) 0) left mid w z ∧
    AllowanceStore F source F.start.context.caller left mid w ∧
    left + amount = usdcBook.allowance mid source F.start.context.caller ∧
    [x, y, z].Nodup ∧ ((Frame.Run.spine F.run).filter isSStore).Perm [x, y, z]

/-- Separate the allowance key only from balance keys whose preimages occur in the frame. -/
theorem Delegated.cover (effect : Delegated F w)
    (apart : ∀ {a owner}, (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F →
      AllowancePath F owner F.start.context.caller →
      v1BalanceSlot a ≠ hashSlot (usdcAllowancePre owner F.start.context.caller) 0)
    (bound : (Frame.Run.spine F.run).countP isSStore ≤ 3) :
    DelegatedSites F w := by
  obtain ⟨source, target, amount, mid, left, moved, stored, less⟩ := effect
  obtain ⟨x, y, sites⟩ := moved.sites
  obtain ⟨z, third⟩ := stored.site
  exact ⟨source, target, amount, mid, left, x, y, z, sites, third, stored.toAllowanceStore, less,
    sites.cover_with third (apart sites.sourceSeen stored.path) (apart sites.targetSeen stored.path) bound⟩

theorem delegatedSites (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x23b872dd)
    (exit : exitWorld? F.exit = some w)
    (apart : ∀ {a owner}, (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F →
      AllowancePath F owner F.start.context.caller →
      v1BalanceSlot a ≠ hashSlot (usdcAllowancePre owner F.start.context.caller) 0) :
    DelegatedSites F w :=
  (delegated frame rfl selector exit).cover apart (transferFromStoreCount frame selector)

end Blanc.V4.Usdc.Packed

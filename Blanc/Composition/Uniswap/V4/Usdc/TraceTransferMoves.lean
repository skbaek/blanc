import Blanc.Composition.Uniswap.V4.Usdc.PackedSites
import Blanc.Composition.Uniswap.V4.Usdc.TraceAllowanceKeys
import Blanc.Composition.Uniswap.V4.Usdc.TraceMovement
import Blanc.Composition.Uniswap.V4.Usdc.TraceFrames

/-! # The debit and credit in each USDC transfer

The debit is the only step that can lower the manager's balance.
The allowance read after both stores agrees with the one at the debit.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline

variable {hist : History} {run : List Item} {r a b : Address}
    {F x y z : Frame.Run.Node} {amount value slot : Nat} {pre post : World}
    {fork : Fork}

def Moving (F x : Frame.Run.Node) : Prop :=
  ∀ y : Frame.Run.Node, x.parentNext = some y →
    Movement F x.start.state.world y.start.state.world

theorem Movement.site (effect : Movement F pre post)
    (site : StoreSite F slot value pre post x) : Moving F x := by
  intro y next
  obtain ⟨z, step, eq⟩ := site.post
  cases Option.some.inj (step.symm.trans next)
  rw [site.pre, eq]
  exact effect

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart t

theorem balance_keeps_approval (store : Packed.Store F a value pre post) (s : Address) :
    usdcBook.allowance post manager s = usdcBook.allowance pre manager s :=
  store.written.other _ (Nat.mod_lt _ (by decide))
    (allowance_smallMapping (spender := s) apart t (addrWord_length a) (by decide) store.seen)

theorem balance_keeps_manager (store : Packed.Store F a value pre post) (ne : manager ≠ a) :
    usdcToken.balance post manager = usdcToken.balance pre manager :=
  store.other (balance_ne apart (.inr (.inl rfl)) (t.balance store.seen) ne)

theorem transfer_moves (sites : Packed.TransferSites F pre post a b amount x y)
    (authorized : a = manager → 0 < amount →
      word F.start.context.calldata ∈ debiting ∧
        (F.start.context.caller = manager ∨ 0 < usdcBook.allowance post manager F.start.context.caller)) :
    Moving F x ∧ Moving F y := by
  obtain ⟨mid, debit, credit, dx, cy, less, more, first, second⟩ := sites.effect
  constructor
  · refine Movement.site ?_ dx
    refine ⟨fun fall => ?_, fun s grow =>
      (Nat.not_lt_of_ge (balance_keeps_approval apart t first s).le grow).elim⟩
    by_cases fromManager : manager = a
    · subst a
      rw [first.balance, ← less] at fall
      have h := authorized rfl (by omega)
      rw [balance_keeps_approval apart t second, balance_keeps_approval apart t first] at h
      exact h
    exact (Nat.not_lt_of_ge (balance_keeps_manager apart t first fromManager).ge fall).elim
  · refine Movement.site (Movement.neutral ?_ fun s =>
      (balance_keeps_approval apart t second s).le) cy
    by_cases toManager : manager = b
    · subst b
      rw [second.balance, more]
      exact Nat.le_add_right _ _
    exact (balance_keeps_manager apart t second toManager).ge

theorem direct_moves (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some post) : SpineSStoreP F (Moving F) := by
  obtain ⟨x, y, sites, order⟩ := Packed.directSites frame selector exit
  have moves := transfer_moves apart t sites (fun eq _ => ⟨by rw [selector]; exact List.mem_cons_self, .inl eq⟩)
  intro n mem st
  have inPair := order.mem_iff.mp (List.mem_filter.mpr ⟨mem, isSStore_iff.mpr st⟩)
  rcases List.mem_cons.mp inPair with rfl | last
  · exact moves.1
  · cases List.mem_singleton.mp last
    exact moves.2

theorem balance_allowance_ne {owner other : Address} (ha : watch hist run r a)
    (path : AllowancePath F owner other) :
    v1BalanceSlot a ≠ hashSlot (usdcAllowancePre owner other) 0 :=
  base_ne_balance apart (t.seen (mapPre_length other _) path.slotSeen)
    (addrWord_length other) (Nat.mod_lt _ (by decide))
    (nested_ne (key := owner.toU256) apart t path.ownerSeen) ha

theorem spend_moves (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x23b872dd)
    (exit : exitWorld? F.exit = some post) : SpineSStoreP F (Moving F) := by
  obtain ⟨a, b, amount, mid, left, x, y, z, sites, dz, written, less, _, order⟩ :=
    Packed.delegatedSites frame selector exit fun seen path =>
      balance_allowance_ne apart t (t.balance seen) path
  have moves := transfer_moves apart t sites (by
    intro eq pos
    subst a
    rw [selector, ← less]
    exact ⟨List.Mem.tail _ List.mem_cons_self, .inr (by omega)⟩)
  intro n mem st
  have node := order.mem_iff.mp (List.mem_filter.mpr ⟨mem, isSStore_iff.mpr st⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at node
  rcases node with rfl | rfl | rfl
  · exact moves.1
  · exact moves.2
  refine Movement.site (Movement.neutral ?_ ?_) dz
  · have same : usdcWord post manager = usdcWord mid manager :=
      written.written.other _ (Nat.mod_lt _ (by decide))
        (balance_allowance_ne apart t (.inr (.inl rfl)) written.path)
    exact (congrArg (· % 2 ^ 255) same).ge
  intro s
  by_cases eq : hashSlot (usdcAllowancePre manager s) 0 =
      hashSlot (usdcAllowancePre a F.start.context.caller) 0
  · obtain ⟨rfl, rfl⟩ := allowance_identifies apart t written.path eq
    exact written.written.writes.le.trans (Nat.le.intro less)
  exact (written.written.other _ (Nat.mod_lt _ (by decide)) eq).le

end Blanc.V4.Usdc.Trace

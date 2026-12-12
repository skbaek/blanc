import Blanc.Composition.Uniswap.V4.Usdc.TraceMappings
import Blanc.Composition.Uniswap.V4.Usdc.V2ApprovalFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationStores

/-! # USDC stores outside the watched ledger

Each store in an admin or approval frame avoids every watched balance
and the supply. For authorizations the same test works on the cancellation
and grant paths. Signed payments have their own debit and credit.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r a b : Address} {F x : Frame.Run.Node}
    {codes : UsdcCodes} {fork : Fork} {w : World} {act : Action}

/-- The storage words that determine coverage of a trace. -/
inductive LedgerKey (hist : History) (run : List Item) (r : Address) : Nat → Prop where
  | supply : LedgerKey hist run r 11
  | balance {a : Address} : watch hist run r a → LedgerKey hist run r (v1BalanceSlot a)

theorem LedgerKey.bound {k : Nat} (h : LedgerKey hist run r k) : k < 2 ^ 256 := by
  cases h with
  | supply => decide
  | balance _ => exact Nat.mod_lt _ (by decide)

theorem Covered.of_keys {pre post : World} (h : Covered hist run r pre)
    (eq : ∀ k, LedgerKey hist run r k → sload usdc post k = sload usdc pre k) :
    Covered hist run r post :=
  h.kept (eq _ .supply) fun _ ha => congrArg (· % 2 ^ 255) (eq _ (.balance ha))

def Spared (hist : History) (run : List Item) (r : Address) (x : Frame.Run.Node) : Prop :=
  ∀ k, LedgerKey hist run r k → k ≠ (SStoreKey x).toNat

theorem local_covered (frame : UsdcFrame codes .v22 fork F)
    (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (exit : exitWorld? F.exit = some w) (spared : SpineSStoreP F (Spared hist run r))
    (h : Covered hist run r F.start.state.world) : Covered hist run r w := by
  refine h.of_keys fun k hk => localKeeps frame ops exit k ?_
  intro x mem st eq
  exact spared x mem st k hk (by rw [eq, U256.toNat_toU256_of_lt hk.bound])

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart

theorem plain (small : (SStoreKey x).toNat < usdcPlainSlots) (ne : (SStoreKey x).toNat ≠ 11) :
    Spared hist run r x := by
  intro k hk
  cases hk with
  | supply => exact ne.symm
  | balance ha => exact balance_clear apart ha small

include t

theorem mapping {key : U256} {base : Nat} (bound : base < 2 ^ 256) (ne : base ≠ 9)
    (seen : (mapPre key.toBytes base, 0) ∈ usdcFrameRefs F)
    (eq : (SStoreKey x).toNat = hashSlot (mapPre key.toBytes base) 0) :
    Spared hist run r x ∧ (SStoreKey x).toNat ≠ 1 := by
  have used := t.seen (by rw [mapPre, List.length_append, U256.length_toBytes, wordOf,
    U256.length_toBytes]) seen
  constructor
  case right =>
    rw [eq]
    exact outside (x := mapPre key.toBytes base) (spender := manager) apart
      (List.mem_append_left _ used) (by decide)
  intro k hk
  rw [eq]
  cases hk with
  | supply =>
    exact Ne.symm (outside (x := mapPre key.toBytes base) (spender := manager) apart
      (List.mem_append_left _ used) (by decide))
  | balance ha => exact base_ne_balance apart used (U256.length_toBytes _) bound ne ha

theorem adminSpared (writes : AdminFrame F) :
    SpineSStoreP F (Spared hist run r) := by
  intro x mem st
  rcases writes.stores x mem st with key | ⟨small, ne⟩
  · cases key with
    | plain below => exact plain apart (lt_trans below (by decide)) (by omega)
    | mapping a base small ne seen eq =>
      exact (mapping apart t (lt_trans small (by decide)) ne seen eq).1
  · exact plain apart small ne

theorem admin (writes : AdminFrame F) (frame : UsdcFrame codes .v22 fork F)
    (exit : exitWorld? F.exit = some w) (h : Covered hist run r F.start.state.world) :
    Covered hist run r w :=
  local_covered frame writes.internal exit (adminSpared apart t writes) h

theorem nested_ne {key : U256} {base : Nat} (seen : (mapPre key.toBytes base, 0) ∈ usdcFrameRefs F) :
    hashSlot (mapPre key.toBytes base) 0 ≠ 9 :=
  outside (x := mapPre key.toBytes base) (spender := manager) apart
    (List.mem_append_left _ (t.seen (by rw [mapPre, List.length_append, U256.length_toBytes, wordOf,
      U256.length_toBytes]) seen)) (by decide)

theorem approvalSpared (writes : DirectApproval F) (frame : UsdcFrame codes .v22 fork F) :
    SpineSStoreP F (fun x => Spared hist run r x ∧ (SStoreKey x).toNat ≠ 1) := by
  intro x mem st
  obtain ⟨sp, path, key⟩ := writes.owner frame.toUsdcRuns x mem st
  exact mapping (key := sp.toU256) apart t (Nat.mod_lt _ (by decide))
    (nested_ne (key := F.start.context.caller.toU256) apart t path.ownerSeen) path.slotSeen key

theorem approval (writes : DirectApproval F) (frame : UsdcFrame codes .v22 fork F)
    (exit : exitWorld? F.exit = some w) (h : Covered hist run r F.start.state.world) :
    Covered hist run r w :=
  local_covered frame writes.internal exit
    (fun x mem st => (approvalSpared apart t writes frame x mem st).1) h

theorem signed (noPay : act ≠ .pay) (path : Authorization.Path F x act) :
    Spared hist run r x ∧ (SStoreKey x).toNat ≠ 1 := by
  obtain ⟨key, base, bound, seen, eq, which⟩ := path
  refine mapping apart t bound ?_ seen eq
  rcases which with ⟨pay, _⟩ | ⟨_, rfl⟩ | ⟨_, _, _, inner, rfl⟩
  · exact (noPay pay).elim
  · decide
  · exact nested_ne apart t inner

end Blanc.V4.Usdc.Trace

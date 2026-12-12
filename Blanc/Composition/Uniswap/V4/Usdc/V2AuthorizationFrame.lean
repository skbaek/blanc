import Blanc.Lift.StaticReadDelegate
import Blanc.Composition.Uniswap.V4.Usdc.LinkedLibrary
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationStores

/-! # USDC storage across signed operations

The linked library's code is carried across every edge, alongside the
watched word. Each delegate call therefore sees the certified reader,
including when an earlier call has already returned. -/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

variable {F x y : Frame.Run.Node} {act : Action} {v : UsdcVersion} {fork : Fork} {w : World}

theorem legacy (scope : UsdcForkScope fork) (frame : UsdcRuns mainnetCodes v fork F)
    (mem : x ∈ Frame.Run.spine F.run) : x.start.context.block.rules.stateGas = none := by
  rw [spine_context F.run x mem, BlockContext.rules, frame.fork]
  exact usdcScope_noStateGas scope

private theorem librarySize : 23 < mainnetCodes.lib.size := by decide +kernel

def Linked (v : UsdcVersion) (w : World) : Prop :=
  v = .v22 → w.state.getCode mainnetCodes.libAddr = mainnetCodes.lib

private theorem carry (prior : Linked v w) {post : World}
    (same : (w.state.get mainnetCodes.libAddr).code.size ≠ 0 →
      (post.state.get mainnetCodes.libAddr).code = (w.state.get mainnetCodes.libAddr).code) :
    Linked v post := by
  intro version
  have origin := prior version
  have size : (w.state.getCode mainnetCodes.libAddr).size ≠ 0 := by
    rw [origin]
    exact Nat.ne_of_gt (lt_trans (by decide) librarySize)
  exact (same size).trans origin

theorem Guard.edge (checked : Guard F v act) (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcRuns mainnetCodes v fork F) (mem : x ∈ Frame.Run.spine F.run)
    (next : x.parentNext = some y) (prior : Linked v x.start.state.world)
    {key : Nat} (bound : key < 2 ^ 256) (spared : IsSStoreNode x → key ≠ (SStoreKey x).toNat) :
    Linked v y.start.state.world ∧ sload usdc y.start.state.world key = sload usdc x.start.state.world key := by
  have ok : permitted v x.start.getOp = true := checked.ops x mem
  by_cases localStep : localStorageOp x.start.getOp = true
  · refine ⟨carry prior (code_of_local_next localStep next), ?_⟩
    refine congrArg U256.toNat (storage_of_local_next localStep next (a := usdc) (k := key.toU256) ?_)
    intro written same
    apply spared written
    rw [same, U256.toNat_toU256_of_lt bound]
  suffices kept : ReadsKept x.start.state.world y.start.state.world from
    ⟨carry prior (kept.code _), congrArg U256.toNat (kept.words usdc key.toU256)⟩
  unfold permitted at ok
  rw [Bool.or_eq_true] at ok
  have allowed := ok.resolve_left localStep
  have rules : x.start.context.block.rules.stateGas = none := by
    rw [spine_context F.run x mem, BlockContext.rules, frame.fork]
    exact scope
  split at allowed
  · exact reads_of_staticcall_next (by assumption) rules next
  · have version := of_decide_eq_true allowed
    have delegate : x.start.getOp = some (.next (.message .delegatecall)) := by assumption
    subst v
    obtain ⟨gas, rest, stack⟩ := v22SignatureCheckerOperand frame.code frame.entered mem delegate
    refine reads_of_delegate_next delegate rules stack (prior rfl) ?_
      (fun code pc => Blanc.Lift.Usdc.library_staticRead code pc) next
    exact fun designator => (Nat.ne_of_gt librarySize) designator.1
  · cases allowed

/-- Only a store in the handler itself can change a watched word. -/
theorem Guard.keepsAt (checked : Guard F v act) (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes v fork F) (exit : exitWorld? F.exit = some w)
    (key : Nat) (bound : key < 2 ^ 256)
    (spared : ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x → key ≠ (SStoreKey x).toNat) :
    sload usdc w key = sload usdc F.start.state.world key := by
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  let P := fun z : World => Linked v z ∧ sload usdc z key = sload usdc F.start.state.world key
  suffices kept : P s.world from kept.2
  refine invariant_of_frame_edges (P := P) ?_ ?_ ⟨frame.library, rfl⟩ ?_ finished
  · intro x mem bad
    have op : permitted v x.start.getOp = true := checked.ops x mem
    rw [bad] at op
    cases op
  · intro a b same prev
    exact ⟨fun version => by rw [same]; exact prev.1 version,
      by unfold sload; rw [same]; exact prev.2⟩
  · intro x mem y next prior
    obtain ⟨linked, eq⟩ := checked.edge scope frame.toUsdcRuns mem next prior.1 bound
      (fun store => spared x mem store)
    exact ⟨linked, eq.trans prior.2⟩

theorem Guard.keeps (checked : Guard F v act) (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes v fork F) (exit : exitWorld? F.exit = some w)
    (key : Nat) (bound : key < 2 ^ 256)
    (spared : ∀ x, Path F x act → key ≠ (SStoreKey x).toNat) :
    sload usdc w key = sload usdc F.start.state.world key :=
  checked.keepsAt scope frame exit key bound fun x mem store =>
    spared x (checked.paths frame.toUsdcRuns x mem store)

def Ledger (v : UsdcVersion) (w : World) : Prop :=
  BalancesWithin (usdcTokenOf v) w (sload usdc w 11)

theorem Ledger.of_kept {before after : World} (prior : Ledger v before)
    (supply : sload usdc after 11 = sload usdc before 11)
    (balance : ∀ a, usdcWord after a = usdcWord before a) : Ledger v after := by
  unfold Ledger
  rw [supply]
  refine prior.of_changed ∅ ?_ (by rw [Finset.sum_empty, Finset.sum_empty])
  intro a _
  cases v <;> first | exact balance a | exact congrArg (fun n : Nat => n % 2 ^ 255) (balance a)

/-- Code persistence is independent of storage separation. At each edge
choose a word different from the store key and retain only the code fact. -/
theorem Guard.linked (checked : Guard F v act) (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcRuns mainnetCodes v fork F) :
    ∀ x ∈ Frame.Run.spine F.run, Linked v x.start.state.world := by
  refine spine_all_of_edges (F := F) (P := Linked v) frame.library ?_
  intro x mem y next prior
  let k := if (SStoreKey x).toNat = 0 then 1 else 0
  exact (checked.edge scope frame mem next prior (key := k)
    (by unfold k; split <;> decide) (by intro _; unfold k; split <;> omega)).1

theorem Guard.ledger (checked : Guard F v act) (noPay : act ≠ .pay)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf v) F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf v) w (sload usdc w 11) := by
  refine Ledger.of_kept covered
    (checked.keeps (usdcScope_noStateGas scope) frame exit 11 (by decide) (fun _ path => path.supply (apart usdc))) ?_
  intro a
  exact checked.keeps (usdcScope_noStateGas scope) frame exit _ (Nat.mod_lt _ (by decide))
    (fun _ path => path.balance noPay (apart a))

theorem Guard.allowance {a b : Address} (checked : Guard F v act) (noGrant : act ≠ .grant)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)]) :
    usdcBook.allowance w a b = usdcBook.allowance F.start.state.world a b :=
  checked.keeps (usdcScope_noStateGas scope) frame exit _ (Nat.mod_lt _ (by decide)) (fun _ path => path.allowance noGrant apart)

end Blanc.V4.Usdc.Authorization

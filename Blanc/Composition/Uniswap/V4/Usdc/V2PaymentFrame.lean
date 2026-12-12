import Blanc.Lift.DispatchEffects
import Blanc.Composition.Uniswap.V4.Usdc.V2ReplayLedger

/-! # Signed USDC payments preserve balance coverage

The per-version dispatch check isolates the replay marker and transfer
helpers. The rest of the path carries each balance and the supply through
signature verification, including calls to the linked library. -/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.ImplV2 (t_4e5e_c85)

variable {v : UsdcVersion} {F x : Frame.Run.Node} {fork : Fork} {w : World}

/-- Obligations for a state property through a signed payment. -/
structure PaymentInvariant (P : World → Prop) (F : Frame.Run.Node) (c : Cert) (pay : Nat) : Prop where
  keep : ∀ {u z : World}, P u →
    (∀ k, k < 2 ^ 256 → sload usdc z k = sload usdc u k) → P z
  mark : ∀ {u z : World}, Marked F u z → P u → P z
  move : ∀ {a b : Frame.Run.Node} {g : SFunc}, c.prog[pay]? = some g →
    SFunc.RunSpine c a g (some b) → a.start.context = F.start.context →
    F.start.context.recipient = usdc → (⟨some F⟩ : SpineOrigin).At a →
    P a.start.state.world → P b.start.state.world

private theorem ledgerInvariant {c : Cert} {pay : Nat} (apart : Separated F)
    (transfer : Pays c v pay) : PaymentInvariant (Ledger v) F c pay where
  keep h eq := Ledger.of_kept h (eq 11 (by decide)) (fun _ => eq _ (Nat.mod_lt _ (by decide)))
  mark marked := marked.ledger apart
  move found run ctx recipient loc := transfer found run ctx recipient loc apart

variable {P : World → Prop}

private theorem finish {c : Cert} {pay : Nat} (inv : PaymentInvariant P F c pay)
    (checked : Guard F v .pay) (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w) (loc : (⟨some F⟩ : SpineOrigin).At x)
    (last : x.parentNext = none) (prior : P x.start.state.world) : P w := by
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  have same := CallView.spine_exit_eq (F := F) ((loc F rfl).subset (spine_self_mem x))
  refine invariant_of_frame_edges (P := P) ?_ ?_ prior ?_ (same.trans finished)
  · intro n mem bad
    have op : permitted v n.start.getOp = true := checked.ops n ((loc F rfl).subset mem)
    rw [bad] at op
    cases op
  · intro u z eq covered
    refine inv.keep covered fun k _ => ?_
    unfold sload
    rw [eq]
  · intro n mem y next
    rw [spine_of_parentNext_none last, List.mem_singleton] at mem
    cases mem
    rw [last] at next
    cases next

theorem paymentWith {c : Cert} {code : ByteArray} {pay mark : Nat}
    (routes : Routes v c) (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes v fork F)
    (runtime : mainnetCodes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ selectors v .pay) (checked : Guard F v .pay)
    (inv : PaymentInvariant P F c pay) (marker : c.prog[mark]? = some t_4e5e_c85)
    (mask quiet : List Bool)
    (closed : entriesWithEffects c.prog mask [pay, mark] = true)
    (targets : (selectors v .pay).all (fun s => mask.getD (routes.search.index s) false) = true)
    (noEnd : entriesNoFinish false c.prog quiet = true)
    (helpers : [pay, mark].all (fun i => quiet.getD i false) = true)
    (prior : P F.start.state.world)
    (exit : exitWorld? F.exit = some w) : P w := by
  refine routes.search.effects (P := fun a => P a.start.state.world)
    certified (frame.code.trans runtime) frame.entered frame.committed
    closed targets noEnd helpers which ?_ ?_ ?_ ?_
  · intro x eq
    rw [eq]
    exact prior
  · intro a b loc next free covered
    have mem := (loc F rfl).subset (spine_self_mem a)
    have linked := checked.linked scope frame.toUsdcRuns a mem
    have keep (k : Nat) (small : k < 2 ^ 256) :=
      (checked.edge scope frame.toUsdcRuns mem next linked small (fun store => (free store).elim)).2
    exact inv.keep covered keep
  · exact fun _ => finish inv checked frame exit
  · intro i hi g a b found run loc covered
    have ctx := spine_context F.run a ((loc F rfl).subset (spine_self_mem a))
    have recipient : F.start.context.recipient = usdc := beq_iff_eq.mp frame.runsAs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact inv.move found run ctx recipient loc covered
    · cases Option.some.inj (found.symm.trans marker)
      exact inv.mark (replayMark run ctx recipient loc) covered

theorem payment {c : Cert} {code : ByteArray} {pay mark : Nat}
    (routes : Routes v c) (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (runtime : mainnetCodes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ selectors v .pay) (checked : Guard F v .pay)
    (transfer : Pays c v pay) (marker : c.prog[mark]? = some t_4e5e_c85)
    (mask quiet : List Bool)
    (closed : entriesWithEffects c.prog mask [pay, mark] = true)
    (targets : (selectors v .pay).all (fun s => mask.getD (routes.search.index s) false) = true)
    (noEnd : entriesNoFinish false c.prog quiet = true)
    (helpers : [pay, mark].all (fun i => quiet.getD i false) = true)
    (apart : Separated F) (prior : Ledger v F.start.state.world)
    (exit : exitWorld? F.exit = some w) : Ledger v w :=
  paymentWith routes (usdcScope_noStateGas scope) frame runtime certified which checked (ledgerInvariant apart transfer)
    marker mask quiet closed targets noEnd helpers prior exit

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Payment (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v2 fork F)
    (which : word F.start.context.calldata ∈ selectors .v2 .pay)
    (apart : Separated F) (prior : Ledger .v2 F.start.state.world)
    (exit : exitWorld? F.exit = some w) : Ledger .v2 w :=
  let outer : List Nat := [6, 15, 67, 74, 83, 84, 85, 89, 91, 104]
  let helpers : List Nat := [5, 74, 77, 78, 85, 88, 93]
  payment (mark := 85) v2Routes scope frame rfl cert_check which
    (v2Pay frame.toUsdcRuns rfl which) v2Pays rfl
    ((List.range cert.prog.length).map fun i => outer.contains i)
    ((List.range cert.prog.length).map fun i => helpers.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    apart prior exit

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Payment (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v21 fork F)
    (which : word F.start.context.calldata ∈ selectors .v21 .pay)
    (apart : Separated F) (prior : Ledger .v21 F.start.state.world)
    (exit : exitWorld? F.exit = some w) : Ledger .v21 w :=
  let outer : List Nat := [7, 10, 15, 67, 69, 73, 82, 83, 84, 87, 89, 97, 101]
  let helpers : List Nat := [6, 73, 75, 76, 84, 86, 91]
  payment (mark := 84) v21Routes scope frame rfl cert_check which
    (v21Pay frame.toUsdcRuns rfl which) v21Pays rfl
    ((List.range cert.prog.length).map fun i => outer.contains i)
    ((List.range cert.prog.length).map fun i => helpers.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    apart prior exit

open Blanc.Lift.Usdc.Impl in
theorem v22PaymentWith (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .pay)
    (inv : PaymentInvariant P F cert 93) (prior : P F.start.state.world)
    (exit : exitWorld? F.exit = some w) : P w :=
  let outer : List Nat := [4, 6, 11, 15, 20, 30, 43, 76, 77, 78, 79, 83, 84, 87, 90, 93, 95, 106, 107, 110, 111, 112, 113, 117, 125, 129, 138, 151]
  let helpers : List Nat := [7, 83, 93, 96, 98, 99, 100, 113]
  paymentWith (mark := 113) v22Routes scope frame rfl cert_check which
    (v22Pay frame.toUsdcRuns rfl which) inv rfl
    ((List.range cert.prog.length).map fun i => outer.contains i)
    ((List.range cert.prog.length).map fun i => helpers.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prior exit

open Blanc.Lift.Usdc.Impl in
theorem v22Payment (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .pay)
    (apart : Separated F) (prior : Ledger .v22 F.start.state.world)
    (exit : exitWorld? F.exit = some w) : Ledger .v22 w :=
  v22PaymentWith (usdcScope_noStateGas scope) frame which (ledgerInvariant apart v22Pays) prior exit

end Blanc.V4.Usdc.Authorization

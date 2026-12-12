import Blanc.Composition.Uniswap.V4.Usdc.BookStorage
import Blanc.Composition.Uniswap.V4.Usdc.WindowAssembly
import Blanc.Chain.DeletionWord
import Blanc.Chain.SpineVisitBounds
import Blanc.Chain.VisitNodes

/-! # Balance coverage at the USDC V2.2 cutover

The raw balance invariant implies its packed counterpart. Once we rely
on the packed one, the implementation slot must continue to select V2.2.
A proxy may change the slot while leaving the balance keys alone. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  ProxyWindows PlacePoints WindowAssembly

def Current (s : Storage) : Prop :=
  s.get usdcImplSlot.toU256 = usdcImpl.toU256

def Backed (s : Storage) : Prop :=
  Covered false s ∨ Current s ∧ Covered true s

def BookWrite (k before after : U256) : Prop :=
  ¬ BookKey k ∧ (k = usdcImplSlot.toU256 → before = usdcImpl.toU256 → after = usdcImpl.toU256)

theorem backed_writes : RespectsWrites BookWrite Backed := by
  intro s t update prior
  have same : ∀ k, BookKey k → t.get k = s.get k := by
    intro k hk
    exact (update k).resolve_right (fun h => h.1 hk)
  rcases prior with raw | ⟨tag, packed⟩
  · exact .inl (covered_keys false s t same raw)
  refine .inr ⟨?_, covered_keys true s t same packed⟩
  rcases update usdcImplSlot.toU256 with eq | write
  · exact eq.trans tag
  exact write.2 rfl tag

variable {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup} {root : TopLevel.Execution}

/-- With the final implementation in the stretch, even a proxy that
started on the previous implementation can only write the final one. -/
def FinalStores (root : TopLevel.Execution) : Prop :=
  ∀ G, VisitIn (rootNode root) G → ∀ x ∈ Frame.Run.spine G.run, Blanc.Lift.IsSStoreNode x →
    x.start.context.recipient = usdc → Blanc.Lift.SStoreKey x = usdcImplSlot.toU256 →
    Blanc.Lift.SStoreVal x = usdcImpl.toU256

theorem final_stores (P : UsdcPlaceInputs hist n0 k e S) (hroot : RootsIn hist k e root)
    (final : FinalTargets S.impls S.admins) (last : usdcImpl ∈ S.impls)
    (codes : CodesAtRoot (usdc :: S.members) S.codeOf root) (entered : root.running.Entered)
    (start : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) : FinalStores root := by
  have targets : Root.Targets S S.admins root [usdcImpl] := by
    refine ⟨?_, P.home_call hroot _⟩
    intro a ha
    rcases P.adminKinds a ha with home | ⟨w, hw, rfl, -⟩
    · exact .inl home
    exact .inr ⟨w, hw, rfl, List.mem_singleton.mpr (final last w hw ha)⟩
  intro G hG x hx store addr slot
  have frm := Root.visits_to (P.atRoot hroot) targets codes entered start G hG
  obtain ⟨u, hu, -, rfl⟩ := hG
  have inv := (visits_at_root P hroot codes entered start u hu).1
  obtain ⟨v, hv, val⟩ := (Root.wiring_store (P.atRoot hroot) codes entered frm inv hx store addr).2 slot
  rw [List.mem_singleton.mp hv] at val
  exact val

/-- At every reached program point the implementation is in the current stretch. -/
theorem current_mem (P : UsdcPlaceInputs hist n0 k e S) (hroot : RootsIn hist k e root)
    (codes : CodesAtRoot (usdc :: S.members) S.codeOf root) (entered : root.running.Entered)
    (start : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run)
    (tag : Current (x.start.state.world.state.get usdc).storage) : usdcImpl ∈ S.impls := by
  obtain ⟨v, rfl, hv⟩ := spine_visit_exists hx
  have mem := hF.rawNodes (List.mem_map.mpr ⟨v, hv, rfl⟩)
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  obtain ⟨a, ha, val⟩ := (visits_at_root P hroot codes entered start u hu).1.1
  rw [eq] at val
  exact Address.toU256_inj (val.symm.trans tag) ▸ ha

theorem book_writes (P : UsdcPlaceInputs hist n0 k e S) (hroot : RootsIn hist k e root)
    (final : FinalTargets S.impls S.admins)
    (codes : CodesAtRoot (usdc :: S.members) S.codeOf root) (entered : root.running.Entered)
    (start : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F) (recipient : F.start.context.recipient = usdc)
    (spared : SparesKeys BookKey F) : WritesOnly BookWrite usdc F := by
  refine ⟨?_, spared.noDelete, spared.noStateGas⟩
  intro x hx store
  refine ⟨spared.spared x hx store, ?_⟩
  intro key tag
  rw [key] at tag
  have last := current_mem P hroot codes entered start hF hx tag
  exact final_stores P hroot final last codes entered start F hF x hx store
    (by rw [spine_context F.run x hx, recipient]) key

theorem current_exit (P : UsdcPlaceInputs hist n0 k e S) (hroot : RootsIn hist k e root)
    (final : FinalTargets S.impls S.admins)
    (codes : CodesAtRoot (usdc :: S.members) S.codeOf root) (entered : root.running.Entered)
    (start : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F)
    (tag : Current (F.start.state.world.state.get usdc).storage)
    {x : Frame.Exit} (ok : F.exit = .ok x) (done : Frame.rawFinished F.exit = true) :
    Current (x.state.world.state.get usdc).storage := by
  have size := P.memberCodes.size_ne usdc List.mem_cons_self
  have last := current_mem P hroot codes entered start hF (Blanc.Lift.spine_self_mem F) tag
  have rules := onVisit_word_rules (fun G hG => by
    rw [(PlacePoints.visit_facts P codes entered hG).2.1]
    exact (codes usdc List.mem_cons_self).noStateGas)
    (final_stores P hroot final last codes entered start)
  have code := (PlacePoints.visit_facts P codes entered hF).2.2 usdc List.mem_cons_self
  exact (place_carry_frameD rules size F ⟨F, hF, Blanc.Lift.spine_self_mem F⟩ code tag).2.1 x ok done

end Blanc.V4.Usdc.Books

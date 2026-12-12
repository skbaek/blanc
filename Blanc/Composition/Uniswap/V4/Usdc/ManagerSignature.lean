import Blanc.Chain.DelegateSpine
import Blanc.Chain.PlaceVisitsD
import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Composition.Uniswap.V4.Usdc.ManagerGrant
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureRecovery

/-! # The live manager cannot sign a USDC authorization

The manager's nonempty code rules out the signature checker's EOA path.
Its dispatch rejects the ERC-1271 selector, including in a nested query
that belongs to a frame later rolled back.
-/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof Authorization.Signature

variable {root : TopLevel.Execution} {F : Frame.Run.Node}

private theorem manager_has_code : managerCode.size.toU256 ≠ 0 := by
  have size : managerCode.size = runtimeLength := by
    rw [managerCode_eq_returned]
    change returnedRuntime.length = _
    have creation : managerCreation.data.toList.length = 24226 := managerCreation_size
    unfold returnedRuntime embeddedRuntime
    rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _,
      List.length_take, List.length_drop, List.length_take, List.length_drop, creation]
    rfl
  rw [size]
  decide

/-- The same manager entry facts hold for a validation attempt inside any frame. -/
theorem manager_entry (entry : FrameEntryFacts (rootNode root))
    (inside : VisitIn (rootNode root) F) : FrameEntryFacts F := by
  have rules : PlaceRulesD manager (fun _ => True) FrameEntryFacts := {
    sstore := fun _ _ _ _ _ => trivial
    noStateGas := fun facts => facts.noStateGas
    descend := fun c facts _ _ _ => facts.childAt c.node_mem c.child c.stepped c.entered }
  have all : DescendAll manager (fun _ => True) FrameEntryFacts := by
    intro G facts _ x mem H found
    obtain ⟨_, _, _, step, run⟩ := childNode?_spawn found
    exact facts.childAt mem H.run step run
  obtain ⟨v, hv, first, rfl⟩ := inside
  exact (visits_placeD rules all managerCode_size_ne _ entry entry.stored trivial v hv).2 first

theorem manager_cannot_sign (entry : FrameEntryFacts (rootNode root))
    (inside : VisitIn (rootNode root) F) : ¬ Accepted F manager := by
  have facts := manager_entry entry inside
  rintro (⟨empty, _⟩ | signed)
  · rw [facts.stored] at empty
    exact manager_has_code empty
  refine not_approved_of_noStateGas inside facts.entered facts.noStateGas ?_ signed
  intro n hn entered recipient _
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  obtain ⟨u, hu, first, _, _, ctx⟩ := root_visit_on_spine (root := root) entry.entered.pc hv
  have atFrame := manager_entry (F := u.node) entry ⟨u, hu, first, rfl⟩
  rw [ctx] at recipient
  have gas : v.node.start.context.block.rules.stateGas = none := by
    rw [ctx]
    exact atFrame.noStateGas
  right
  refine ⟨⟨?_, ?_, entered, gas⟩, ?_, frame_spine_reply_length_lt gas (entered_memoryPotential_lt entered)⟩
  · rw [ctx]
    exact beq_iff_eq.mpr recipient
  · rw [ctx]
    exact atFrame.executes recipient
  · rw [ctx]
    exact atFrame.calldata.trans (by decide)

end Blanc.V4.Usdc.Books

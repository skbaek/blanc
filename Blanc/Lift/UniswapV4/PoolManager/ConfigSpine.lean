import Blanc.Lift.UniswapV4.PoolManager.ConfigStore
import Blanc.Lift.UniswapV4.PoolManager.ClearSpineTail
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage

/-! The two selected manager configuration bodies and their checked world and call effects. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- The deployed single-slot manager configuration methods. -/
inductive ConfigMethod where
  | setProtocolFeeController
  | transferOwnership

def ConfigMethod.selector : ConfigMethod → U256
  | .setProtocolFeeController => Nat.toU256 0x2d771389
  | .transferOwnership => Nat.toU256 0xf2fde38b

/-- The matched deployed words are the canonical ABI selectors. -/
theorem config_selector_signatures :
    ConfigMethod.setProtocolFeeController.selector.toNat = selector "setProtocolFeeController(address)" ∧
    ConfigMethod.transferOwnership.selector.toNat = selector "transferOwnership(address)" := by
  decide +kernel

def ConfigMethod.slot : ConfigMethod → U256
  | .setProtocolFeeController => 2
  | .transferOwnership => 0

theorem ConfigMethod.slot_lt (method : ConfigMethod) : method.slot.toNat < plainSlots := by
  cases method <;> decide

private def ConfigMethod.index : ConfigMethod → Nat
  | .setProtocolFeeController => 214
  | .transferOwnership => 235

private def ConfigMethod.tree : ConfigMethod → SFunc
  | .setProtocolFeeController => t_2651_c214
  | .transferOwnership => t_0848_c235

private theorem ConfigMethod.route (method : ConfigMethod) :
    (findSelector method.selector 32 c0_dispatch_head).map Subtype.val = some method.index := by
  cases method <;> decide +kernel

private theorem ConfigMethod.skipFirst (method : ConfigMethod) :
    method.selector ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e] := by
  cases method <;> decide

private theorem ConfigMethod.inProgram (method : ConfigMethod) : cert.prog[method.index]? = some method.tree := by
  cases method <;> rfl

private def configHelper (i : Nat) : Bool := decide (i = 126 ∨ i = 140)

private theorem configHelper_closed (safe : SFunc → Bool)
    (decode : safe t_2d3f_c126 = true) (auth : safe t_3007_c140 = true) :
    ∀ i g, configHelper i = true → cert.prog[i]? = some g → safe g = true := by
  intro i g index found
  have h := of_decide_eq_true (p := i = 126 ∨ i = 140) index
  rcases h with rfl | rfl
  · have slot : cert.prog[126]? = some t_2d3f_c126 := rfl
    rw [slot] at found
    exact Option.some.inj found ▸ decode
  · have slot : cert.prog[140]? = some t_3007_c140 := rfl
    rw [slot] at found
    exact Option.some.inj found ▸ auth

private theorem configStore_closed (method : ConfigMethod) :
    ∀ i g, configHelper i = true → cert.prog[i]? = some g → configTree configHelper method.slot false g = true := by
  cases method
  all_goals exact configHelper_closed _ (by decide +kernel) (by decide +kernel)

private theorem configNoMessage_closed :
    ∀ i g, configHelper i = true → cert.prog[i]? = some g → clearNoMessageTree configHelper g = true :=
  configHelper_closed _ (by decide +kernel) (by decide +kernel)

private theorem ConfigMethod.store_check (method : ConfigMethod) :
    configTree configHelper method.slot false method.tree = true := by
  cases method <;> decide +kernel

private theorem ConfigMethod.message_check (method : ConfigMethod) :
    clearNoMessageTree configHelper method.tree = true := by
  cases method <;> decide +kernel

/-- Configuration calls are call-free, and finishing visits execute STOP. -/
def configOb : NodeOb where
  call := fun _ _ => False
  finish := fun _ n => n.start.getOp = some (.halt .stop)

private theorem config_observations {n : Frame.Run.Node} {H : List Bytes}
    (points : ∀ m ∈ Frame.Run.spine n.run, ClearSpinePoint m) : SpineHist configOb H n := by
  unfold SpineHist
  generalize Frame.Run.spine n.run = nodes at points ⊢
  induction nodes generalizing H with
  | nil => trivial
  | cons m rest ih =>
    have hm := points m List.mem_cons_self
    refine ⟨⟨fun _ => trivial, fun _ => trivial, fun h => ?_, hm.2⟩,
      ih (fun x hx => points x (List.mem_cons_of_mem _ hx))⟩
    rw [hm.1] at h
    cases h

private theorem config_frame_certificate {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st)) :
    SFunc.RunSpine cert F t_0000_c0 none := by
  rcases F with ⟨r, exit, run⟩
  dsimp only at raw
  subst exit
  obtain ⟨f, stored, lifted⟩ := lift_sound_spine cert_check (cert_law _)
    (frame.code.trans code_eq_managerCode.symm) frame.entered.pc (by trivial) run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at stored
  obtain ⟨rfl⟩ := Option.some.inj stored
  exact lifted

private theorem config_memory {F : Frame.Run.Node} (frame : ManagerFrame F) :
    F.start.state.memory.ByteEq Memory.empty := by
  have h : F.start.state.memory = Memory.empty := frame.entered.memory
  rw [h]
  exact Memory.ByteEq.refl _

/-- The selected configuration body supplies the no-call and STOP facts on the actual spine. -/
theorem ConfigMethod.frame_spine (method : ConfigMethod) {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st))
    (selector : managerSelectorWord F.start.context = method.selector) : SpineHist configOb [] F := by
  apply SpineSegH.spineHist (manager_dispatch_spine selector method.skipFirst method.route
    (config_frame_certificate frame raw) rfl frame.entered.stack (config_memory frame) _)
  intro nx g found run _ _ _
  rw [method.inProgram] at found
  obtain ⟨rfl⟩ := Option.some.inj found
  exact ⟨[], fun _ => config_observations (clear_spine_ops configNoMessage_closed run method.message_check
    (fun _ h => by cases h)), fun _ h => by cases h⟩

/-- At a successful exit of a selected configuration method, only its exact slot can differ. -/
theorem ConfigMethod.exit_words (method : ConfigMethod) {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (raw : F.exit = .ok (.finished out st))
    (selector : managerSelectorWord F.start.context = method.selector) :
    ConfigWords method.slot F.start.state.world st.world := by
  have self : VisitOf F F := by
    rcases F with ⟨r, exit, run⟩
    exact VisitOf.self run
  have trace : SFunc.RunP (StepIn F) cert.prog F.start.context F.start.state t_0000_c0
      (.halted (.finished out st)) :=
    (config_frame_certificate frame raw).toRunP self (fun _ => raw)
  have length := (manager_frame_dispatch frame finished sized).1
  obtain ⟨s, g, found, run, _, _, start⟩ := manager_dispatch_entry ⟨length, sized.1⟩ selector
    method.skipFirst method.route trace frame.entered.stack (config_memory frame) rfl
  rw [method.inProgram] at found
  obtain ⟨rfl⟩ := Option.some.inj found
  exact (ConfigWords.of_eq start).trans (config_run_finished_words (configStore_closed method) run method.store_check)

end Blanc.Lift.UniswapV4.PoolManager

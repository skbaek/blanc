import Blanc.Composition.Uniswap.V4.Usdc.UpgraderCarry
import Blanc.Composition.Uniswap.V4.Usdc.WindowAssembly

/-! # The upgrader's phase at a root, and the window facts it gives

Goal `blanc-uniswap-line-v1`, the USDC upgraders (part (iii), the held/coded discharge). Inside its
window an upgrader is, at each root, in one of two phases:

* **alive** (`UpgraderAlive`): the root is entered with the upgrader holding its code `codeU`
  (`RootCodeAt`) and its slots 1, 2, 3 and, for V2.2, 5 (`SlotsInv`) at the root's checkpoint;
* **handed back** (`AdminHome`): USDC's admin word is `usdcAdmin` where the root is entered and
  along the spine of every frame among the root's visits.

`UpgraderWindowFacts.held` and `.coded` read the upgrader only where the admin word is the
upgrader, which excludes the second phase; in the first, `UpgraderCarry.upgrader_root_spines`
gives the slots at every call site and `UpgraderCarry.visit_runs_code` the code of every frame
running as the upgrader (`held_of_phase`, `coded_of_phase`). The upgrader's code after its
deletion is never read, so a re-creation at its address needs no premise.

That every root of a window is in one of the two phases (`WindowPhase`) is the phase argument
(death ordering), taken here as a hypothesis; `upgraderWindowFacts_of_phase` and
`usdcImplTrack_of_phase` state what it discharges.
-/

namespace Blanc.V4.Usdc.UpgraderPhase

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.V4.Headline Blanc.V4.Usdc
  Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.PlacePoints Blanc.V4.Usdc.UpgraderCarry
  Blanc.V4.Usdc.WindowAssembly

/-! ## 1. The phases -/

/-- **The upgrader is alive at the root**: it holds `codeU` where the root is entered, and its
slots 1, 2 and 3 at the root's checkpoint. -/
def UpgraderAlive (w : UsdcWindow) (codeU : ByteArray) (root : TopLevel.Execution) : Prop :=
  RootCodeAt root w.upgrader codeU ∧ SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world)

/-- **The admin is home at the root**: USDC's admin word is `usdcAdmin` where the root is entered
and at every node of the spine of every frame among the root's visits. -/
def AdminHome (root : TopLevel.Execution) : Prop :=
  wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256 ∧
    ∀ u ∈ root.run.visits, u.frameStart = true → ∀ n ∈ Frame.Run.spine u.node.run,
      wordsOf usdc n.start.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256

/-- **The upgrader's phase over blocks `k` to `e`**: every root there finds the upgrader alive or
the admin home. -/
def WindowPhase (hist : History) (k e : Nat) (w : UsdcWindow) (codeU : ByteArray) : Prop :=
  ∀ root, RootsIn hist k e root → UpgraderAlive w codeU root ∨ AdminHome root

/-! ## 2. Small facts -/

theorem window_of_upgrader {w w' : UsdcWindow} (hw : w ∈ usdcWindows) (hw' : w' ∈ usdcWindows)
    (h : w'.upgrader = w.upgrader) : w' = w := by
  rw [usdcWindows_eq] at hw hw'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hw'
  rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem upgrader_of_admins {w w' : UsdcWindow} (hw : w ∈ usdcWindows) (hw' : w' ∈ usdcWindows)
    (hwA : w'.upgrader ∈ [usdcAdmin, w.upgrader]) : w' = w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwA
  exact window_of_upgrader hw hw' (hwA.resolve_left (upgrader_ne_admin w' hw'))

theorem not_home {w : UsdcWindow} (hw : w ∈ usdcWindows) {x : U256}
    (h1 : x = usdcAdmin.toU256) (h2 : x = w.upgrader.toU256) : False :=
  upgrader_ne_admin w hw (Address.toU256_inj (h2.symm.trans h1))

theorem not_designator_of_long {code : ByteArray} (h : 23 < code.size) : ¬ isValidDelegation code :=
  fun hd => by
    have := hd.1
    unfold eoaDelegatedCodeLength at this
    omega

/-! ## 3. Held and coded from the phase -/

section

variable {hist : History} {k e : Nat} {w : UsdcWindow} {codeU : ByteArray}

/-- **`UpgraderHeld` from the phase.** Where a frame running as the upgrader calls USDC from its
spine with the admin word the upgrader, the admin is not home, so the upgrader is alive at the
root: the frame runs `codeU` and the call site sees slots 2 and 3. -/
theorem held_of_phase {upgraderCode : UsdcWindow → ByteArray} (hw : w ∈ usdcWindows)
    (hcode : upgraderCode w = codeU) (keeps : UpgraderKeeps codeU) (hsz : codeU.size ≠ 0)
    (hnd : ¬ isValidDelegation codeU) (ph : WindowPhase hist k e w codeU) :
    UpgraderHeld hist k e upgraderCode [usdcAdmin, w.upgrader] := by
  intro root hroot u hu hfs w' hw' hwA hrec c _ hsite _ hadm
  obtain rfl := upgrader_of_admins hw hw' hwA
  have hent : root.running.Entered := by
    obtain ⟨j, r, hr, -, -, hrt⟩ := hroot
    exact (r.executions_run_entered root hrt).2
  rcases ph root hroot with ⟨code, slots⟩ | ⟨-, home⟩
  · have runs := visit_runs_code keeps hsz hnd code hent u hu hrec
    have sp := upgrader_root_spines (fun _ v h => slotsInv_update v h) keeps hsz hnd code hent slots
      u hu hfs
    have atSite := sp c.site.node hsite
    exact ⟨runs.trans hcode.symm, arrayBound_of_spine hrec sp, atSite.2.1, atSite.2.2.1⟩
  · exact (not_home hw (home u hu hfs c.site.node hsite) hadm).elim

/-- **`UpgraderCodedAsAdmin` from the phase.** A root entered with the admin word the upgrader
does not find the admin home, so the upgrader is alive there and holds `codeU`. -/
theorem coded_of_phase (hw : w ∈ usdcWindows) (ph : WindowPhase hist k e w codeU) :
    UpgraderCodedAsAdmin hist k e w codeU := by
  intro root hroot hadm
  rcases ph root hroot with ⟨code, -⟩ | ⟨home, -⟩
  · exact code.entry
  · exact (not_home hw home hadm).elim

end

/-! ## 4. The window facts and the track -/

/-- **The upgraders' window facts from their phases**, given each upgrader's code conduct
(`UpgraderKeeps`, from the window premises) and length. -/
theorem upgraderWindowFacts_of_phase {hist : History} {n0 : Nat} {upgraderCode : UsdcWindow → ByteArray}
    (keeps : ∀ w ∈ usdcWindows, UpgraderKeeps (upgraderCode w))
    (long : ∀ w ∈ usdcWindows, 23 < (upgraderCode w).size)
    (ph : ∀ w ∈ usdcWindows, WindowPhase hist (w.opens - n0) (w.closes - n0) w (upgraderCode w)) :
    UpgraderWindowFacts hist n0 upgraderCode where
  held w hw := held_of_phase hw rfl (keeps w hw) (by have := long w hw; omega)
    (not_designator_of_long (long w hw)) (ph w hw)
  coded w hw := coded_of_phase hw (ph w hw)
  codeLong := long

theorem liftedUpgraderCode_long (w : UsdcWindow) : 23 < (liftedUpgraderCode w).size := by
  unfold liftedUpgraderCode
  split
  · decide +kernel
  · split
    · decide +kernel
    · decide +kernel

/-- **The lifted upgraders' window facts from their phases**: keeps and lengths from the lifts. -/
theorem liftedWindowFacts_of_phase {hist : History} {n0 : Nat}
    (ph : ∀ w ∈ usdcWindows,
      WindowPhase hist (w.opens - n0) (w.closes - n0) w (liftedUpgraderCode w)) :
    UpgraderWindowFacts hist n0 liftedUpgraderCode :=
  upgraderWindowFacts_of_phase (fun w _ => liftedUpgraderCode_keeps w)
    (fun w _ => liftedUpgraderCode_long w) ph

/-- **USDC's implementation track from the upgraders' phases**: `usdcImplTrack_of_inputs` with
the upgraders' window facts discharged from their phases (the lifted upgraders' codes; their
`UpgraderKeeps` field is `liftedUpgraderCode_keeps`). -/
theorem usdcImplTrack_of_phase (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowPremises hist n0 codeOf liftedUpgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes)
    (ph : ∀ w ∈ usdcWindows,
      WindowPhase hist (w.opens - n0) (w.closes - n0) w (liftedUpgraderCode w)) :
    UsdcImplTrack hist n0 codeOf :=
  usdcImplTrack_of_inputs hist hcov n0 codeOf liftedUpgraderCode codes W I (liftedWindowFacts_of_phase ph)

end Blanc.V4.Usdc.UpgraderPhase

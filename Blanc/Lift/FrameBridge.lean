import Blanc.Lift.Sound
import Jaune.FrameRun.EnteredRoots
import Jaune.FrameRun.CallsHistory

/-!
# The lifted program at a frame of a kept history

The seam with Jaune's frame runs. `lift_sound` is stated over one `Frame.Run`; a statement about
deployed code is about the frames of a chain's history. Jaune's kept histories
(`KeptHistory`, `FrameRun/Facts.lean`) list every top-level root of every block, each with its
complete ordered frame run, and every frame start of a root's run is entered at pc `0`
(`KeptHistory.frames_entered`). So any frame of a kept history that runs certified code and stops
is a run of the certified program, on every fork, with no premise about how the frame was
reached; and the frame is the root's own or the run of one of the history's calls
(`Frame.Run.frames_eq_calls`, `KeptHistory.mem_calls`), so a theorem about the lifted program
is a theorem about that call.
-/

namespace Blanc.Lift

open Jaune

/-- **A frame of a kept history running certified code is a run of the certified program**, and
it is the history's root frame or the run of one of the history's calls. -/
theorem kept_frame_lift {cfg : ChainConfig} {start post : BlockChain} {blocks : List KeptBlock}
    (history : KeptHistory cfg start blocks post) {block : KeptBlock} (hb : block ∈ blocks)
    {root : Root} (hr : root ∈ block.run.roots) {n : Frame.Run.Node}
    (hn : n ∈ Frame.Run.frames root.run)
    {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    (hlaw : MessageStackLaw ∨ ProgNoMessage c.prog)
    (hcode : n.start.context.code = code) {ex : Frame.Exit} (hex : n.exit = .ok ex)
    (hstops : Stops ex) :
    SProg.Run c.prog n.start.context n.start.state ex ∧
      (n = ⟨root.running, root.outcome, root.run⟩ ∨
        ∃ call ∈ KeptHistory.calls blocks, call.ran = some n) := by
  have entered := KeptHistory.frames_entered history hb hr hn
  refine ⟨?_, ?_⟩
  · rcases n with ⟨st, out, t⟩
    simp only at hex hcode entered ⊢
    subst hex
    exact lift_sound hc hlaw hcode entered.pc hstops t
  · rw [Frame.Run.frames_eq_calls] at hn
    rcases List.mem_cons.mp hn with h | h
    · exact .inl h
    · obtain ⟨call, hcall, hran⟩ := List.mem_filterMap.mp h
      exact .inr ⟨call, KeptHistory.mem_calls.mpr ⟨block, hb, root, hr, hcall⟩, hran⟩

end Blanc.Lift

import Blanc.Lift.PlainCall
import Blanc.Nitro.Osp.Reduction

/-!
# What an evaluation lists, and what the call did

Internal. An evaluation of either program lists the strings that it hashed and the calls that it
made (`Act`). `Lists.found` turns that list into `Found`, which `Verifier.OnlyChecked` asks for.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift Check

/-- The evaluation lists all that the check has compared. -/
structure Lists (acts : List Act) (checked : Checked) : Prop where
  opened : ∀ string ∈ checked.opened, .hash string ∈ acts
  sha256 : ∀ input ∈ checked.sha256, .call 0x02 input ∈ acts
  points : ∀ input ∈ checked.points, .call 0x0A input ∈ acts

private theorem accepted {start : Frame.Running} {target : Address} {input : Bytes}
    (act : (Act.call target input).In (runOf start)) :
    ∃ item ∈ everywhere (tried (runOf start).run), Accepts target input item := by
  obtain ⟨made, inside, after, listed, code, -, data, succeeds⟩ := act
  exact ⟨_, listed, code, data, succeeds⟩

theorem Lists.found {acts : List Act} {checked : Checked} (lists : Lists acts checked)
    {call : Jaune.Frame} {start : Frame.Running} (entered : enter call = .run start)
    (done : ∀ act ∈ acts, act.In (runOf start)) : Found call checked := by
  constructor
  · intro string member
    obtain ⟨before, off, size, rest, listed, op, stack, bytes⟩ := done _ (lists.opened _ member)
    rw [activity_eq entered]
    refine List.mem_filterMap.mpr ⟨_, listed, ?_⟩
    unfold hashInput?
    dsimp only
    rw [op, stack]
    exact congrArg some bytes
  · intro input member
    rw [activity_eq entered]
    exact accepted (done _ (lists.sha256 _ member))
  · intro input member
    rw [activity_eq entered]
    exact accepted (done _ (lists.points _ member))

end Blanc.Nitro

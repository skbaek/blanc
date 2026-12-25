import Blanc.Lift.EvalCallsForth
import Blanc.Nitro.Osp.Headline

/-!
# A verifier's call to the Bridge

Internal. The two premises of the headlines about the Bridge, in the form in which the evaluation of
a program takes them: `bridgeRule` is what `GAS; STATICCALL` to the Bridge answers.
`BridgeIsTruthful.sound` serves to read a run back, `BridgeAnswers.live` to run a program forward.
Both programs use them.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift

/-- What the Bridge replies to a question for an accumulator. Of other inputs nothing is known. -/
def bridgeReply (setting : Setting) (input : Bytes) : Option Bytes :=
  [Inbox.sequencer, .delayed].findSome? fun inbox =>
    let index : BitVec 64 := .ofNat 64 (Bytes.toNat (input.drop 4))
    if input = callData inbox.getter (wordOf index.toNat) then
      some (setting.accumulator inbox index.toNat).toBytes
    else none

theorem bridgeReply_eq {setting : Setting} {input output : Bytes}
    (reply : bridgeReply setting input = some output) :
    ∃ (inbox : Inbox) (index : BitVec 64), input = callData inbox.getter (wordOf index.toNat) ∧
      output = (setting.accumulator inbox index.toNat).toBytes := by
  obtain ⟨inbox, _, found⟩ := List.exists_of_findSome?_eq_some reply
  dsimp only at found
  split at found
  · exact ⟨inbox, _, ‹_›, (Option.some.inj found).symm⟩
  · cases found

private theorem getter_selector (inbox : Inbox) :
    (Bytes.keccak (asciiBytes inbox.getter)).toBytes.take 4 =
      match inbox with
      | .sequencer => [0x16, 0xbf, 0x55, 0x79]
      | .delayed => [0xd5, 0x71, 0x9d, 0xc2] := by
  cases inbox <;> decide +kernel

theorem bridgeReply_question (setting : Setting) (inbox : Inbox) (index : BitVec 64) :
    bridgeReply setting (callData inbox.getter (wordOf index.toNat)) =
      some (setting.accumulator inbox index.toNat).toBytes := by
  have small : index.toNat < 2 ^ 256 := Nat.lt_of_lt_of_le index.isLt (by decide)
  have number : (BitVec.ofNat 64 (Bytes.toNat
      ((callData inbox.getter (wordOf index.toNat)).drop 4))) = index := by
    have drop : (callData inbox.getter (wordOf index.toNat)).drop 4 = wordOf index.toNat := by
      rw [callData, getter_selector]
      cases inbox <;> rfl
    rw [drop, wordOf, toNat_toBytes, U256.toNat_toU256_of_lt small, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  unfold bridgeReply
  cases inbox with
  | sequencer =>
    rw [List.findSome?_cons]
    dsimp only
    rw [number, ite_eq_left rfl]
  | delayed =>
    rw [List.findSome?_cons]
    dsimp only
    rw [number, ite_eq_right (fun same => ?_)]
    · rw [List.findSome?_cons]
      dsimp only
      rw [ite_eq_left rfl]
    · have := congrArg (List.take 4) same
      rw [callData, callData, getter_selector, getter_selector] at this
      cases this

/-- The rule for a call to the Bridge. -/
def bridgeRule (setting : Setting) (bridge : Address) : CallRule :=
  .oracle bridge (bridgeReply setting) 15000

variable {setting : Setting} {bridge : Address} {call : Jaune.Frame} {start : Frame.Running}
  {W : World} {ctx : CallContext}

/-- The run of a call. -/
noncomputable abbrev runOf (start : Frame.Running) : Frame.Run.Node :=
  ⟨start, Frame.run start, Frame.Run.canonical start⟩

theorem activity_eq (entered : enter call = .run start) :
    activity call = everywhere (tried (runOf start).run) := by
  unfold activity
  rw [entered]

private theorem direct (runs : BridgeRunsItsCode bridge call)
    (code : codeAt W bridge = codeAt call.checkpoint.world bridge) :
    getDelegatedCodeAddress (W.state.get bridge).code = none := by
  change getDelegatedCodeAddress (codeAt W bridge) = none
  rw [code]
  exact ite_eq_right runs

/-- What a call to the Bridge returned is the accumulator. -/
theorem BridgeIsTruthful.sound (truthful : BridgeIsTruthful setting bridge call)
    (entered : enter call = .run start) (rules : ctx.block.rules.stateGas = none)
    (code : codeAt W bridge = codeAt call.checkpoint.world bridge) :
    (bridgeRule setting bridge).SoundIn (SiteIn (runOf start)) (Act.In (runOf start)) W ctx := by
  refine CallRule.oracle_sound rules (direct truthful.1 code) ?_
  intro made inside after listed target output known output' returned
  obtain ⟨inbox, index, question, rfl⟩ := bridgeReply_eq known
  exact truthful.2 made inside after (by rw [activity_eq entered]; exact listed) inbox index
    ⟨target, question⟩ output' returned

/-- A call to the Bridge gets the accumulator. -/
theorem BridgeAnswers.live (answers : BridgeAnswers setting bridge call)
    (entered : enter call = .run start) (fork : WalkRules ctx.block.fork)
    (depth : 2 ≤ ctx.depthLeft)
    (code : codeAt W bridge = codeAt call.checkpoint.world bridge) :
    (bridgeRule setting bridge).LiveAt (Visited (runOf start)) W ctx := by
  refine CallRule.oracle_live fork (by omega) (Place.visited (runOf start)) (direct answers.1 code) ?_
  intro input output known
  obtain ⟨inbox, index, rfl, rfl⟩ := bridgeReply_eq known
  refine ServedAt.of_run fun made inside after listed message enough => ?_
  have question : AsksAccumulator bridge inbox index made := by
    unfold AsksAccumulator
    rw [message]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have deep : 1 ≤ made.message.context.depthLeft := by
    rw [message]
    change 1 ≤ ctx.depthLeft - 1
    omega
  exact answers.2 made inside after (by rw [activity_eq entered]; exact listed) inbox index question
    ⟨enough, deep⟩

end Blanc.Nitro

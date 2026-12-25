import Blanc.Lift.PlainCall
import Blanc.Nitro.Osp.Reduction

/-!
# A verifier's call to the Bridge

Internal. The two premises of the headlines about the Bridge, in the form in which the evaluation of
a program takes them: `bridgeRule` is what `GAS; STATICCALL` to the Bridge answers.
`BridgeIsTruthful.sound` serves to read a run back, `BridgeAnswersAbout.live` to run a program forward.
Both programs use them.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift

/-- What the Bridge replies to one of these questions. Of other inputs nothing is said. -/
def bridgeReply (setting : Setting) (questions : List (Inbox × BitVec 64)) (input : Bytes) :
    Option Bytes :=
  questions.findSome? fun (inbox, index) =>
    if input = callData inbox.getter (wordOf index.toNat) then
      some (setting.accumulator inbox index.toNat).toBytes
    else none

variable {setting : Setting} {questions : List (Inbox × BitVec 64)}

theorem bridgeReply_eq {input output : Bytes}
    (reply : bridgeReply setting questions input = some output) :
    ∃ inbox index, (inbox, index) ∈ questions ∧
      input = callData inbox.getter (wordOf index.toNat) ∧
        output = (setting.accumulator inbox index.toNat).toBytes := by
  obtain ⟨⟨inbox, index⟩, member, found⟩ := List.exists_of_findSome?_eq_some reply
  dsimp only at found
  split at found
  · exact ⟨inbox, index, member, ‹_›, (Option.some.inj found).symm⟩
  · cases found

private theorem getter_selector (inbox : Inbox) :
    (Bytes.keccak (asciiBytes inbox.getter)).toBytes.take 4 =
      match inbox with
      | .sequencer => [0x16, 0xbf, 0x55, 0x79]
      | .delayed => [0xd5, 0x71, 0x9d, 0xc2] := by
  cases inbox <;> decide +kernel

/-- The input tells which accumulator is asked for. -/
theorem question_injective {inbox inbox' : Inbox} {index index' : BitVec 64}
    (same : callData inbox.getter (wordOf index.toNat) =
      callData inbox'.getter (wordOf index'.toNat)) : inbox = inbox' ∧ index = index' := by
  unfold callData at same
  have length : ∀ inbox : Inbox,
      ((Bytes.keccak (asciiBytes inbox.getter)).toBytes.take 4).length = 4 := by
    intro inbox
    rw [getter_selector]
    cases inbox <;> rfl
  obtain ⟨selector, word⟩ := List.append_inj same ((length _).trans (length _).symm)
  constructor
  · rw [getter_selector, getter_selector] at selector
    cases inbox <;> cases inbox' <;> first | rfl | cases selector
  · have small : ∀ x : BitVec 64, x.toNat < 2 ^ 256 := fun x =>
      Nat.lt_of_lt_of_le x.isLt (by decide)
    have := congrArg Bytes.toNat word
    rw [wordOf, wordOf, toNat_toBytes, toNat_toBytes, U256.toNat_toU256_of_lt (small _),
      U256.toNat_toU256_of_lt (small _)] at this
    exact BitVec.eq_of_toNat_eq this

theorem bridgeReply_question {inbox : Inbox} {index : BitVec 64}
    (member : (inbox, index) ∈ questions) :
    bridgeReply setting questions (callData inbox.getter (wordOf index.toNat)) =
      some (setting.accumulator inbox index.toNat).toBytes := by
  cases found : bridgeReply setting questions (callData inbox.getter (wordOf index.toNat)) with
  | none =>
    have := List.findSome?_eq_none_iff.mp found _ member
    dsimp only at this
    rw [ite_eq_left rfl] at this
    cases this
  | some output =>
    obtain ⟨_, _, _, same, rfl⟩ := bridgeReply_eq found
    obtain ⟨rfl, rfl⟩ := question_injective same
    rfl

/-- The rule for a call to the Bridge, for these questions. -/
def bridgeRule (setting : Setting) (questions : List (Inbox × BitVec 64)) (bridge : Address) :
    CallRule :=
  .oracle bridge (bridgeReply setting questions) 15000

variable {verifier : Verifier} {bridge : Address} {call : Jaune.Frame} {start : Frame.Running}
  {W : World} {ctx : CallContext}

private theorem direct (runs : DoesNotDelegate call.checkpoint.world bridge)
    (code : codeAt W bridge = codeAt call.checkpoint.world bridge) :
    getDelegatedCodeAddress (W.state.get bridge).code = none := by
  change getDelegatedCodeAddress (codeAt W bridge) = none
  rw [code]
  exact ite_eq_right runs

/-- What a call to the Bridge returned is the accumulator. -/
theorem BridgeIsTruthful.sound (truthful : BridgeIsTruthful verifier setting bridge call)
    (entered : enter call = .run start) (rules : ctx.block.rules.stateGas = none)
    (asker : ctx.recipient = verifier.asker call.message.context.recipient)
    (code : codeAt W bridge = codeAt call.checkpoint.world bridge) :
    (bridgeRule setting questions bridge).SoundIn (SiteIn (runOf start)) (Act.In (runOf start))
      W ctx := by
  refine CallRule.oracle_sound rules (direct truthful.1 code) ?_
  intro made inside after listed target asks output known output' returned
  obtain ⟨inbox, index, _, question, rfl⟩ := bridgeReply_eq known
  exact truthful.2 made inside after (by rw [activity_eq entered]; exact listed) inbox index
    ⟨target, asks.1.trans asker, asks.2, question⟩ output' returned

/-- A call to the Bridge gets the accumulator. -/
theorem BridgeAnswersAbout.live {about : Inbox → Nat → Prop}
    (answers : BridgeAnswersAbout verifier setting bridge about call)
    (known : ∀ inbox index, (inbox, index) ∈ questions → about inbox index.toNat)
    (entered : enter call = .run start) (fork : WalkRules ctx.block.fork)
    (depth : 2 ≤ ctx.depthLeft)
    (asker : ctx.recipient = verifier.asker call.message.context.recipient)
    (code : codeAt W bridge = codeAt call.checkpoint.world bridge) :
    (bridgeRule setting questions bridge).LiveAt (Visited (runOf start)) W ctx := by
  refine CallRule.oracle_live fork (by omega) (Place.visited (runOf start))
    (direct answers.1 code) ?_
  intro input output reply
  obtain ⟨inbox, index, member, rfl, rfl⟩ := bridgeReply_eq reply
  refine ServedAt.of_run fun made inside after listed message enough => ?_
  have question : AsksAccumulator (verifier.asker call.message.context.recipient) bridge inbox
      index made := by
    constructor <;> rw [message]
    · exact ⟨rfl, rfl⟩
    · exact asker
    · rfl
    · rfl
  have deep : 1 ≤ made.message.context.depthLeft := by
    rw [message]
    change 1 ≤ ctx.depthLeft - 1
    omega
  exact answers.2 made inside after (by rw [activity_eq entered]; exact listed) inbox index
    (known inbox index member) question ⟨enough, deep⟩

end Blanc.Nitro

import Blanc.Nitro.Osp.Acts
import Blanc.Nitro.Osp.Bridge
import Blanc.Nitro.Osp.BridgeCall

/-!
# What both programs are to be shown to do

Internal. `stepRule` is what is known of the calls that a verifier makes to read a preimage or a
message: SHA-256, modular exponentiation, point evaluation and the Bridge. It holds in every call that
the headlines are about (`stepRule_sound`, `stepRule_live`). `Follows` says that a program evaluates
to what the shared model gives. `Deployed/Frame.lean` and `Native/Frame.lean` go from there to the
headlines.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift Check

/-! ## The calls -/

/-- The calls of the contract that reads preimages and messages. -/
def Verifier.powerRule (ctx : CallContext) : Verifier → CallRule
  | .deployed => .modexp ctx.block.rules
  | .native => .none

def stepRule (verifier : Verifier) (setting : Setting) (questions : List (Inbox × BitVec 64))
    (bridge : Address) (ctx : CallContext) : CallRule :=
  ((CallRule.sha256.or (verifier.powerRule ctx)).or .pointEvaluation).or
    (bridgeRule setting questions bridge)

variable {verifier : Verifier} {setting : Setting} {questions : List (Inbox × BitVec 64)}
  {bridge : Address} {call : Jaune.Frame} {start : Frame.Running} {input : Bytes} {ctx : CallContext}

private theorem native (fork : ctx.block.fork ∈ verifier.forks) {account : Address}
    (listed : account ∈ Verifier.deployed.precompiles) : ctx.block.rules.isPrecompile account := by
  change (Fork.ruleSet ctx.block.fork).isPrecompile account
  have covered : ctx.block.fork ∈ Verifier.deployed.forks := by
    cases verifier with
    | deployed => exact fork
    | native => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ fork)
  generalize ctx.block.fork = f at covered
  simp only [Verifier.forks, Verifier.precompiles, List.mem_cons, List.not_mem_nil, or_false]
    at covered listed
  rcases covered with rfl | rfl | rfl | rfl | rfl <;> rcases listed with rfl | rfl | rfl <;> decide

private theorem direct (asked : verifier.AskedForStep call input) {account : Address}
    (listed : account ∈ verifier.precompiles) :
    getDelegatedCodeAddress (call.checkpoint.world.state.get account).code = none :=
  ite_eq_right (asked.precompiles account listed)

/-- What the rule says of a call that succeeded is so. -/
theorem stepRule_sound (asked : verifier.AskedForStep call input)
    (truthful : BridgeIsTruthful verifier setting bridge call) (entered : enter call = .run start)
    (fork : ctx.block.fork ∈ verifier.forks)
    (asker : ctx.recipient = verifier.asker call.message.context.recipient) :
    (stepRule verifier setting questions bridge ctx).SoundIn (SiteIn (runOf start))
      (Act.In (runOf start)) call.checkpoint.world ctx := by
  have rules := (Verifier.walkRules fork).noStateGas
  have power : (verifier.powerRule ctx).SoundIn (SiteIn (runOf start)) (Act.In (runOf start))
      call.checkpoint.world ctx := by
    cases verifier with
    | deployed =>
      exact CallRule.modexp_sound rules (native fork (by decide)) (direct asked (by decide))
    | native => exact CallRule.none_sound
  exact (((CallRule.sha256_sound rules (native fork (by decide))
    (direct asked (by cases verifier <;> decide))).or
    power).or
    (CallRule.pointEvaluation_sound rules (native fork (by decide))
    (direct asked (by cases verifier <;> decide)))).or
    (truthful.sound entered rules asker rfl)

/-- The calls that the rule answers succeed. -/
theorem stepRule_live {about : Inbox → Nat → Prop} (asked : verifier.AskedForStep call input)
    (answers : BridgeAnswersAbout verifier setting bridge about call)
    (known : ∀ inbox index, (inbox, index) ∈ questions → about inbox index.toNat)
    (entered : enter call = .run start) (covered : ctx.block.fork ∈ verifier.forks)
    (asker : ctx.recipient = verifier.asker call.message.context.recipient)
    (depth : 2 ≤ ctx.depthLeft) :
    (stepRule verifier setting questions bridge ctx).LiveAt (Visited (runOf start))
      call.checkpoint.world ctx := by
  have fork := Verifier.walkRules covered
  have deep : ctx.depthLeft ≠ 0 := by omega
  rintro a out c H (((h | h) | h) | h)
  · exact CallRule.Live.at (CallRule.sha256_live fork deep (native covered (by decide))
      (direct asked (by cases verifier <;> decide))) h
  · cases verifier with
    | deployed =>
      exact CallRule.Live.at (CallRule.modexp_live fork deep (native covered (by decide))
        (direct asked (by decide))) h
    | native => exact False.elim h
  · exact CallRule.Live.at (CallRule.pointEvaluation_live fork deep (native covered (by decide))
      (direct asked (by cases verifier <;> decide))) h
  · exact answers.live known entered fork depth asker rfl h

/-! ## The step -/

/-- An evaluation that does not finish. -/
def _root_.Blanc.Lift.End.Refuses (e : End) : Prop := ∀ out size, e ≠ .finished out size

/-- What a program evaluates to is what the check gives, for the proof bytes `read`. The evaluation
depends on what the Bridge is asked. -/
def Follows (evaluates : List (Inbox × BitVec 64) → End → Nat → List Act → Prop)
    (context : Context) (limit step : Nat) (before : Hash32) (read : Bytes) : Prop :=
  match check context step before read with
  | some checked => ∃ size c H,
      evaluates checked.questions (.finished checked.after.toBytes size) c H ∧
      Lists H checked ∧ (checked.Short → c + calculateMemoryGasCost size ≤ limit)
  | none => ∃ questions e c H, evaluates questions e c H ∧ e.Refuses

end Blanc.Nitro

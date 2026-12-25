import Blanc.Chain.CallGrant
import Blanc.Lift.CalldataSelectorWord
import Blanc.Lift.NitroOsp.Bridge.Proxy.Answer
import Blanc.Lift.NitroOsp.Entry.Lift
import Blanc.Lift.StaticCallStep
import Blanc.Lift.StaticReadTree
import Blanc.NativePilot.Nitro.Reads
import Blanc.Nitro.Osp.Headline

/-!
# The Bridge that is deployed on Ethereum gives its accumulators

The headlines take two premises about the Bridge, `BridgeIsTruthful` and `BridgeAnswers`. Here they
are proved for the Bridge of Arbitrum One, a proxy and its implementation, from their bytecode.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/-! ## The Bridge and its storage -/

/--
The Bridge of Arbitrum One. This is a proxy.
-/
def Bridge.address : Address := 0x8315177aB297bA92A06054cE80a67Ed4DBd7ed3a

/--
The contract whose code the proxy runs.
-/
def Bridge.implementationAddress : Address := 0xfE4749061Fb052c354aaC65b9Fb0cCD7e20D2418

/--
The admin of the proxy. The proxy does not hand on what its admin asks.
-/
def Bridge.adminAddress : Address := 0x554723262467F125Ac9e1cDFa9Ce15cc53822dbD

/--
How many accumulators the Bridge has for an inbox: the length of its array `delayedInboxAccs` or
`sequencerInboxAccs`.
-/
def bridgeCount (world : World) (bridge : Address) (inbox : Inbox) : Nat :=
  (Lift.NitroOsp.Bridge.recordCount world bridge inbox).toNat

/--
The Bridge's accumulator for message number `index`: what its storage has in this place of the
array.
-/
def bridgeAccumulator (world : World) (bridge : Address) (inbox : Inbox) (index : Nat) : Hash32 :=
  Lift.NitroOsp.Bridge.recordAt world bridge inbox index.toU256

/--
The Bridge of Arbitrum One is in place. This is read at the block of the call, since the admin of the
proxy, a contract that Arbitrum's governance controls, can put another implementation there.
-/
structure Bridge.InPlace (world : World) : Prop where
  /-- The proxy has its code. -/
  proxy : codeAt world address = Lift.NitroOsp.Bridge.Proxy.code
  /-- Its storage names the implementation. -/
  implementation : Lift.NitroOsp.Bridge.implementation world address = implementationAddress
  /-- The implementation has its code. -/
  code : codeAt world implementationAddress = Lift.NitroOsp.Bridge.Impl.code
  /-- Its storage names the admin. -/
  admin : Lift.NitroOsp.Bridge.admin world address = adminAddress

/--
The accumulators of the setting are those that the Bridge has. Nothing is asked about messages that
the Bridge does not have yet.
-/
def Bridge.Has (setting : Setting) (world : World) : Prop :=
  ∀ inbox index, index < bridgeCount world address inbox →
    setting.accumulator inbox index = bridgeAccumulator world address inbox index

/--
Every question for an accumulator in this call can be answered: the accumulator is there, and the
question comes without value and not from the proxy's admin.
-/
def Bridge.AskedWell (world : World) (call : Jaune.Frame) : Prop :=
  ∀ made inside after, .call made inside after ∈ activity call →
    ∀ inbox index, AsksAccumulator address inbox index made →
      index.toNat < bridgeCount world address inbox ∧
        made.message.context.value = 0 ∧ made.message.context.caller ≠ adminAddress

/-! ## Reading keeps the Bridge in place -/

section Reads

open Lift Lift.NitroOsp.Bridge

variable {before after : World}

private theorem word_kept (kept : ReadsKept before after) (account : Address) (slot : U256) :
    Lift.NitroOsp.Bridge.word after account slot = Lift.NitroOsp.Bridge.word before account slot :=
  kept.words account slot

private theorem recordAt_kept (kept : ReadsKept before after) (account : Address) (inbox : Inbox)
    (index : U256) : recordAt after account inbox index = recordAt before account inbox index :=
  word_kept kept _ _

private theorem recordCount_kept (kept : ReadsKept before after) (account : Address)
    (inbox : Inbox) : recordCount after account inbox = recordCount before account inbox :=
  word_kept kept _ _

private theorem codeAt_kept (kept : ReadsKept before after) {account : Address} {code : ByteArray}
    (here : codeAt before account = code) (size : code.size ≠ 0) : codeAt after account = code :=
  (kept.code account (by
    rw [show (before.state.get account).code = code from here]
    exact size)).trans here

theorem Bridge.InPlace.kept (place : Bridge.InPlace before) (kept : ReadsKept before after) :
    Bridge.InPlace after where
  proxy := codeAt_kept kept place.proxy (by rw [Proxy.code_size]; decide)
  implementation := (congrArg U256.toAddress (word_kept kept _ _)).trans place.implementation
  code := codeAt_kept kept place.code (by rw [Impl.code_size]; decide)
  admin := (congrArg U256.toAddress (word_kept kept _ _)).trans place.admin

end Reads

/-! ## The question -/

section Question

open Lift Lift.NitroOsp.Bridge

private theorem selector_bytes (inbox : Inbox) :
    (Bytes.keccak (asciiBytes inbox.getter)).toBytes.take 4 =
      match inbox with
      | .delayed => [0xd5, 0x71, 0x9d, 0xc2]
      | .sequencer => [0x16, 0xbf, 0x55, 0x79] := by
  cases inbox <;> decide +kernel

private theorem question_length (inbox : Inbox) (word : U256) :
    (callData inbox.getter word.toBytes).length = 36 := by
  rw [callData, selector_bytes, List.length_append, U256.length_toBytes]
  cases inbox <;> rfl

private theorem question_selector (inbox : Inbox) (word : U256) :
    Bytes.toU256 ((callData inbox.getter word.toBytes).sliceD (U256.toNat 0) 32 0) >>>
      (0xe0 : U256).toNat = getterSelector inbox := by
  have key : ∀ (bytes : Bytes) (selector : U256), bytes.length = 4 →
      (Bytes.toU256 bytes).toNat < 2 ^ 32 → (Bytes.toU256 bytes).toNat.toU256 = selector →
      Bytes.toU256 ((bytes ++ word.toBytes).sliceD 0 32 0) >>> (0xe0 : Nat) =
        selector := by
    rintro bytes _ length small rfl
    refine calldataSelectorWord_shr ?_ small
    rw [calldataSelector, List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  rw [callData, selector_bytes, show (0xe0 : U256).toNat = 0xe0 by decide +kernel,
    show (0 : U256).toNat = 0 by decide +kernel]
  have delayed := key [0xd5, 0x71, 0x9d, 0xc2] 0xd5719dc2 rfl (by decide +kernel)
    (by decide +kernel)
  have sequencer := key [0x16, 0xbf, 0x55, 0x79] 0x16bf5579 rfl (by decide +kernel)
    (by decide +kernel)
  cases inbox <;> dsimp only [getterSelector]
  · exact sequencer
  · exact delayed

private theorem question_argument (inbox : Inbox) (word : U256) :
    Bytes.toU256 ((callData inbox.getter word.toBytes).sliceD (U256.toNat 4) 32 0) = word := by
  rw [callData, selector_bytes]
  have whole : word.toBytes.sliceD 0 32 0 = word.toBytes := by
    have all := bytes_window_all word.toBytes 0
    rwa [U256.length_toBytes] at all
  cases inbox <;>
  · change Bytes.toU256 (word.toBytes.sliceD 0 32 0) = word
    rw [whole, U256.toU256_toBytes]

/-- A frame with this question, in a world where the Bridge is in place. -/
private theorem asked_of_question {ctx : CallContext} {world : World} {inbox : Inbox}
    {index : BitVec 64} (place : Bridge.InPlace world) (rules : WalkRules ctx.block.fork)
    (recipient : ctx.recipient = Bridge.address) (code : ctx.code = Proxy.code)
    (question : ctx.calldata = callData inbox.getter (wordOf index.toNat)) :
    Proxy.Asked ctx world inbox index.toNat.toU256 where
  runtime := code
  fork := rules
  size := by rw [question]; exact question_length _ _
  sel := by rw [question]; exact question_selector _ _
  arg := by rw [question]; exact question_argument _ _
  direct := by rw [recipient, place.implementation]; exact place.code
  ordinary := by
    rw [recipient, place.implementation]
    exact rules.not_precompile (a := Bridge.implementationAddress) (by decide +kernel)

end Question

/-! ## One question -/

section One

open Lift Lift.NitroOsp.Bridge

variable {r : Frame.Running} {f : Jaune.Frame} {p : Pending} {pc : Nat} {inbox : Inbox}
  {index : BitVec 64}

/-- A call that is made without value to an account that is no precompile runs its code. -/
private theorem enter_done_fails {result : Except Fault Frame.Result} {a : Address}
    (target : f.message.codeAddress = some a)
    (ordinary : ¬ f.message.context.block.rules.isPrecompile a) (done : enter f = .done result) :
    (∃ fault, result = .error fault) ∧ f.message.context.value ≠ 0 := by
  unfold enter enterWith at done
  dsimp only at done
  cases moved : f.message.transfer f.enteredWorld with
  | error fault =>
    rw [moved] at done
    cases done
    refine ⟨⟨_, rfl⟩, fun none => ?_⟩
    unfold Message.transfer at moved
    rw [ite_eq_right fun both => both.2 none] at moved
    cases moved
  | ok world =>
    rw [moved, target] at done
    dsimp only at done
    rw [ite_eq_right fun both => ordinary 
      (of_decide_eq_true ((Bool.and_eq_true _ _).mp both).2)] at done
    cases done

/-- What a call to the Bridge with a getter's input starts. -/
private theorem question_starts (hs : step r = .ok (.spawn f p pc))
    (rules : WalkRules r.context.block.fork) (place : Bridge.InPlace r.state.world)
    (kind : f.message.kind = .call) (target : f.message.codeAddress = some Bridge.address)
    (recipient : f.message.context.recipient = Bridge.address) :
    WalkRules f.message.context.block.fork ∧ f.message.context.code = Proxy.code ∧
      ¬ f.message.context.block.rules.isPrecompile Bridge.address := by
  have rules' : WalkRules f.message.context.block.fork := by rw [step_spawn_block hs]; exact rules
  exact ⟨rules', spawn_direct_code hs rules.noStateGas kind target recipient place.proxy
    (fun valid => absurd (Proxy.code_size.symm.trans valid.1) (by decide)),
    rules'.not_precompile (a := Bridge.address) (by decide +kernel)⟩

/-- The state in which the Bridge's code starts. -/
private theorem start_shape {cr : Frame.Running} (entered : enter f = .run cr) :
    cr = ⟨0, f.message.context, cr.state⟩ ∧
      Sh cr.state.world cr.state [] Memory.empty f.message.gas 0 := by
  obtain ⟨zero, context, machine⟩ := Frame.enterWith_run entered
  refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _, rfl⟩
  · rcases cr with ⟨_, _, _⟩
    cases zero
    cases context
    rfl
  all_goals rw [machine]; rfl

variable {result : Except Fault Frame.Result} {world : World}

/-- **The Bridge tells the truth.** Whatever a call with a getter's input returns, from any caller,
with any gas and any value, static or not, the message exists and the output is its accumulator. -/
theorem Bridge.reply_is_accumulator (hs : step r = .ok (.spawn f p pc))
    (rules : WalkRules r.context.block.fork) (place : Bridge.InPlace world)
    (here : ReadsKept world r.state.world) (kind : f.message.kind = .call)
    (target : f.message.codeAddress = some Bridge.address)
    (recipient : f.message.context.recipient = Bridge.address)
    (question : f.message.context.calldata = callData inbox.getter (wordOf index.toNat))
    (ran : enter f = .done result ∨ ∃ cr, enter f = .run cr ∧ ReadsKept world cr.state.world ∧
      result = Frame.run cr >>= settle f)
    {output : Bytes} (reply : replyBytes? result = some output) :
    index.toNat < bridgeCount world address inbox ∧
      output = (bridgeAccumulator world address inbox index.toNat).toBytes := by
  obtain ⟨rules', code, ordinary⟩ :=
    question_starts hs rules (place.kept here) kind target recipient
  rcases ran with done | ⟨cr, entered, there, rfl⟩
  · obtain ⟨⟨fault, rfl⟩, _⟩ := enter_done_fails target ordinary done
    cases reply
  obtain ⟨start, shape⟩ := start_shape entered
  have asked := asked_of_question (place.kept there) rules' recipient code question
  cases ended : Frame.run cr with
  | error fault => rw [ended] at reply; cases reply
  | ok last =>
    rw [ended] at reply
    change replyBytes? (settle f last) = _ at reply
    cases settled : settle f last with
    | error fault => rw [settled] at reply; cases reply
    | ok final =>
      rw [settled] at reply
      cases final with
      | success out gasLeft meter after substate trail =>
        cases reply
        obtain ⟨o, rfl, _⟩ := settled_success kind settled
        rw [start] at ended
        obtain ⟨inside, same⟩ := Proxy.finished asked shape ended
        rw [recipient] at inside same
        rw [recordAt_kept there] at same
        rw [recordCount_kept there, U256.lt_iff_toNat_lt_toNat,
          U256.toNat_toU256_of_lt (Nat.lt_trans index.isLt (by decide))] at inside
        exact ⟨inside, same⟩
      | revert => cases reply
      | halt => cases reply

/-- **The Bridge answers.** A call with a getter's input, with 12,000 gas, room for one more call,
no value and another caller than the proxy's admin, returns the accumulator of a message that exists,
and uses 11,952 gas or less. -/
theorem Bridge.replies (hs : step r = .ok (.spawn f p pc))
    (rules : WalkRules r.context.block.fork) (place : Bridge.InPlace world)
    (here : ReadsKept world r.state.world) (kind : f.message.kind = .call)
    (target : f.message.codeAddress = some Bridge.address)
    (recipient : f.message.context.recipient = Bridge.address)
    (question : f.message.context.calldata = callData inbox.getter (wordOf index.toNat))
    (ran : enter f = .done result ∨ ∃ cr, enter f = .run cr ∧ ReadsKept world cr.state.world ∧
      result = Frame.run cr >>= settle f)
    (gas : 12000 ≤ f.message.gas) (depth : 1 ≤ f.message.context.depthLeft)
    (value : f.message.context.value = 0) (caller : f.message.context.caller ≠ adminAddress)
    (inside : index.toNat < bridgeCount world address inbox) :
    ReturnsWithin 11952 f.message result
      (bridgeAccumulator world address inbox index.toNat).toBytes := by
  obtain ⟨rules', code, ordinary⟩ :=
    question_starts hs rules (place.kept here) kind target recipient
  rcases ran with done | ⟨cr, entered, there, rfl⟩
  · exact ((enter_done_fails target ordinary done).2 value).elim
  obtain ⟨start, shape⟩ := start_shape entered
  have asked := asked_of_question (place.kept there) rules' recipient code question
  obtain ⟨o, ended, spent⟩ := Proxy.finishes asked shape gas
    (spawn_gas_lt hs rules.noStateGas kind value) (Nat.pos_iff_ne_zero.mp depth) value
    (by rw [recipient, (place.kept there).admin]; exact caller)
    (by
      rw [recipient, recordCount_kept there, U256.lt_iff_toNat_lt_toNat,
        U256.toNat_toU256_of_lt (Nat.lt_trans index.isLt (by decide))]
      exact inside)
  rw [← start, recipient, recordAt_kept there] at ended
  exact ⟨_, _, _, _, _, (congrArg (· >>= settle f) ended).trans
    (MessageExecution.settle_ok_call f _ o kind), spent⟩

end One

/-! ## A whole call of a verifier -/

section Whole

open Lift

variable {verifier : Verifier} {call : Jaune.Frame} {input : Bytes}

/-- The forks of the headlines are under the walks' rules. -/
theorem Verifier.walkRules {fork : Fork} (covered : fork ∈ verifier.forks) : WalkRules fork := by
  refine walkRules_of_cancun_to_bpo2 ?_
  cases verifier <;>
    simp only [Verifier.forks, List.mem_cons, List.not_mem_nil, or_false] at covered ⊢
  · exact covered
  · exact .inr (.inr covered)

/-- A call without value starts on the state in which it is made. -/
private theorem plain_start (plain : IsPlain call) {start : Frame.Running}
    (entered : enter call = .run start) :
    start.state.world.state = call.checkpoint.world.state := by
  have moved := (enter_call_world plain.kind).1 start entered
  unfold Message.transfer at moved
  rw [ite_eq_right fun both => both.2 plain.value] at moved
  rw [← Except.ok.inj moved]

/-- **The verifiers only read.** The call of a verifier starts a tree of calls that keeps all
storage and every contract's code. -/
theorem Verifier.Asked.readTree (asked : verifier.Asked call input) {start : Frame.Running}
    (entered : enter call = .run start) :
    ReadTree call.checkpoint.world call.message.context.block
      ⟨start, _, Frame.Run.canonical start⟩ := by
  obtain ⟨zero, context, _⟩ := Frame.enterWith_run entered
  have state := plain_start asked.plain entered
  have code : start.context.code =
      codeAt call.checkpoint.world call.message.context.recipient := by
    rw [context]; exact asked.plain.code
  have quiet : codeAt call.checkpoint.world call.message.context.recipient ≠ .empty ∧
      SpineAll StaticRead ⟨start, _, Frame.Run.canonical start⟩ := by
    have place := asked.entry
    cases verifier with
    | deployed =>
      obtain ⟨-, entry⟩ := place
      rw [entry] at code ⊢
      exact ⟨fun none => absurd (Blanc.Lift.NitroOsp.Entry.code_size.symm.trans
        (congrArg ByteArray.size none)) (by decide),
        Blanc.Lift.NitroOsp.Entry.spine_staticRead code zero⟩
    | native =>
      change codeAt _ _ = _ at place
      rw [place] at code ⊢
      exact ⟨by decide +kernel, NativePilot.Nitro.spine_staticRead code zero⟩
  refine ⟨by rw [context], .of_state state, fun static => ⟨static, .inr (.inr ?_)⟩, .inr quiet.2⟩
  change (start.state.world.state.get start.context.recipient).code.size ≠ 0
  rw [context, state]
  intro none
  exact quiet.1 (ByteArray.ext (Array.eq_empty_of_size_eq_zero none))

/-- A question for an accumulator that is made in the call of a verifier, as the frame theorems take
it. -/
private theorem question_in_call (asked : verifier.Asked call input) {made : Call}
    {inside : List Item} {after : World} (member : .call made inside after ∈ activity call) :
    ∃ (r : Frame.Running) (f : Jaune.Frame) (p : Pending) (pc : Nat),
      step r = .ok (.spawn f p pc) ∧ WalkRules r.context.block.fork ∧
      ReadsKept call.checkpoint.world r.state.world ∧ made.message = f.message ∧
      f.message.kind = .call ∧
      (enter f = .done made.result ∨ ∃ cr, enter f = .run cr ∧
        ReadsKept call.checkpoint.world cr.state.world ∧
        made.result = Frame.run cr >>= settle f) := by
  have rules := Verifier.walkRules asked.fork
  unfold activity at member
  cases entered : enter call with
  | done result => rw [entered] at member; cases member
  | run start =>
    rw [entered] at member
    obtain ⟨r, f, p, pc, hs, block, kept, _, message, kind, ran⟩ :=
      (asked.readTree entered).tried_call rules.noStateGas member
    exact ⟨r, f, p, pc, hs, by rw [block]; exact rules, kept, message, kind, ran⟩

private theorem Bridge.InPlace.runsItsCode (inPlace : Bridge.InPlace call.checkpoint.world) :
    BridgeRunsItsCode Bridge.address call := by
  unfold BridgeRunsItsCode
  rw [inPlace.proxy]
  exact fun valid =>
    absurd (Lift.NitroOsp.Bridge.Proxy.code_size.symm.trans valid.1) (by decide)

/--
In a call of either verifier the Bridge of Arbitrum One tells the truth, if it is in place when the
verifier is called and the accumulators of the setting are those that it has.
-/
theorem Bridge.isTruthful {setting : Setting}
    (asked : verifier.Asked call input)
    (inPlace : Bridge.InPlace call.checkpoint.world)
    (accumulators : Bridge.Has setting call.checkpoint.world) :
    BridgeIsTruthful setting Bridge.address call := by
  refine ⟨inPlace.runsItsCode, ?_⟩
  intro made inside after member inbox index question output reply
  obtain ⟨r, f, p, pc, hs, rules, kept, message, kind, ran⟩ := question_in_call asked member
  rw [AsksAccumulator, message] at question
  obtain ⟨there, same⟩ := Bridge.reply_is_accumulator hs rules inPlace kept kind question.1.1
    question.1.2 question.2 ran reply
  rw [accumulators _ _ there]
  exact same

/--
In a call of either verifier the Bridge of Arbitrum One answers, if it is in place when the verifier
is called, the accumulators of the setting are those that it has, and every question can be answered.
-/
theorem Bridge.answers {setting : Setting}
    (asked : verifier.Asked call input)
    (inPlace : Bridge.InPlace call.checkpoint.world)
    (accumulators : Bridge.Has setting call.checkpoint.world)
    (askedWell : Bridge.AskedWell call.checkpoint.world call) :
    BridgeAnswers setting Bridge.address call := by
  refine ⟨inPlace.runsItsCode, ?_⟩
  intro made inside after member inbox index question resources
  obtain ⟨there, value, caller⟩ := askedWell made inside after member inbox index question
  obtain ⟨r, f, p, pc, hs, rules, kept, message, kind, ran⟩ := question_in_call asked member
  rw [AsksAccumulator, message] at question
  rw [message] at resources value caller ⊢
  rw [accumulators _ _ there]
  obtain ⟨gasLeft, meter, world, substate, trail, result, spent⟩ :=
    Bridge.replies hs rules inPlace kept kind question.1.1 question.1.2 question.2 ran
      (Nat.le_trans (by decide) resources.1) resources.2 value caller there
  exact ⟨gasLeft, meter, world, substate, trail, result, Nat.le_trans spent (by omega)⟩

/--
The messages of an inbox that a step asks the Bridge about: the one that it reads and the one before
it, and for a batch also the last of the delayed messages that the batch counts.
-/
def Supply.AsksAbout (supply : Supply) (inbox : Inbox) (index : Nat) : Prop :=
  match supply with
  | .message read number content =>
    (inbox = read ∧ (index = number.toNat ∨ index + 1 = number.toNat)) ∨
      (read = .sequencer ∧ inbox = .delayed ∧
        index + 1 = delayedCount content)
  | _ => False

/--
The Bridge has the message that a step reads, and for a batch also the delayed messages that it
counts.
-/
def Supply.OnBridge (supply : Supply) (world : World) : Prop :=
  match supply with
  | .message inbox index content =>
    index.toNat < bridgeCount world Bridge.address inbox ∧
      (inbox = .sequencer → delayedCount content ≤
        bridgeCount world Bridge.address .delayed)
  | _ => True

/--
For an honest party: the Bridge of Arbitrum One answers in the call of a verifier if it has the
message that the step reads and, for a batch, the delayed messages that the batch counts.

`questions` is about the verifier's own code: it asks about no other messages, sends no value, and
is not the proxy's admin.
-/
theorem Bridge.answers_step {setting : Setting} {supply : Supply}
    (asked : verifier.Asked call input)
    (inPlace : Bridge.InPlace call.checkpoint.world)
    (accumulators : Bridge.Has setting call.checkpoint.world)
    (messages : supply.OnBridge call.checkpoint.world)
    (questions : ∀ made inside after, .call made inside after ∈ activity call →
      ∀ inbox index, AsksAccumulator Bridge.address inbox index made →
        supply.AsksAbout inbox index.toNat ∧ made.message.context.value = 0 ∧
          made.message.context.caller ≠ Bridge.adminAddress) :
    BridgeAnswers setting Bridge.address call := by
  refine Bridge.answers asked inPlace accumulators
    fun made inside after member inbox index question => ?_
  obtain ⟨about, rest⟩ := questions made inside after member inbox index question
  refine ⟨?_, rest⟩
  cases supply with
  | message read number content =>
    obtain ⟨there, counted⟩ := messages
    rcases about with ⟨rfl, same | before⟩ | ⟨batch, rfl, last⟩
    · rw [same]; exact there
    · omega
    · have := counted batch
      omega
  | nothing | preimage | module => exact about.elim

end Whole

end Blanc.Nitro

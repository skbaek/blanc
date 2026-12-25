import Blanc.Lift.NitroOsp.Entry.Forth
import Blanc.Lift.NitroOsp.HostIo.Forth
import Blanc.Lift.NitroOsp.Math.Forth
import Blanc.Lift.NitroOsp.Memory.Forth
import Blanc.Lift.NitroOsp.Prover0.Forth
import Blanc.Nitro.Osp.Bridge
import Blanc.Nitro.Osp.BridgeCall
import Blanc.Nitro.Osp.Reduction

/-!
# The five deployed contracts together

Internal. Which contract calls which, and what it is told. Three provers make no call. The prover
for host functions calls three precompiles and the Bridge (`hostRule`). The entry calls the four
provers (`entryRule`). `entrySound` and `entryLive` say that this is so in every call of the
deployed verifier that the headlines are about.
-/

namespace Blanc.Nitro.Deployed

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift Blanc.Lift.NitroOsp

abbrev prover0Address : Address := 0x35FBC5F03d86E88973B06Fb9C5a913D54AbdF731
abbrev memoryAddress : Address := 0xe0ba77e0E24de5369e3B268Ea79fDe716e2EC48b
abbrev mathAddress : Address := 0xaB9596a0aaF28bc798c453434EC2DC0F8F0bF921

variable (setting : Setting) (questions : List (Inbox × BitVec 64)) (bridge : Address)
  (W : World)

/-! ## How the frames are evaluated -/

/-- What `OneStepProver0` evaluates to in a context. It makes no call. -/
abbrev prover0 : CallContext → End → Nat → List Act → Prop :=
  Prover0.cert.evaluates (fun _ => .none) W

/-- What `OneStepProverMemory` evaluates to in a context. It makes no call. -/
abbrev memory : CallContext → End → Nat → List Act → Prop :=
  Memory.cert.evaluates (fun _ => .none) W

/-- What `OneStepProverMath` evaluates to in a context. It makes no call. -/
abbrev math : CallContext → End → Nat → List Act → Prop :=
  Math.cert.evaluates (fun _ => .none) W

/-- The calls of `OneStepProverHostIo`: SHA-256, modular exponentiation, point evaluation and the
Bridge. -/
def hostRule (ctx : CallContext) : CallRule :=
  ((CallRule.sha256.or (.modexp ctx.block.rules)).or .pointEvaluation).or
    (bridgeRule setting questions bridge)

/-- What `OneStepProverHostIo` evaluates to in a context. -/
abbrev host : CallContext → End → Nat → List Act → Prop :=
  HostIo.cert.evaluates (hostRule setting questions bridge) W

/-- The calls of `OneStepProofEntry`: the four provers. -/
def entryRule (ctx : CallContext) : CallRule :=
  (((CallRule.contract W ctx prover0Address (prover0 W)).or
    (.contract W ctx memoryAddress (memory W))).or
    (.contract W ctx mathAddress (math W))).or
    (.contract W ctx hostIoAddress (host setting questions bridge W))

/-- What `OneStepProofEntry` evaluates to in a context. -/
abbrev entry : CallContext → End → Nat → List Act → Prop :=
  Entry.cert.evaluates (entryRule setting questions bridge W) W

/-! ## In a call of the verifier -/

variable {setting : Setting} {questions : List (Inbox × BitVec 64)} {bridge : Address} {W : World}
variable {call : Jaune.Frame} {start : Frame.Running} {input : Bytes}

private theorem no_delegate {account : Address} (h : ¬ isValidDelegation (codeAt W account)) :
    getDelegatedCodeAddress (W.state.get account).code = none :=
  ite_eq_right h

private theorem empty_no_delegate {account : Address} (h : codeAt W account = .empty) :
    getDelegatedCodeAddress (W.state.get account).code = none :=
  no_delegate (by rw [h]; decide)

/-- What the calls below the entry need of a context. -/
structure Covers (call : Jaune.Frame) (ctx : CallContext) : Prop where
  fork : ctx.block.fork ∈ Verifier.deployed.forks

theorem Covers.walk {ctx : CallContext} (covers : Covers call ctx) : WalkRules ctx.block.fork :=
  Verifier.walkRules covers.fork

theorem Covers.static {ctx : CallContext} (covers : Covers call ctx) (target : Address)
    (input : Bytes) : Covers call (staticContext W ctx target input) := ⟨covers.fork⟩

private theorem native {ctx : CallContext} (covers : Covers call ctx) {account : Address}
    (listed : account ∈ precompiles) : ctx.block.rules.isPrecompile account := by
  obtain ⟨fork⟩ := covers
  change (Fork.ruleSet ctx.block.fork).isPrecompile account
  generalize ctx.block.fork = f at fork
  simp only [Verifier.forks, precompiles, List.mem_cons, List.not_mem_nil, or_false] at fork listed
  rcases fork with rfl | rfl | rfl | rfl | rfl <;> rcases listed with rfl | rfl | rfl <;> decide

variable (asked : Verifier.deployed.AskedForStep call input)
include asked

private theorem prover {slot : Nat} {address : Address} {code : ByteArray}
    (listed : provers[slot]? = some (address, code)) (size : code.size ≠ 23) :
    codeAt call.checkpoint.world address = code ∧
      getDelegatedCodeAddress (call.checkpoint.world.state.get address).code = none := by
  have place := (asked.provers slot _ listed).1
  exact ⟨place, no_delegate (by rw [place]; exact fun valid => size valid.1)⟩

theorem hostSound (truthful : BridgeIsTruthful .deployed setting bridge call)
    (entered : enter call = .run start) {ctx : CallContext} (covers : Covers call ctx)
    (reader : ctx.recipient = hostIoAddress) :
    (hostRule setting questions bridge ctx).SoundIn (SiteIn (runOf start)) (Act.In (runOf start))
      call.checkpoint.world ctx := by
  have rules := covers.walk.noStateGas
  have clear := fun account listed => empty_no_delegate (asked.precompiles account listed)
  exact (((CallRule.sha256_sound rules (native covers (by decide)) (clear 2 (by decide))).or
    (CallRule.modexp_sound rules (native covers (by decide)) (clear 5 (by decide)))).or
    (CallRule.pointEvaluation_sound rules (native covers (by decide)) (clear 10 (by decide)))).or
    (truthful.sound entered rules reader rfl)

theorem hostLive {about : Inbox → Nat → Prop}
    (answers : BridgeAnswers .deployed setting bridge about call)
    (known : ∀ inbox index, (inbox, index) ∈ questions → about inbox index.toNat)
    (entered : enter call = .run start) {ctx : CallContext} (covers : Covers call ctx)
    (reader : ctx.recipient = hostIoAddress)
    (depth : 2 ≤ ctx.depthLeft) :
    (hostRule setting questions bridge ctx).LiveAt (Visited (runOf start)) call.checkpoint.world
      ctx := by
  have fork := covers.walk
  have deep : ctx.depthLeft ≠ 0 := by omega
  have clear := fun account listed => empty_no_delegate (asked.precompiles account listed)
  rintro a out c H (((h | h) | h) | h)
  · exact CallRule.Live.at (CallRule.sha256_live fork deep (native covers (by decide))
      (clear 2 (by decide))) h
  · exact CallRule.Live.at (CallRule.modexp_live fork deep (native covers (by decide))
      (clear 5 (by decide))) h
  · exact CallRule.Live.at (CallRule.pointEvaluation_live fork deep (native covers (by decide))
      (clear 10 (by decide))) h
  · exact answers.live known entered fork depth reader rfl h

theorem entrySound (truthful : BridgeIsTruthful .deployed setting bridge call)
    (entered : enter call = .run start) {ctx : CallContext} (covers : Covers call ctx) :
    (entryRule setting questions bridge call.checkpoint.world ctx).SoundIn (SiteIn (runOf start))
      (Act.In (runOf start)) call.checkpoint.world ctx := by
  have rules := covers.walk.noStateGas
  have far := fun address high => covers.walk.not_precompile (a := address) high
  obtain ⟨code0, direct0⟩ := prover asked (slot := 0) rfl (by decide +kernel)
  obtain ⟨code1, direct1⟩ := prover asked (slot := 1) rfl (by decide +kernel)
  obtain ⟨code2, direct2⟩ := prover asked (slot := 2) rfl (by decide +kernel)
  obtain ⟨code3, direct3⟩ := prover asked (slot := 3) rfl (by decide +kernel)
  exact (((CallRule.contract_sound rules (far _ (by decide)) direct0 fun _ =>
      Cert.calleeSound Prover0.cert_check code0 CallRule.none_sound).or
    (CallRule.contract_sound rules (far _ (by decide)) direct1 fun _ =>
      Cert.calleeSound Memory.cert_check code1 CallRule.none_sound)).or
    (CallRule.contract_sound rules (far _ (by decide)) direct2 fun _ =>
      Cert.calleeSound Math.cert_check code2 CallRule.none_sound)).or
    (CallRule.contract_sound rules (far _ (by decide)) direct3 fun input =>
      Cert.calleeSound HostIo.cert_check code3
        (hostSound asked truthful entered (covers.static hostIoAddress input) rfl))

theorem entryLive {about : Inbox → Nat → Prop}
    (answers : BridgeAnswers .deployed setting bridge about call)
    (known : ∀ inbox index, (inbox, index) ∈ questions → about inbox index.toNat)
    (entered : enter call = .run start) {ctx : CallContext} (covers : Covers call ctx)
    (depth : 3 ≤ ctx.depthLeft) :
    (entryRule setting questions bridge call.checkpoint.world ctx).LiveAt (Visited (runOf start))
      call.checkpoint.world ctx := by
  have fork := covers.walk
  have deep : ctx.depthLeft ≠ 0 := by omega
  have place := Place.visited (runOf start)
  have far := fun address high => fork.not_precompile (a := address) high
  obtain ⟨code0, direct0⟩ := prover asked (slot := 0) rfl (by decide +kernel)
  obtain ⟨code1, direct1⟩ := prover asked (slot := 1) rfl (by decide +kernel)
  obtain ⟨code2, direct2⟩ := prover asked (slot := 2) rfl (by decide +kernel)
  obtain ⟨code3, direct3⟩ := prover asked (slot := 3) rfl (by decide +kernel)
  have quiet : ∀ W ctx, CallRule.none.LiveAt (Visited (runOf start)) W ctx := fun _ _ _ _ _ _ no =>
    no.elim
  rintro a out c H (((h | h) | h) | h)
  · exact CallRule.contract_live fork deep place (far _ (by decide)) direct0 (fun _ =>
      Cert.calleeLive (R := fun _ => .none) Prover0.runs code0 place (quiet _ _)) h
  · exact CallRule.contract_live fork deep place (far _ (by decide)) direct1 (fun _ =>
      Cert.calleeLive (R := fun _ => .none) Memory.runs code1 place (quiet _ _)) h
  · exact CallRule.contract_live fork deep place (far _ (by decide)) direct2 (fun _ =>
      Cert.calleeLive (R := fun _ => .none) Math.runs code2 place (quiet _ _)) h
  · exact CallRule.contract_live fork deep place (far _ (by decide)) direct3 (fun input =>
      Cert.calleeLive (R := hostRule setting questions bridge) HostIo.runs code3 place
        (hostLive asked answers known entered (covers.static hostIoAddress input) rfl
          (by change 2 ≤ ctx.depthLeft - 1; omega))) h

end Blanc.Nitro.Deployed

import Blanc.Lift.NitroOsp.Entry.Forth
import Blanc.Lift.NitroOsp.HostIo.Forth
import Blanc.Lift.NitroOsp.Math.Forth
import Blanc.Lift.NitroOsp.Memory.Forth
import Blanc.Lift.NitroOsp.Prover0.Forth
import Blanc.Nitro.Osp.Calls

/-!
# The five deployed contracts together

Internal. Which contract calls which, and what it is told. Three provers make no call. The prover
for host functions calls three precompiles and the Bridge (`stepRule`). The entry calls the four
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

/-- What `OneStepProverHostIo` evaluates to in a context. -/
abbrev host : CallContext → End → Nat → List Act → Prop :=
  HostIo.cert.evaluates (stepRule .deployed setting questions bridge) W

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

/-- What the calls below the entry need of a context. -/
structure Covers (call : Jaune.Frame) (ctx : CallContext) : Prop where
  fork : ctx.block.fork ∈ Verifier.deployed.forks

theorem Covers.walk {ctx : CallContext} (covers : Covers call ctx) : WalkRules ctx.block.fork :=
  Verifier.walkRules covers.fork

theorem Covers.static {ctx : CallContext} (covers : Covers call ctx) (target : Address)
    (input : Bytes) : Covers call (staticContext W ctx target input) := ⟨covers.fork⟩

variable (asked : Verifier.deployed.AskedForStep call input)
include asked

private theorem prover {slot : Nat} {address : Address} {code : ByteArray}
    (listed : provers[slot]? = some (address, code)) (size : code.size ≠ 23) :
    codeAt call.checkpoint.world address = code ∧
      getDelegatedCodeAddress (call.checkpoint.world.state.get address).code = none := by
  have place := (asked.provers slot _ listed).1
  exact ⟨place, no_delegate (by rw [place]; exact fun valid => size valid.1)⟩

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
        (stepRule_sound asked truthful entered (covers.static hostIoAddress input).fork rfl))

theorem entryLive {about : Inbox → Nat → Prop}
    (answers : BridgeAnswersAbout .deployed setting bridge about call)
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
      Cert.calleeLive (R := stepRule .deployed setting questions bridge) HostIo.runs code3 place
        (stepRule_live asked answers known entered (covers.static hostIoAddress input).fork rfl
          (by change 2 ≤ ctx.depthLeft - 1; omega))) h

end Blanc.Nitro.Deployed

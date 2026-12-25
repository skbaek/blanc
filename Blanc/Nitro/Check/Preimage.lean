import Blanc.Nitro.Check.Memory
import Blanc.Nitro.Check.Rules

/-!
# Reading a preimage
-/

namespace Blanc.Nitro.Check

open Jaune

/-! ## The points of a blob -/

theorem reverseBits_mod : ∀ size value, reverseBits size (value % 2 ^ size) = reverseBits size value
  | 0, _ => rfl
  | size + 1, value => by
    have one : value % 2 ^ (size + 1) % 2 = value % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    have two : value % 2 ^ (size + 1) / 2 = value / 2 % 2 ^ size := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    unfold reverseBits
    rw [one, two, reverseBits_mod size]

theorem reverseBits_reverse (value : Nat) :
    reverseBits 12 value = (BitVec.ofNat 12 value).reverse.toNat := by
  have small : ∀ high < 64, ∀ low < 64, reverseBits 12 (64 * high + low) =
      (BitVec.ofNat 12 (64 * high + low)).reverse.toNat := by decide +kernel
  have := small (value % 2 ^ 12 / 64) (by omega) (value % 2 ^ 12 % 64) (by omega)
  rw [Nat.div_add_mod] at this
  rw [reverseBits_mod] at this
  rw [this]
  congr 2
  exact BitVec.eq_of_toNat_eq (Nat.mod_mod _ _)

theorem powMod_powMod (base first second modulus : Nat) :
    Nat.powMod (Nat.powMod base first modulus) second modulus =
      base ^ (first * second) % modulus := by
  rw [_root_.Nat.powMod_def, _root_.Nat.powMod_def, ← Nat.pow_mod, ← Nat.pow_mul]

/-- The constant of the programs is a power of 7, which generates the field. -/
theorem pointOf_eq (offset : Nat) :
    pointOf offset = 7 ^ ((blsModulus - 1) / 4096 *
      (BitVec.ofNat 12 (offset / 32)).reverse.toNat) % blsModulus := by
  have root : 10238227357739495823651030575849232062558860180284477541189508159991286009131 =
      Nat.powMod 7 ((blsModulus - 1) / 2 ^ 32) blsModulus := by decide +kernel
  have whole : (blsModulus - 1) / 4096 = (blsModulus - 1) / 2 ^ 32 * 2 ^ 20 := by decide +kernel
  unfold pointOf
  rw [root, powMod_powMod, reverseBits_reverse, whole, Nat.mul_assoc]

/-- The point of the word at an offset depends only on the number of the word. -/
theorem pointOf_word {offset : Nat} (aligned : offset % 32 = 0) :
    pointOf (32 * (offset / 32)) = pointOf offset := by
  rw [show 32 * (offset / 32) = offset by omega]

/-! ## The bytes that are read -/

/-- What an honest proof needs for the programs to accept it: a hash is checked only if the read
starts no later than the preimage ends, and a blob needs a proof that the precompile accepts. -/
def PreimageKind.Provable (blobProof hash content : Bytes) (offset : Nat) : PreimageKind → Prop
  | .keccak256 | .sha256 => offset ≤ content.length
  | .versionedHash => (blobProof.take 32 = hash ∧ Chain.PointEvaluationAccepted blobProof) ∧
      (offset < content.length → blobProof.extract 32 96 =
        (pointOf offset).toU256.toBytes ++ content.extract offset (offset + 32))

/-- What an honest proof shows of a preimage. -/
def PreimageKind.body (blobProof content : Bytes) : PreimageKind → Bytes
  | .versionedHash => blobProof
  | _ => content

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module}

/-- The programs read the bytes of the preimage that the rule is given. -/
theorem gives_preimage {setting : Setting} {kind : PreimageKind} {offset : Nat}
    {hash content : Bytes} (admitted : kind.admits setting hash content = true)
    (known : ¬ mode.honest → (Commitment.keccak (.raw content)).Within mode.supplied)
    (sha256 : ∀ input, mode.sha256 input → Bytes.sha256 input = Bytes.sha256 content →
      input = content)
    (points : ∀ input, mode.points input → ∀ index < 4096,
      input.extract 32 64 = (pointOf (32 * index)).toU256.toBytes →
      input.extract 64 96 = (setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32))
    (aligned : offset % 32 = 0)
    (provable : mode.honest → PreimageKind.Provable blobProof hash content offset kind)
    {proof : Proof} (honest : mode.honest → proof.rest = PreimageKind.body blobProof content kind) :
    Gives mode (fun piece proof' => piece = content.extract offset (offset + 32) ∧
      (mode.honest → proof'.rest = [])) (Reading.preimage kind.number offset hash proof) := by
  cases kind with
  | keccak256 =>
    have hashes : (Commitment.keccak (.raw content)).bytes = hash := of_decide_eq_true admitted
    change Gives mode _ ((Reading.compare (.keccak (.raw proof.rest)) hash >>= fun _ =>
      Reading.require (offset ≤ proof.rest.length) >>= fun _ =>
        pure (proof.rest.extract offset (offset + 32))) { proof with rest := [] })
    refine Gives.bind (good := fun _ proof' => proof.rest = content ∧ proof'.rest = []) ?_
      (fun _ proof' h => ?_) fun _ => by reading_grows
    · refine Gives.ask (fun mine => ?_) fun equal fair => ⟨?_, rfl⟩
      · rw [honest mine]
        exact hashes
      · by_cases mine : mode.honest
        · exact honest mine
        · exact (mode.binding mine).open (a := .raw proof.rest) (b := .raw content)
            ((fair.within mine (List.subset_append_right _ _)).mono fun _ h => .inl h)
            ((known mine).mono fun _ h => .inr h) (equal.trans hashes.symm)
    · refine Gives.ask (fun mine => ?_) fun _ _ => ⟨?_, fun _ => h.2⟩
      · rw [h.1]
        exact provable mine
      · rw [h.1]
  | sha256 =>
    have hashes : (Bytes.sha256 content).toBytes = hash := of_decide_eq_true admitted
    change Gives mode _ ((Reading.require ((Bytes.sha256 proof.rest).toBytes = hash) >>= fun _ =>
      (modify fun proof' : Proof =>
          { proof' with sha256 := proof.rest :: proof'.sha256 } : Reading Unit) >>= fun _ =>
        Reading.require (offset ≤ proof.rest.length) >>= fun _ =>
          pure (proof.rest.extract offset (offset + 32))) { proof with rest := [] })
    refine Gives.ask (fun mine => ?_) fun equal => ?_
    · rw [honest mine]
      exact hashes
    refine Gives.bind (good := fun _ proof' => proof.rest = content ∧ proof'.rest = []) ?_
      (fun _ proof' h => ?_) fun _ => by reading_grows
    · refine fun fair => ⟨?_, rfl⟩
      by_cases mine : mode.honest
      · exact honest mine
      · exact sha256 _ ((fair mine).sha256 _ List.mem_cons_self)
          (toBytes_inj (equal.trans hashes.symm))
    · refine Gives.ask (fun mine => ?_) fun _ _ => ⟨?_, fun _ => h.2⟩
      · rw [h.1]
        exact provable mine
      · rw [h.1]
  | versionedHash =>
    obtain ⟨blob, size⟩ := of_decide_eq_true admitted
    change Gives mode _ ((Reading.require (Chain.PointEvaluation.versionedHash proof.rest = hash) >>=
      fun _ => Reading.require (pointAccepted proof.rest) >>= fun _ =>
      (modify fun proof' : Proof =>
          { proof' with points := proof.rest :: proof'.points } : Reading Unit) >>= fun _ =>
      if 4096 * 32 ≤ offset then pure [] else
        Reading.require (Chain.PointEvaluation.z proof.rest = (pointOf offset).toU256.toBytes) >>=
          fun _ => pure (Chain.PointEvaluation.y proof.rest)) { proof with rest := [] })
    refine Gives.ask (fun mine => ?_) fun equal => ?_
    · rw [honest mine]
      exact (provable mine).1.1
    refine Gives.ask (fun mine => ?_) fun accepted => ?_
    · rw [honest mine]
      exact pointAccepted_iff.mpr (provable mine).1.2
    refine Gives.bind (good := fun _ proof' => (¬ mode.honest → mode.points proof.rest) ∧
      proof'.rest = []) ?_ (fun _ proof' h => ?_) fun _ => by reading_grows
    · exact fun fair => ⟨fun mine => (fair mine).points _ List.mem_cons_self, rfl⟩
    have length := (pointAccepted_iff.mp accepted).length
    have second : Chain.PointEvaluation.z proof.rest = proof.rest.extract 32 64 := by
      rw [List.extract_eq_take_drop]
      rfl
    have third : Chain.PointEvaluation.y proof.rest = proof.rest.extract 64 96 := by
      rw [List.extract_eq_take_drop]
      rfl
    by_cases past : 4096 * 32 ≤ offset
    · rw [ite_eq_left past]
      refine fun _ => ⟨?_, fun _ => h.2⟩
      rw [List.extract_eq_take_drop, List.drop_of_length_le (size.trans_le past), List.take_nil]
    rw [ite_eq_right past]
    have inside := Nat.lt_of_not_le past
    -- The value and the point that an honest proof shows.
    have shown : mode.honest → proof.rest.extract 32 64 = (pointOf offset).toU256.toBytes ∧
        proof.rest.extract 64 96 = content.extract offset (offset + 32) := fun mine => by
      have both := (provable mine).2 (inside.trans_eq size.symm)
      rw [show blobProof = proof.rest from (honest mine).symm] at both
      have parts : proof.rest.extract 32 96 =
          proof.rest.extract 32 64 ++ proof.rest.extract 64 96 := by
        rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop,
          show 96 - 32 = 32 + 32 from rfl, List.take_add, List.drop_drop]
      refine List.append_inj (parts.symm.trans both) ?_
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop, length, U256.length_toBytes]
      rfl
    refine Gives.ask (fun mine => ?_) fun point _ => ⟨?_, fun _ => h.2⟩
    · rw [second]
      exact (shown mine).1
    · rw [third]
      by_cases mine : mode.honest
      · exact (shown mine).2
      · have := points _ (h.1 mine) (offset / 32) (by omega)
          (by rw [pointOf_word aligned, ← second, point])
        rw [this, show proof.rest.take 32 = hash from equal, ← blob,
          show 32 * (offset / 32) = offset by omega]

/-! ## The instruction in two parts -/

/-- The programs until they come to the preimage. -/
def preimageFront : Run (BitVec 32 × BitVec 32 × Bytes × List Hash32) := do
  let offset ← popInteger .w32
  let address ← popInteger .w32
  if offset.toNat % 32 ≠ 0 then trap
  let (content, path) ← readLeaf address.toNat
  return (offset, address, content, path)

/-- The rule until it comes to the preimage. -/
def preimageFrontRule : Execution (BitVec 32 × BitVec 32 × Bytes) := do
  let offset ← Execution.popInteger .w32
  let address ← Execution.popInteger .w32
  if offset.toNat % 32 ≠ 0 then Execution.fail
  let hash ← Execution.orFail ((← Execution.module).memory.readWord address.toNat)
  return (offset, address, hash)

theorem preimage_run (argument : Hash32) :
    Operation.run context argument .read_preimage = preimageFront >>= fun front => (do
      let piece ← read do
        .require ((← .number 1) = 0)
        .preimage argument.toNat front.1.toNat front.2.2.1
      deliver front.2.1.toNat front.2.2.1 piece front.2.2.2) := by
  unfold preimageFront
  rw [bind_assoc]
  refine congrArg (popInteger .w32 >>= ·) (funext fun offset => ?_)
  rw [bind_assoc]
  refine congrArg (popInteger .w32 >>= ·) (funext fun address => ?_)
  dsimp only
  split
  · rfl
  · rw [bind_assoc]
    rfl

theorem preimage_rule (setting : Setting) (kind : PreimageKind) :
    (Instruction.read_preimage kind).execute setting supply = preimageFrontRule >>= fun front =>
      (match supply with
      | .preimage content => do
        if kind.admits setting front.2.2 content = false then Execution.invalid
        Execution.deliver front.2.1.toNat
          (content.extract front.1.toNat (front.1.toNat + 32))
      | _ => Execution.invalid) := by
  unfold preimageFrontRule
  rw [bind_assoc]
  refine congrArg (Execution.popInteger .w32 >>= ·) (funext fun offset => ?_)
  rw [bind_assoc]
  refine congrArg (Execution.popInteger .w32 >>= ·) (funext fun address => ?_)
  dsimp only
  split
  · rfl
  · rw [bind_assoc]
    refine congrArg (Execution.module >>= ·) (funext fun current => ?_)
    rw [bind_assoc]
    rfl

theorem follows_preimageFront (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {left : Bytes} :
    Follows mode (Popped mode state
        ((module.memory.shownWord (integerAt state.active.values 1)).bytes ++ left) 0)
      preimageFront preimageFrontRule fun a b shown now =>
        a = (b.1, b.2.1, b.2.2, cellPath (cells module.memory.content) (b.2.1.toNat / 32)) ∧
        (b.1.toNat % 32 = 0 ∧ integerAt state.active.values 0 = b.1.toNat ∧
          integerAt state.active.values 1 = b.2.1.toNat) ∧
        module.memory.readWord b.2.1.toNat = some b.2.2 ∧ Popped mode state left 2 shown now := by
  unfold preimageFront preimageFrontRule
  refine (follows_popInteger (by decide) .w32).bind (fun offset offset' => ?_) fun _ => by run_grows
  refine .assume (fact := offset = offset' ∧ state.active.values[0]? = some (.i32 offset'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, top⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) .w32).bind (fun address address' => ?_) fun _ => by run_grows
  refine .assume (fact := address = address' ∧ state.active.values[1]? = some (.i32 address'))
    (fun _ _ h => ⟨h.1, h.2.1⟩) fun ⟨same, second⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  dsimp only
  refine .failIf Iff.rfl (fun _ _ h => h.stands.view) fun aligned _ => ?_
  refine follows_module (fun _ _ h => h) fun module' here' => ?_
  cases here.symm.trans here'
  refine follows_readLeaf (left := left) standing here (fun _ => ?_) (fun hash word => ?_)
    fun _ => by run_grows
  · rw [integerAt_eq second]
  · exact .pure fun _ _ h => ⟨rfl, ⟨not_not.mp aligned, integerAt_eq top, integerAt_eq second⟩,
      word, h⟩

/-- What the premises say of the preimage in the supply, as far as this instruction needs it. -/
theorem Carried.read_preimage (standing : Standing mode state)
    (here : state.modules[state.pc.module.toNat]? = some module) {kind : PreimageKind}
    (known : ¬ mode.honest → (supply.commitment context.setting).Within mode.supplied)
    (sha256 : ∀ content, supply = .preimage content → ∀ input, mode.sha256 input →
      Bytes.sha256 input = Bytes.sha256 content → input = content)
    (points : ∀ input, mode.points input → ∀ index < 4096,
      input.extract 32 64 = (pointOf (32 * index)).toU256.toBytes →
      input.extract 64 96 = (context.setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32))
    (provable : mode.honest → ∀ content, supply = .preimage content →
      integerAt state.active.values 0 % 32 = 0 →
      ∀ hash, module.memory.readWord (integerAt state.active.values 1) = some hash →
        PreimageKind.Provable blobProof hash content (integerAt state.active.values 0) kind) :
    Carried mode context supply blobProof state module (.read_preimage kind) := by
  refine ⟨.read_preimage, rfl, ?_⟩
  have argument : (Instruction.read_preimage kind).argument.digest.toNat = kind.number :=
    number_digest (by cases kind <;> decide)
  generalize (Instruction.read_preimage kind).argument.digest = digest at argument ⊢
  rw [preimage_run, preimage_rule, argument]
  have shown : (Instruction.shown state module supply blobProof (.read_preimage kind)).bytes =
      (module.memory.shownWord (integerAt state.active.values 1)).bytes ++
        ((Nitro.number 1 0).bytes ++ (match kind, supply with
          | .versionedHash, _ => Commitment.raw blobProof
          | _, .preimage content => .raw content
          | _, _ => .raw []).bytes) := by
    unfold Instruction.shown
    dsimp only
    rw [Commitment.bytes_append, Commitment.bytes_append, List.append_assoc]
    cases kind <;> cases supply <;> rfl
  rw [shown]
  refine (follows_preimageFront standing here).bind (fun a b => ?_) fun _ => by run_grows
  obtain ⟨offset, address, hash⟩ := b
  refine .assume (fact := a = (offset, address, hash,
      cellPath (cells module.memory.content) (address.toNat / 32)) ∧
      (offset.toNat % 32 = 0 ∧ integerAt state.active.values 0 = offset.toNat ∧
        integerAt state.active.values 1 = address.toNat) ∧
      module.memory.readWord address.toNat = some hash)
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) fun ⟨same, ⟨aligned, top, second⟩, word⟩ => ?_
  subst same
  refine Follows.weaken (before := Popped mode state _ 2) ?_ (fun _ _ h => h.2.2.2)
    fun _ _ _ _ h => h
  rw [top, second] at provable
  cases supply with
  | preimage content =>
    refine .iteRule (fun _ => .invalid) fun admitted => ?_
    have body : (match kind, Supply.preimage content with
        | .versionedHash, _ => Commitment.raw blobProof
        | _, .preimage content => .raw content
        | _, _ => .raw []).bytes = PreimageKind.body blobProof content kind := by
      cases kind <;> rfl
    rw [body]
    dsimp only
    refine (follows_read (fact := fun _ => True) (left := [])
      (content.extract offset.toNat (offset.toNat + 32)) (fun proof honest => ?_)
      ((follows_deliver standing here word ?_).weaken (fun _ _ h => h.1) fun _ _ _ _ h => h)
      fun _ => by run_grows).weaken (fun _ _ h => ⟨h, trivial⟩) fun _ _ _ _ h => h
    · refine Gives.bind (gives_zero honest) (fun byte proof' h => ?_) fun _ =>
        .bind .require fun _ => .preimage
      refine Gives.ask (fun mine => (h mine).1) fun _ => ?_
      exact gives_preimage (Bool.eq_true_of_not_eq_false admitted) known (sha256 _ rfl) points
        aligned (fun mine => provable mine _ rfl aligned _ word) fun mine => (h mine).2
    · rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
      exact List.length_take_le _ _
  | _ => exact .invalid

end Blanc.Nitro.Check

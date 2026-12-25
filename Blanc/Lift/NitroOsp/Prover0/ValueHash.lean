import Blanc.Lift.EvalTold
import Blanc.Lift.NitroOsp.Prover0.Cert
import Blanc.Lift.Quiet
import Blanc.Lift.ReturnDataWord
import Blanc.Lift.SiteIn
import Jaune.WordFacts

/-!
# Deployed `OneStepProver0`: the hash of a value

The routine at `0x2700` hashes a WASM value given by its memory address: the 39 bytes of `"Value:"`,
the type as one byte, and the contents. It calls the packing routine at `0x33c0`, which branches on
the type (seven types exist), and then the hashing routine at `0x2573`.

This is a small use of the gas-blind evaluation. `valueHash_all` says what the routine does, once,
without gas, and leaves nothing out (`valueHash_eval` is the same as an `SFunc.Eval`). `valueHash_run` reads it back from any run of the routine inside a run `T`: the word it
returned is that hash, and `T` hashed those 39 bytes.
-/

namespace Blanc.Lift.NitroOsp.Prover0

open Jaune Blanc.Chain Blanc.Lift

/-! ## Instructions on addresses

Addresses are written `n.toU256` with `n` a natural number. -/

section Steps

variable {W : World} {ctx : CallContext} {S : List U256} {m : Memory} {d : Bytes}

private theorem s_push {bs : Bytes} {le : bs.length ≤ 32} (v : U256) (is : bs.toU256 = v)
    (nonempty : bs ≠ []) (room : S.length < 1024) :
    Quiet W ctx ⟨S, m, d⟩ (.push bs le) 3 ⟨v :: S, m, d⟩ :=
  is ▸ Quiet.push nonempty room

private theorem s_dup {i : Fin 16} {x : U256} (at_ : S[i.val]? = some x) (room : S.length < 1024) :
    Quiet W ctx ⟨S, m, d⟩ (.plain (.dup i)) 3 ⟨x :: S, m, d⟩ := Quiet.dup at_ room

private theorem s_lt {x y : U256} (room : S.length < 1024) :
    Quiet W ctx ⟨x :: y :: S, m, d⟩ (.plain .lt) 3 ⟨x.ltCheck y :: S, m, d⟩ :=
  Quiet.binary (f := U256.ltCheck) (av := fun _ => true) rfl rfl rfl room

private theorem s_shl {x y : U256} (on : ctx.block.rules.opcodes.shifts = true)
    (room : S.length < 1024) :
    Quiet W ctx ⟨x :: y :: S, m, d⟩ (.plain .shl) 3 ⟨y <<< x.toNat :: S, m, d⟩ :=
  Quiet.binary (f := fun x y => y <<< x.toNat) (av := OpcodeRules.shifts) rfl on rfl room

private theorem s_swap1 {x y : U256} :
    Quiet W ctx ⟨x :: y :: S, m, d⟩ (.plain (.swap 0)) 3 ⟨y :: x :: S, m, d⟩ := Quiet.swap rfl

private theorem s_swap2 {x y z : U256} :
    Quiet W ctx ⟨x :: y :: z :: S, m, d⟩ (.plain (.swap 1)) 3 ⟨z :: y :: x :: S, m, d⟩ :=
  Quiet.swap rfl

private theorem s_swap3 {x y z w : U256} :
    Quiet W ctx ⟨x :: y :: z :: w :: S, m, d⟩ (.plain (.swap 2)) 3 ⟨w :: y :: z :: x :: S, m, d⟩ :=
  Quiet.swap rfl

private theorem s_pop {x : U256} (room : S.length < 1024) :
    Quiet W ctx ⟨x :: S, m, d⟩ (.plain .pop) 2 ⟨S, m, d⟩ := Quiet.pop rfl room

private theorem s_add {x y z : Nat} (is : x + y = z) (room : S.length < 1024) :
    Quiet W ctx ⟨x.toU256 :: y.toU256 :: S, m, d⟩ (.plain .add) 3 ⟨z.toU256 :: S, m, d⟩ := by
  have h := Quiet.binary (W := W) (ctx := ctx) (a := ⟨x.toU256 :: y.toU256 :: S, m, d⟩)
    (op := .add) (f := (· + ·)) (av := fun _ => true) rfl rfl rfl room
  rwa [Nat.toU256_add_toU256, is] at h

private theorem s_sub {x y z : Nat} (is : x = y + z) (small : x < 2 ^ 256) (room : S.length < 1024) :
    Quiet W ctx ⟨x.toU256 :: y.toU256 :: S, m, d⟩ (.plain .sub) 3 ⟨z.toU256 :: S, m, d⟩ := by
  have h := Quiet.binary (W := W) (ctx := ctx) (a := ⟨x.toU256 :: y.toU256 :: S, m, d⟩)
    (op := .sub) (f := (· - ·)) (av := fun _ => true) rfl rfl rfl room
  rwa [Nat.toU256_sub_toU256 (by omega) small, show x - y = z by omega] at h

private theorem s_mload {i : Nat} (w : U256) (is : m.wordAt i = w) (small : i < 2 ^ 256)
    (room : S.length < 1024) :
    Quiet W ctx ⟨i.toU256 :: S, m, d⟩ (.plain .mload) 3 ⟨w :: S, m.extend i 32, d⟩ := by
  have h := Quiet.mload (W := W) (ctx := ctx) (a := ⟨i.toU256 :: S, m, d⟩) rfl room
  rw [U256.toNat_toU256_of_lt small] at h
  exact is ▸ h

private theorem s_mstore {i : Nat} {x : U256} (small : i < 2 ^ 256) :
    Quiet W ctx ⟨i.toU256 :: x :: S, m, d⟩ (.plain .mstore) 3 ⟨S, m.write i x.toBytes, d⟩ := by
  have h := Quiet.mstore (W := W) (ctx := ctx) (a := ⟨i.toU256 :: x :: S, m, d⟩) rfl
  rwa [U256.toNat_toU256_of_lt small] at h

/-! What is left of the gas bound is written as a difference, so that no bound has to be guessed. -/

variable {R : CallRule} {fs : List SFunc} {a b : Core} {e : End} {g : Nat} {H : List Act}

private theorem pay_next {n : NextOp} {f : SFunc} {c : Nat} (silent : NextOp.silent n = true)
    (quiet : Quiet W ctx a n c b) (pay : c ≤ g) (rest : SFunc.EvalAll R fs W ctx b f e (g - c) H) :
    SFunc.EvalAll R fs W ctx a (.next n f) e g H :=
  Nat.add_sub_of_le pay ▸ .next silent quiet rest

private theorem pay_dest {f : SFunc} (pay : 1 ≤ g) (rest : SFunc.EvalAll R fs W ctx a f e (g - 1) H) :
    SFunc.EvalAll R fs W ctx a (.dest f) e g H :=
  Nat.add_sub_of_le pay ▸ .dest rest

private theorem s_keccak {i n : Nat} {x : Bytes} {f : SFunc} {k : Nat} (is : (m.read i n).1 = x) (low : i < 2 ^ 256)
    (small : n < 2 ^ 256) (room : S.length < 1024)
    (rest : SFunc.EvalAll R fs W ctx ⟨x.keccak :: S, m.extend i n, d⟩ f e k H) :
    SFunc.EvalAll R fs W ctx ⟨i.toU256 :: n.toU256 :: S, m, d⟩ (.next (.plain .keccak256) f) e
      (30 + 6 * ceilDiv n 32 + k) (.hash x :: H) := by
  subst is
  have h := Quiet.keccak256 (W := W) (ctx := ctx) (a := ⟨i.toU256 :: n.toU256 :: S, m, d⟩) rfl room
  have g := SFunc.EvalAll.keccak (R := R) (fs := fs) (f := f) (e := e) (k := k) (H := H) rfl h
  rw [U256.toNat_toU256_of_lt low, U256.toNat_toU256_of_lt small] at g
  exact g rest

end Steps

/-- The stack has room. -/
local macro "room" : tactic => `(tactic| first | omega | (simp only [List.length_cons]; omega))

/-- One instruction. -/
local macro "op " q:term : tactic => `(tactic| refine pay_next rfl $q (by decide) ?_)

/-- `PUSH` of that number. -/
local macro "psh " n:term : tactic =>
  `(tactic| op (s_push (Nat.toU256 $n) (by decide +kernel) (by decide) (by room)))

/-- The instructions that only move words. -/
local macro "moves" : tactic => `(tactic| repeat first
  | with_reducible refine pay_dest (by decide) ?_
  | op (s_dup rfl (by room))
  | op s_swap1
  | op s_swap2
  | op s_swap3
  | op (s_pop (by room)))

/-- `"Value:"`, left-aligned in a word. -/
def valueTag : U256 := Bytes.toU256 [0x56, 0x61, 0x6c, 0x75, 0x65, 0x3a, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- What is hashed for a value of type `ty`: `"Value:"`, the type's byte, the contents. -/
def valueBytes (ty : Nat) (contents : U256) : Bytes :=
  [0x56, 0x61, 0x6c, 0x75, 0x65, 0x3a, ty.toUInt8] ++ contents.toBytes

/-- Memory after the packing routine wrote at `e`. -/
def packed (m : Memory) (e ty : Nat) (contents : U256) : Memory :=
  ((m.write e valueTag.toBytes).write (e + 6) (ty.toU256 <<< (248 : U256).toNat).toBytes).write
    (e + 7) contents.toBytes

/-- The packed bytes. -/
theorem packed_read (m : Memory) (e : Nat) {ty : Nat} (seven : ty < 7) (contents : U256) :
    ((packed m e ty contents).read e 39).1 = valueBytes ty contents := by
  have tag : ((packed m e ty contents).read e 6).1 = valueTag.toBytes.take 6 := by
    unfold packed
    rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))),
      Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega)))]
    exact Memory.read_write_take _ _ _ _ (by decide)
  have kind : ((packed m e ty contents).read (e + 6) 1).1 =
      (ty.toU256 <<< (248 : U256).toNat).toBytes.take 1 := by
    unfold packed
    rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega)))]
    exact Memory.read_write_take _ _ _ _ (by rw [U256.length_toBytes]; decide)
  have body : ((packed m e ty contents).read (e + 7) 32).1 = contents.toBytes :=
    Memory.read_write_exact _ _ contents.toBytes
  have byte : (ty.toU256 <<< (248 : U256).toNat).toBytes.take 1 = [ty.toUInt8] := by
    have all : ∀ n : Fin 7, (n.val.toU256 <<< (248 : U256).toNat).toBytes.take 1 = [n.val.toUInt8] := by
      decide +kernel
    exact all ⟨ty, seven⟩
  rw [show 39 = 6 + (1 + 32) from rfl, Memory.read_append, Memory.read_append, tag, kind, byte,
    show e + 6 + 1 = e + 7 from rfl, body]
  rfl

section Routine

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {m : Memory} {d : Bytes}
  {contents : U256}

/-- **The packing routine at `0x33c0`.** From the buffer `e`, the contents and the type it writes the
39 bytes and returns the address behind them. -/
theorem pack_all (shifts : ctx.block.rules.opcodes.shifts = true) {e ty : Nat} {contents ret : U256}
    (seven : ty < 7) (high : e + 39 < 2 ^ 256) (room : S.length < 1000) :
    SFunc.EvalAll R cert.prog W ctx ⟨e.toU256 :: contents :: ty.toU256 :: ret :: S, m, d⟩ t_33c0_c225
      (.returned ⟨(39 + e).toU256 :: S, packed m e ty contents, d⟩) 150 [] := by
  unfold t_33c0_c225
  moves
  op (s_push valueTag rfl (by decide) (by room))
  moves
  op (s_mstore (by omega))
  psh 0
  psh 7
  moves
  have less : U256.ltCheck ty.toU256 (Nat.toU256 7) ≠ 0 := by
    have all : ∀ n : Fin 7, U256.ltCheck n.val.toU256 (Nat.toU256 7) ≠ 0 := by decide +kernel
    exact all ⟨ty, seven⟩
  op (s_lt (by room))
  psh 0x33f5
  refine .raise (.succ (k := 70) less rfl ?_) (by decide)
  unfold t_33f5_c225
  moves
  psh 248
  moves
  op (s_shl shifts (by room))
  psh 6
  moves
  op (s_add rfl (by room))
  op (s_mstore (by omega))
  psh 7
  moves
  op (s_add rfl (by room))
  op (s_mstore (by omega))
  psh 39
  op (s_add rfl (by room))
  moves
  exact .raise (.ret rfl) (by decide)

/-- The packing routine writes past `free`, so the free pointer stays. -/
private theorem pointer_kept {free ty : Nat} (low : 96 ≤ free) :
    (packed m (32 + free) ty contents).wordAt 64 = m.wordAt 64 := by
  unfold packed
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]

private theorem length_kept {free : Nat} {x y : U256} (low : 96 ≤ free) :
    ((m.write free x.toBytes).write 64 y.toBytes).wordAt free = x := by
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl low)]
  exact Memory.wordAt_write_self _ _ _

private theorem bytes_kept {free : Nat} {x y : U256} (low : 96 ≤ free) :
    ((((m.extend 64 32).write free x.toBytes).write 64 y.toBytes).extend free 32 |>.read
      (32 + free) 39).1 = (m.read (32 + free) 39).1 := by
  have outer : ∀ m' : Memory, (m'.extend free 32).AgreeOn (32 + free) (32 + free + 39) m' :=
    fun _ _ _ _ => Memory.byteAt_extend _ _ _ _
  have second := Memory.agreeOn_write_of_disjoint ((m.extend 64 32).write free x.toBytes) 64
    (32 + free) (32 + free + 39) y.toBytes (.inl (by rw [U256.length_toBytes]; omega))
  have first := Memory.agreeOn_write_of_disjoint (m.extend 64 32) free (32 + free) (32 + free + 39)
    x.toBytes (.inl (by rw [U256.length_toBytes]; omega))
  have inner : (m.extend 64 32).AgreeOn (32 + free) (32 + free + 39) m :=
    fun _ _ _ => Memory.byteAt_extend _ _ _ _
  exact Memory.read_eq_of_agreeOn ((outer _).trans (second.trans (first.trans inner)))

/-- Memory after the whole routine, from a free pointer `free`. -/
def hashed (m : Memory) (value free ty : Nat) (contents : U256) : Memory :=
  let m := (((m.extend value 32).extend (32 + value) 32).extend 64 32)
  ((((((packed m (32 + free) ty contents).extend 64 32).write free (39 : Nat).toU256.toBytes).write
    64 (39 + (32 + free)).toU256.toBytes).extend free 32).extend (32 + free) 39)

/-- **The routine at `0x2700`.** For the value at address `value`, of type `ty`, it returns the hash
of `valueBytes ty contents`. `free` is Solidity's free memory pointer. -/
theorem valueHash_all (shifts : ctx.block.rules.opcodes.shifts = true) {value free ty : Nat} {contents ret : U256}
    (type : m.wordAt value = ty.toU256) (seven : ty < 7) (body : m.wordAt (32 + value) = contents)
    (pointer : m.wordAt 64 = free.toU256) (inside : 32 + value < 2 ^ 256) (low : 96 ≤ free)
    (high : free + 71 < 2 ^ 256) (room : S.length < 990) :
    SFunc.EvalAll R cert.prog W ctx ⟨value.toU256 :: ret :: S, m, d⟩ t_2700_c218
      (.returned ⟨(valueBytes ty contents).keccak :: S, hashed m value free ty contents, d⟩) 400
      [.hash (valueBytes ty contents)] := by
  unfold t_2700_c218
  moves
  psh 0
  moves
  psh 0
  op (s_add (Nat.zero_add _) (by room))
  op (s_mload _ type (by omega) (by room))
  moves
  psh 32
  op (s_add rfl (by room))
  op (s_mload _ body (by omega) (by room))
  psh 64
  op (s_mload _ pointer (by omega) (by room))
  psh 32
  op (s_add rfl (by room))
  psh 0x2573
  moves
  psh 0x33c0
  refine .raise (.callRet (k := 160) rfl rfl
    (pack_all shifts seven (by omega) (by room)) ?_) (by decide)
  unfold t_2573_c18
  moves
  psh 64
  op (s_mload free.toU256 ((pointer_kept low).trans pointer) (by omega) (by room))
  psh 32
  moves
  op (s_sub (z := 71) (by omega) (by omega) (by room))
  op (s_sub (z := 39) (by omega) (by omega) (by room))
  moves
  op (s_mstore (by omega))
  moves
  psh 64
  op (s_mstore (by omega))
  moves
  op (s_mload (39 : Nat).toU256 (length_kept low) (by omega) (by room))
  moves
  psh 32
  op (s_add rfl (by room))
  refine .raise (s_keccak (k := 40) ((bytes_kept low).trans (packed_read _ _ seven contents))
    (by omega) (by decide) (by room) ?_) (by decide)
  moves
  exact .raise (.ret rfl) (by decide)

theorem valueHash_eval (shifts : ctx.block.rules.opcodes.shifts = true) {value free ty : Nat}
    {contents ret : U256} (type : m.wordAt value = ty.toU256) (seven : ty < 7)
    (body : m.wordAt (32 + value) = contents) (pointer : m.wordAt 64 = free.toU256)
    (inside : 32 + value < 2 ^ 256) (low : 96 ≤ free) (high : free + 71 < 2 ^ 256)
    (room : S.length < 990) :
    SFunc.Eval R cert.prog W ctx ⟨value.toU256 :: ret :: S, m, d⟩ t_2700_c218
      (.returned ⟨(valueBytes ty contents).keccak :: S, hashed m value free ty contents, d⟩) 400
      [.hash (valueBytes ty contents)] :=
  (valueHash_all shifts type seven body pointer inside low high room).toEval

/-- **The routine, read back from a run.** Inside a run `T`, whatever its gas and whatever the rest
of the frame did before, the routine leaves the hash on the stack, and `T` hashed those 39 bytes. -/
theorem valueHash_run {T : Frame.Run.Node} {s t : Frame.State}
    (shifts : ctx.block.rules.opcodes.shifts = true) {value free ty : Nat} {contents ret : U256}
    (stack : s.machine.stack = value.toU256 :: ret :: S)
    (type : s.machine.memory.wordAt value = ty.toU256) (seven : ty < 7)
    (body : s.machine.memory.wordAt (32 + value) = contents)
    (pointer : s.machine.memory.wordAt 64 = free.toU256) (inside : 32 + value < 2 ^ 256)
    (low : 96 ≤ free) (high : free + 71 < 2 ^ 256) (room : S.length < 990)
    (run : SFunc.RunP (SiteIn T) cert.prog ctx s t_2700_c218 (.returned t)) :
    t.machine.stack = (valueBytes ty contents).keccak :: S ∧
      t.machine.memory = hashed s.machine.memory value free ty contents ∧
      Act.In T (.hash (valueBytes ty contents)) := by
  have at_ : Core.At s.world ⟨value.toU256 :: ret :: S, s.machine.memory, s.machine.returnData⟩ s :=
    ⟨stack, rfl, rfl, WorldKept.refl _⟩
  obtain ⟨ends, did⟩ := (valueHash_eval (R := .none) (W := s.world) shifts type seven body
    pointer inside low high room).back ⟨fun h => h.elim, fun h => h.elim⟩
      SiteIn.run SiteIn.hashed at_ run trivial
  exact ⟨ends.stack, ends.memory, did _ (List.mem_singleton.mpr rfl)⟩

end Routine

end Blanc.Lift.NitroOsp.Prover0

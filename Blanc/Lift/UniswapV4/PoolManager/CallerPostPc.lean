import Blanc.Lift.UniswapV4.PoolManager.CallerPostAnchor
import Blanc.CodeTrie

/-!
# A node running `t_1857_c22` is at `0x1857`

`SFunc.RunSpine` records each node's operation, not its program counter. `callerPost_pc` recovers
the counter of a node of the manager's code that runs the block `t_1857_c22`: the block opens with
`JUMPDEST POP DUP4 CALLER`, the bytes `5b 50 83 33`, and those four bytes stand together only at
`0x1857` in the deployed code (`callerPost_pattern`, by kernel evaluation over the code's bytes).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Jaune's decoder yields a jump only from a byte that decodes to it. -/
theorem decodeAt_jump {x imm : UInt8} {bs : Bytes} {j : JumpOp} (h : decodeAt x imm bs = some (.jump j)) :
    x.toJumpOp = some j := by
  unfold decodeAt at h
  split at h
  · split at h <;> first | cases h | (revert h; cases x.toPlainOp <;> intro h <;> cases h)
  · revert h; cases x.toMessageOp <;> intro h <;> cases h
  · revert h; cases x.toJumpOp <;> intro h
    · cases h
    · injection h with h; injection h with h; rw [h]
  · revert h; cases x.toHaltOp <;> intro h <;> cases h
  · cases h

/-- Jaune's decoder yields a plain operation only from a byte that decodes to it. -/
theorem decodeAt_plain {x imm : UInt8} {bs : Bytes} {n : PlainOp}
    (h : decodeAt x imm bs = some (.next (.plain n))) : x.toPlainOp = some n := by
  unfold decodeAt at h
  split at h
  · split at h
    · cases h
    · cases h
    · cases h
    · revert h; cases x.toPlainOp <;> intro h
      · cases h
      · injection h with h; injection h with h; injection h with h; rw [h]
  · revert h; cases x.toMessageOp <;> intro h <;> cases h
  · revert h; cases x.toJumpOp <;> intro h <;> cases h
  · revert h; cases x.toHaltOp <;> intro h <;> cases h
  · cases h

/-- Every window of four bytes of `l` from index `i` on that `q` accepts starts at `t`. -/
def scan4 (q : UInt8 → UInt8 → UInt8 → UInt8 → Bool) (t : Nat) : Nat → List UInt8 → Bool
  | i, a :: b :: c :: d :: rest => (!q a b c d || i == t) && scan4 q t (i + 1) (b :: c :: d :: rest)
  | _, _ => true

theorem scan4_spec {q : UInt8 → UInt8 → UInt8 → UInt8 → Bool} {t : Nat} :
    ∀ {i : Nat} {l : List UInt8}, scan4 q t i l = true → ∀ {k : Nat} {a b c d : UInt8},
      l[k]? = some a → l[k + 1]? = some b → l[k + 2]? = some c → l[k + 3]? = some d → q a b c d = true →
      i + k = t
  | i, a :: b :: c :: d :: rest, h, k, a', b', c', d', ha, hb, hc, hd, hq => by
    simp only [scan4, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at ha hb hc hd
      subst ha hb hc hd
      rcases h.1 with h1 | h1
      · rw [h1] at hq; cases hq
      · omega
    | succ k =>
      have := scan4_spec h.2 (k := k) ha hb hc hd hq
      omega
  | i, [], _, k, _, _, _, _, ha, _, _, _, _ => by cases ha
  | i, [_], _, k, _, _, _, _, _, hb, _, _, _ => by cases hb
  | i, [_, _], _, k, _, _, _, _, _, _, hc, _, _ => by cases hc
  | i, [_, _, _], _, k, _, _, _, _, _, _, _, hd, _ => by cases hd

/-- The bytes `JUMPDEST POP DUP4 CALLER`. -/
def postPattern (a b c d : UInt8) : Bool :=
  a.toJumpOp == some .jumpdest && b.toPlainOp == some .pop && c.toPlainOp == some (.dup 3) &&
    d.toPlainOp == some .caller

/-- No position of the code other than `0x1857` holds `JUMPDEST POP DUP4 CALLER`. -/
theorem callerPost_pattern :
    scan4 postPattern 0x1857 0 (codeChunk0 ++ codeChunk1 ++ codeChunk2 ++ codeChunk3 ++ codeChunk4 ++
      codeChunk5) = true := by
  decide +kernel

/-- An operation decoded at `p` comes from the code's byte at `p`. -/
theorem code_byte {p : Nat} {o : Op} (h : code.getOp p = some o) (ho : o ≠ .halt .stop) :
    ∃ x, (codeChunk0 ++ codeChunk1 ++ codeChunk2 ++ codeChunk3 ++ codeChunk4 ++ codeChunk5)[p]? = some x ∧
      ∃ imm bs, decodeAt x imm bs = some o := by
  have lt : p < code.size := by
    by_contra hp
    have e : code.getOp p = some (.halt .stop) := by
      unfold ByteArray.getOp
      exact dite_eq_right_of_eq_false (eq_false hp)
    exact ho (Option.some.inj (e.symm.trans h)).symm
  refine ⟨code[p], ?_, _, _, (getOp_eq_decodeAt lt).symm.trans h⟩
  change code.data.toList[p]? = some code.data[p]
  rw [Array.getElem?_toList]
  exact Array.getElem?_eq_getElem lt

/-- **The counter of the caller's posting block.** A node of the manager's code that runs
`t_1857_c22` is at `0x1857`. -/
theorem callerPost_pc {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (hcode : nd.start.context.code = code) (run : SFunc.RunSpine cert nd t_1857_c22 endN) :
    nd.start.pc = 0x1857 := by
  dsimp only [t_1857_c22] at run
  cases run with
  | dest op0 hn0 _ run =>
    obtain ⟨r', hj, hpc', -⟩ := parentNext_jumpOp op0 hn0
    have pc1 : _ = nd.start.pc + 1 := hpc'.symm.trans (jumpdest_run hj).1
    have cx1 := (parentNext_context hn0).1
    cases run with
    | next op1 _ hn1 _ run =>
      have pc2 := (parentNext_nextOp op1 hn1).2.1
      have cx2 := (parentNext_context hn1).1
      cases run with
      | next op2 _ hn2 _ run =>
        have pc3 := (parentNext_nextOp op2 hn2).2.1
        have cx3 := (parentNext_context hn2).1
        cases run with
        | next op3 _ _ _ _ =>
          rw [cx3, cx2, cx1, hcode, pc3, pc2, pc1] at op3
          rw [cx2, cx1, hcode, pc2, pc1] at op2
          rw [cx1, hcode, pc1] at op1
          rw [hcode] at op0
          change code.getOp (nd.start.pc + 1 + NextOp.size (.plain .pop) + NextOp.size (.plain (.dup 3))) = _
            at op3
          change code.getOp (nd.start.pc + 1 + NextOp.size (.plain .pop)) = _ at op2
          change code.getOp (nd.start.pc + 1) = _ at op1
          rw [show nd.start.pc + 1 + NextOp.size (.plain .pop) + NextOp.size (.plain (.dup 3)) =
            nd.start.pc + 3 from rfl] at op3
          rw [show nd.start.pc + 1 + NextOp.size (.plain .pop) = nd.start.pc + 2 from rfl] at op2
          obtain ⟨a, ha, _, _, da⟩ := code_byte op0 (by intro h; cases h)
          obtain ⟨b, hb, _, _, db⟩ := code_byte op1 (by intro h; cases h)
          obtain ⟨c, hc, _, _, dc⟩ := code_byte op2 (by intro h; cases h)
          obtain ⟨d, hd, _, _, dd⟩ := code_byte op3 (by intro h; cases h)
          have q : postPattern a b c d = true := by
            simp only [postPattern, decodeAt_jump da, decodeAt_plain db, decodeAt_plain dc, decodeAt_plain dd]
            decide
          have := scan4_spec callerPost_pattern ha hb hc hd q
          omega

end Blanc.Lift.UniswapV4.PoolManager

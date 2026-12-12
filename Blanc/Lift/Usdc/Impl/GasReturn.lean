import Blanc.Lift.Usdc.Impl.GasRequest
import Blanc.Lift.MemFacts

/-! # USDC V2.2 transfer return

The transfer body hands control back to its modifier wrapper at `0x30fe`.
That wrapper supplies the success word and the ABI wrapper encodes it at the free
memory pointer, reusing the word already allocated by the transfer's log.
-/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

/-- The stack left when the transfer body jumps back to the modifier wrapper. -/
abbrev returnStack (ctx : CallContext) (y : Address) (x : U256) : List U256 :=
  [y.toU256, ctx.caller.toU256, 0, x, y.toU256, 0x0428, 0xa9059cbb]

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

private theorem jd0428 : jumpdestOk code (0x0428 : U256).toNat = true := by
  decide +kernel

private theorem modifierReturn {s : Frame.State} {G c : Nat} {m : Memory} {y : Address} {x : U256}
    (hc : ctx.code = code) (h : Sh W s (returnStack ctx y x) m G c) (hg : c + 28 ≤ G)
    (k : ∀ t, Sh W t [1, 0xa9059cbb] m G (c + 28) → Reach ⟨0x0428, ctx, t⟩ P) :
    Reach ⟨0x30fe, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x30fe) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h => ?_
  refine h.pop hc (pc := 0x30ff) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 3) rfl fun _ h => ?_
  refine h.push hc [1] (by decide) (pc := 0x3100) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 6 < 1024; decide) 1 (c + 6) (by decide) rfl fun _ h => ?_
  refine h.swap hc 4 rfl (pc := 0x3102) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 9) rfl fun _ h => ?_
  refine h.swap hc 3 rfl (pc := 0x3103) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 12) rfl fun _ h => ?_
  refine h.pop hc (pc := 0x3104) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 14) rfl fun _ h => ?_
  refine h.pop hc (pc := 0x3105) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 16) rfl fun _ h => ?_
  refine h.pop hc (pc := 0x3106) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) rfl fun _ h => ?_
  refine h.pop hc (pc := 0x3107) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 20) rfl fun _ h => ?_
  exact h.jump hc (pc := 0x3108) (jumpAt_trie (by decide +kernel)) jd0428 (by omega)
    0x0428 (c + 28) rfl rfl k

private abbrev encoded (m : Memory) : Memory := m.write 128 (U256.toBytes 1)

private theorem encoded_size {m : Memory} (size : m.size = 160) : (encoded m).size = 160 :=
  (Memory.write_size_of_prepaid _ _ _ (fun _ => by rw [size]; decide)).trans size

private theorem encoded_free {m : Memory} (free : m.wordAt 64 = 128) :
    (encoded m).wordAt 64 = 128 :=
  (Memory.wordAt_write_disjoint m 64 128 _ (Or.inr (by decide))).trans free

private theorem abiReturn {s : Frame.State} {G c : Nat} {m : Memory}
    (hc : ctx.code = code) (h : Sh W s [1, 0xa9059cbb] m G c)
    (size : m.size = 160) (free : m.wordAt 64 = 128) (hg : c + 49 ≤ G)
    (k : ∀ t, Sh W t [128, 32, 0xa9059cbb] (encoded m) G (c + 49) →
      Reach ⟨0x043b, ctx, t⟩ P) :
    Reach ⟨0x0428, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x0428) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h => ?_
  refine h.push hc [64] (by decide) (pc := 0x0429) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by decide) 64 (c + 4) (by decide) rfl fun _ h => ?_
  refine h.dup hc 0 (v := 64) rfl (pc := 0x042b) (nextAt_trie (by decide +kernel)) (by omega)
    (by decide) (c + 7) rfl fun _ h => ?_
  refine h.mload hc (pc := 0x042c) (nextAt_trie (by decide +kernel)) (by rw [size]; decide)
    (by omega) (by decide) 128 free (c + 10) rfl fun _ h => ?_
  refine h.swap hc 1 rfl (pc := 0x042d) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 13) rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 0x042e) (nextAt_trie (by decide +kernel))
    (by omega) (by decide) (c + 16) rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 0x042f) (nextAt_trie (by decide +kernel))
    (by omega) (by decide) (c + 19) rfl fun _ h => ?_
  refine h.dup hc 2 (v := 128) rfl (pc := 0x0430) (nextAt_trie (by decide +kernel)) (by omega)
    (by decide) (c + 22) rfl fun _ h => ?_
  refine h.mstore hc (pc := 0x0431) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [size]; decide) (by omega) (c + 25) rfl fun _ h => ?_
  refine (h.mem_eq (show _ = encoded m from rfl)).mload hc (pc := 0x0432)
    (nextAt_trie (by decide +kernel)) (by rw [encoded_size size]; decide)
    (by omega) (by decide) 128 (encoded_free free) (c + 28) rfl fun _ h => ?_
  refine h.swap hc 0 rfl (pc := 0x0433) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 31) rfl fun _ h => ?_
  refine h.dup hc 1 (v := 128) rfl (pc := 0x0434) (nextAt_trie (by decide +kernel)) (by omega)
    (by decide) (c + 34) rfl fun _ h => ?_
  refine h.swap hc 0 rfl (pc := 0x0435) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 37) rfl fun _ h => ?_
  refine h.bin hc (op := .sub) rfl (pc := 0x0436) (nextAt_trie (by decide +kernel)) (by omega)
    (by decide) 0 (by decide) (c + 40) rfl fun _ h => ?_
  refine h.push hc [32] (by decide) (pc := 0x0437) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by decide) 32 (c + 43) (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .add) rfl (pc := 0x0439) (nextAt_trie (by decide +kernel)) (by omega)
    (by decide) 32 (by decide) (c + 46) rfl fun _ h => ?_
  exact h.swap hc 0 rfl (pc := 0x043a) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 49) rfl k

/-- The two wrappers return the single ABI word `1`, spending exactly 77 gas while keeping
the world posted by the transfer body. -/
theorem returnTransfer {s : Frame.State} {G c : Nat} {m : Memory} {y : Address} {x : U256}
    (hc : ctx.code = code) (h : Sh W s (returnStack ctx y x) m G c)
    (size : m.size = 160) (free : m.wordAt 64 = 128) (hg : c + 77 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0x30fe, ctx, s⟩ (.exit (.ok (.finished (U256.toBytes 1) out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 77) := by
  have walk : Reach ⟨0x30fe, ctx, s⟩ fun r => r.pc = 0x043b ∧ r.context = ctx ∧
      Sh W r.state [128, 32, 0xa9059cbb] (encoded m) G (c + 77) := by
    refine modifierReturn hc h (by omega) fun _ h => ?_
    refine abiReturn hc h size free (by omega) fun _ h => ?_
    exact Reach.here ⟨rfl, rfl, (by rwa [show c + 77 = c + 28 + 49 by omega])⟩
  obtain ⟨⟨pc, actual, t⟩, ⟨path⟩, atReturn, sameContext, ht⟩ := walk
  change pc = 0x043b at atReturn
  change actual = ctx at sameContext
  subst pc actual
  have decoded : HaltOp.At ctx.code 0x043b .return_ := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  obtain ⟨out, ⟨tail⟩, world, gas⟩ := ht.returnBytes (output := U256.toBytes 1) decoded
    (by rw [encoded_size size]; decide)
    (by change ((m.write 128 (U256.toBytes 1)).read 128 32).1 = _
        rw [Memory.read_wordAt_bytes, Memory.wordAt_write_self])
  exact ⟨out, ⟨Frame.Run.append path.1 tail⟩, world, gas⟩

end Blanc.Lift.Usdc.Impl.Payment

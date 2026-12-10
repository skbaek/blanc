import Blanc.Lift.CallKeep
import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit
import Blanc.Lift.UniswapV4.PoolManager.AccountDeltaCall
import Blanc.Lift.AbsSound

/-!
# The values `modifyLiquidity` returns

`liquidityReturn_out`: the block `t_1860_c22` that ends `modifyLiquidity` writes the caller's
delta and the fees accrued at the free pointer and returns those 64 bytes.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- **The return of `modifyLiquidity`.** Entered at `t_1860_c22` with the fees accrued, the
caller's delta and the word `0x40` on the stack, and the free pointer `P` at `0x40` with room
for the two words below `2 ^ 256`, a frame that finishes returns exactly the caller's delta
followed by the fees accrued. -/
theorem liquidityReturn_out {nd : Frame.Run.Node} {M : Memory} {fees callerDelta s0 : U256}
    {rest : List U256} {out : Bytes} {sf : Frame.State} {P : Nat}
    (run : SFunc.RunSpine cert nd t_1860_c22 none)
    (hst : nd.start.state.stack = fees :: callerDelta :: Nat.toU256 0x40 :: s0 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (free : M.wordAt 0x40 = Nat.toU256 P) (fits : P + 64 < 2 ^ 256)
    (finished : nd.exit = .ok (.finished out sf)) :
    out = callerDelta.toBytes ++ fees.toBytes := by
  let R : Frame.Run.Node → Option Frame.Run.Node → Prop := fun x _ =>
    x.exit = .ok (.finished out sf) → out = callerDelta.toBytes ++ fees.toBytes
  let : SpineStep R := ⟨fun _ _ _ next h ex => h ((Blanc.Lift.parentNext_context next).2.trans ex)⟩
  refine (show R nd none from ?_) finished
  have hs := run
  have hc : nd.start.context = nd.start.context := rfl
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_1860_c22] at hs
  step_spine_all
  intro ex
  cases hs with
  | last _ hrun _ hex =>
    have hst' : nx.start.state.stack =
        M.wordAt (Nat.toU256 0x40).toNat :: Nat.toU256 0x40 :: s0 :: rest := by rw [hst]; rfl
    obtain ⟨hout, _⟩ := Abs.halt_return hst' hrun out sf (Except.ok.inj (hex.symm.trans ex))
    rw [hout]
    have p0 : (M.wordAt (Nat.toU256 0x40).toNat).toNat = P := by
      rw [show (Nat.toU256 0x40).toNat = 0x40 by decide, free, U256.toNat_toU256_of_lt (by omega)]
    have p1 : (M.wordAt (Nat.toU256 0x40).toNat + Bytes.toU256 [32]).toNat = P + 32 := by
      rw [U256.toNat_add, p0, show (Bytes.toU256 [32]).toNat = 32 by decide]
      unfold Nat.lowBits
      exact Nat.mod_eq_of_lt (by omega)
    rw [p1, p0] at hm
    rw [p0, show (Nat.toU256 0x40).toNat = 32 + 32 by decide, Memory.read_eq_map]
    rw [List.map_congr_left (fun k _ => hm (P + k)), ← Memory.read_eq_map, Memory.read_append,
      Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ (P + 32) P (P + 32) fees.toBytes
        (Or.inr (Nat.le_refl _)))]
    have l0 : callerDelta.toBytes.length = 32 := rfl
    have l1 : fees.toBytes.length = 32 := rfl
    have e0 := Memory.read_write_exact M P callerDelta.toBytes
    have e1 := Memory.read_write_exact (M.write P callerDelta.toBytes) (P + 32) fees.toBytes
    rw [l0] at e0
    rw [l1] at e1
    rw [e0, e1]

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- ABI encoding for the deployed two-word modification reply. -/
def modifyReturnMemory (m : Memory) (delta fees : U256) : Memory :=
  (m.write 0x300 delta.toBytes).write 0x320 fees.toBytes

private theorem modifyReturn_encode {s : Frame.State} {m : Memory} {G c : Nat}
    {delta fees : U256} (R : Req ctx)
    (h : Sh W s [fees, delta, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896) (free : m.wordAt 0x40 = 0x300) (gas : c + 28 ≤ G)
    (k : ∀ t, Sh W t [0x300, 0x40, 0x5a6bcfda] (modifyReturnMemory m delta fees) G (c + 28) →
      Reach ⟨0x186b, ctx, t⟩ P) :
    Reach ⟨0x1860, ctx, s⟩ P := by
  let m1 := m.write 0x300 delta.toBytes
  have firstPaid : m1.size = 896 := (size_mstore paid (by decide) 0x300 delta).trans (by decide)
  refine h.jumpdest R.code (pc := 0x1860) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup R.code (pc := 0x1861) 2 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 4 < 1024; decide) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.mload R.code (pc := 0x1862) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 4 < 1024; decide) 0x300 (show m.wordAt 0x40 = _ from free)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap R.code (pc := 0x1863) 1 (S' := [delta, fees, 0x300, 0x40, 0x5a6bcfda])
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.dup R.code (pc := 0x1864) 2 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 5 < 1024; decide) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.mstore R.code (pc := 0x1865) (k := 3) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push R.code (pc := 0x1866) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 4 < 1024; decide) 0x20 (c + 19) rfl (by omega) fun _ h19 => ?_
  refine h19.dup R.code (pc := 0x1868) 2 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 5 < 1024; decide) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin R.code (pc := 0x1869) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 4 < 1024; decide) 0x320 rfl (c + 25) (by omega) fun _ h25 => ?_
  change Sh W _ [0x320, fees, 0x300, 0x40, 0x5a6bcfda] m1 G (c + 25) at h25
  exact h25.mstore R.code (pc := 0x186a) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [firstPaid]; decide) (by omega) (c + 28) (by omega) k

/-- Encoding and returning the two modification words makes no calls. -/
theorem modifyReturn_finishKeeps {s : Frame.State} {m : Memory} {G c : Nat}
    {delta fees : U256} (R : Req ctx)
    (h : Sh W s [fees, delta, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896) (free : m.wordAt 0x40 = 0x300) (gas : c + 28 ≤ G) :
    ∃ out, RunKeeps ⟨0x1860, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
      (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 28) := by
  let encoded := modifyReturnMemory m delta fees
  have path : Reach ⟨0x1860, ctx, s⟩ (fun t => t.pc = 0x186b ∧ t.context = ctx ∧
      Sh W t.state [0x300, 0x40, 0x5a6bcfda] encoded G (c + 28)) :=
    modifyReturn_encode R h paid free gas fun _ ready => Reach.here ⟨rfl, rfl, ready⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨run⟩, atReturn, sameContext, ready⟩ := path
  change pc = 0x186b at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  have decoded : HaltOp.At ctx.code 0x186b .return_ := by
    rw [HaltOp.At, R.code, ← getOpT_eq codeTrie]
    rfl
  let m1 := m.write 0x300 delta.toBytes
  have firstPaid : m1.size = 896 := (size_mstore paid (by decide) 0x300 delta).trans (by decide)
  have finalPaid : encoded.size = 896 := (size_mstore firstPaid (by decide) 0x320 fees).trans (by decide)
  have inside : memorySizeAfterAccess encoded.size 0x300 64 = encoded.size := by
    rw [finalPaid]
    decide
  have firstWord : encoded.wordAt 0x300 = delta :=
    (wordAt_mstore_ne m1 0x300 0x320 fees (by decide)).trans (wordAt_mstore m 0x300 delta)
  have secondWord : encoded.wordAt 0x320 = fees := wordAt_mstore m1 0x320 fees
  have bytes : (encoded.read 0x300 64).1 = delta.toBytes ++ fees.toBytes := by
    rw [show (64 : Nat) = 32 + 32 by decide, Memory.read_append,
      Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, firstWord, secondWord]
  obtain ⟨out, tail, world, left⟩ := ready.returnBytes decoded inside bytes
  exact ⟨out, RunKeeps.prefix run (RunKeeps.ofHaltOp decoded tail), world, left⟩

/-- The deployed modification reaches a successful RETURN with the two exact output words
after its caller postings. The return keeps the world supplied at entry. -/
theorem modifyReturn_finish {s : Frame.State} {m : Memory} {G c : Nat}
    {delta fees : U256} (R : Req ctx)
    (h : Sh W s [fees, delta, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896) (free : m.wordAt 0x40 = 0x300) (gas : c + 28 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0x1860, ctx, s⟩ (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 28) := by
  obtain ⟨out, run, world, gasLeft⟩ := modifyReturn_finishKeeps R h paid free gas
  exact ⟨out, run.nonempty, world, gasLeft⟩

end Blanc.Lift.UniswapV4.PoolManager.GasModify

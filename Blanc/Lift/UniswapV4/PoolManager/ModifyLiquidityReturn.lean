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

import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityTail
import Blanc.Uniswap.V4.Proof.PostingChain

/-!
# The postings of a liquidity change's tail, as a chain

`liquidityTail_posted` (in `PM/ModifyLiquidityTail`) states the end of `modifyLiquidity` as four
checked `_accountDelta` steps (`LiquidityPosted`). This module reads them as a chain of postings
(`Postings`, `PostingChain`) over the extended preimage list of any segment through the tail, and
gives the chain's signed sum in each currency.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- **The four postings a liquidity change's tail makes**: the hook's delta and the caller's,
each in the key's two currencies (high half by an arithmetic shift, low half by sign extension). -/
def liquidityPostings (hook caller c0 c1 : Address) (hookDelta callerDelta : U256) : List Posting :=
  [⟨hook, c0, hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat⟩,
    ⟨hook, c1, (Bytes.toU256 [15]).signextend hookDelta⟩,
    ⟨caller, c0, callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat⟩,
    ⟨caller, c1, (Bytes.toU256 [15]).signextend callerDelta⟩]

/-- The delta slot masks its currency word to an address. -/
theorem deltaSlotU256_toAddress (target c : U256) :
    deltaSlotU256 target c = deltaSlotU256 target c.toAddress.toU256 := by
  unfold deltaSlotU256
  rw [mask160_and_toAddress_toU256 c, mask160_and_toAddress_toU256 c.toAddress.toU256, toAddress_toU256]

/-- **The tail's postings as a chain.** For a segment `n … last` through the tail's first node, the
four steps are a chain of postings, each nonzero one listed in the segment's extended list. -/
theorem LiquidityPosted.postings {ctx : CallContext} {first last n : Frame.Run.Node} {W : World}
    {hook : Address} {c0 c1 hookDelta callerDelta fees : U256} {ok : Prop} {T : List Bytes}
    (posted : LiquidityPosted ctx first last W hook c0 c1 hookDelta callerDelta fees ok)
    (recipient : ctx.recipient = manager) (inFrame : first ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode last || IsFinishNode last) = true)
    (apart : PreApart (T ++ segPreN n last ++ constantPres)) :
    Postings W (liquidityPostings hook ctx.caller c0.toAddress c1.toAddress hookDelta callerDelta)
        last.start.state.world ∧
      PostingsListed (T ++ segPreN n last)
        (liquidityPostings hook ctx.caller c0.toAddress c1.toAddress hookDelta callerDelta) := by
  obtain ⟨h0, h1, h2, h3⟩ := posted.hashed n inFrame bound
  have listed : PostingsListed (T ++ segPreN n last)
      (liquidityPostings hook ctx.caller c0.toAddress c1.toAddress hookDelta callerDelta) := by
    intro p mem nz
    simp only [liquidityPostings, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact List.mem_append_right _ (h0 nz)
    · exact List.mem_append_right _ (h1 nz)
    · exact List.mem_append_right _ (h2 nz)
    · exact List.mem_append_right _ (h3 nz)
  have apartT : PreApart ((T ++ segPreN n last) ++ constantPres) := apart
  have count {t : Address} {c : U256} (hashed : deltaPre t c.toAddress ∈ segPreN n last) :
      deltaSlotU256 t.toU256 c ≠ countSlotU256 := by
    apply deltaSlotU256_ne_count apartT
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
    exact List.mem_append_right _ hashed
  obtain ⟨w1, w2, w3, s0, s1, s2, s3⟩ := posted.steps (fun nz => count (h0 nz)) (fun nz => count (h1 nz))
    (fun nz => count (h2 nz)) (fun nz => count (h3 nz))
  rw [recipient] at s0 s1 s2 s3
  rw [deltaSlotU256_toAddress _ c0] at s0 s2
  rw [deltaSlotU256_toAddress _ c1] at s1 s3
  exact ⟨⟨w1, s0, w2, s1, w3, s2, _, s3, rfl⟩, listed⟩

/-- In each currency the tail posts the hook's and the caller's halves of that side. -/
theorem postedSum_liquidityPostings (hook caller c0 c1 : Address) (hookDelta callerDelta : U256) (c : Address) :
    postedSum (liquidityPostings hook caller c0 c1 hookDelta callerDelta) c =
      (if c0 = c then ((hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt : ℚ) +
          ((callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt : ℚ) else 0) +
        (if c1 = c then (((Bytes.toU256 [15]).signextend hookDelta).toInt : ℚ) +
          (((Bytes.toU256 [15]).signextend callerDelta).toInt : ℚ) else 0) := by
  unfold postedSum liquidityPostings
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split <;> split <;> ring

end Blanc.V4.Proof

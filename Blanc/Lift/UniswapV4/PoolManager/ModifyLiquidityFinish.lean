import Blanc.Lift.UniswapV4.PoolManager.GasModifyHead
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityJoin
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityTail

/-!
# The deployed `modifyLiquidity` from the delta join to its return, when no after hook runs

`LiquidityJoinAt.afterSkip_finish` composes the caller delta and event (`liquidity_delta_toAfter`),
the skipped after hook (`liquidity_afterSkip_walk`) and the posting tail
(`liquidityTail_posted`): from the delta join, a frame whose hook is the caller or lacks the after
flag makes no further call, posts the caller's delta (the principal plus the fees, both halves
checked `int128` sums) to the caller, and returns the caller's delta and the fees (`LiquidityPosted.returns`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The high and the low half of the caller's delta at the join: the principal's plus the fees'. -/
abbrev joinDeltaWord (pd fees : U256) : U256 :=
  feesDeltaWord (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
      fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
    ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees)

/-- **From the delta join to the return, with the after hook skipped.** For a call or finish `m`
ahead of the join `nj`, when the hook word the frame holds at `0x120` is the caller or lacks the
after flag for the change at `0x180`, `m` is the frame's `RETURN`, reached with no call from the
join, and the tail posts a zero hook delta and the caller's delta `joinDeltaWord pd fees`, both of
whose halves are checked `int128` sums. The key and hook words are those of the position record's
memory. -/
theorem liquidity_join_afterSkip_finish {F nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {off len c0 c1 x y z pd : U256} {f : Nat}
    (path : QuietPrefix F nj) (run : SFunc.RunSpine cert nj t_179e_c21 none)
    (context : nj.start.context = F.start.context)
    (stack : nj.start.state.stack = x :: y :: z :: pd :: amountsTail (keccakBytes pool.idPre) (feesDeltaWord c0 c1) off len)
    (memory : ∀ hi, nj.start.state.memory.AgreeOn 0x40 hi nf.start.state.memory)
    (freeF : nf.start.state.memory.wordAt 0x40 = Nat.toU256 f) (flo : 0x1e0 ≤ f) (fhi : f < 2 ^ 64)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt := by
  intro Mf fees
  let M := nj.start.state.memory
  have joinMem : M.AgreeOn 0x40 f Mf := memory f
  have free : M.wordAt 0x40 = Nat.toU256 f := by
    rw [Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)]
    exact freeF
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F nj).mpr
    (path.suffix.subset (spine_self_mem nj))
  have finishJ : Frame.rawFinished nj.exit = true := sameExit ▸ finish
  let G := ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt
  have walk : SwapInputWalk nj m G nj none := by
    refine liquidity_delta_toAfterB run context stack (Memory.ByteEq.refl M) rfl free (by omega) fhi ?_
    intro nx N hs hc hst hm agree hw cast0 cast1
    have word (k : Nat) (lo : 0x40 ≤ k) (hi : k + 32 ≤ f) : N.wordAt k = Mf.wordAt k := by
      rw [Memory.wordAt_eq_of_agreeOn_off agree (by omega) hi,
        Memory.wordAt_eq_of_agreeOn_off joinMem lo hi]
    rw [show M.wordAt 0x120 = Mf.wordAt 0x120 from Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)]
      at hst
    refine liquidityAfterSkip_toFinish finishJ hs hc hst hm hw
      (by rw [word 0x180 (by decide) (by omega)]; exact skip) ?_
    intro first q qm ret posted
    replace posted := posted.weaken (ok' := True) fun _ => ⟨f, (word 0x40 (by decide) (by omega)).trans freeF, by omega⟩
    rw [word 0x120 (by decide) (by omega), word 0xa0 (by decide) (by omega),
      word 0xc0 (by decide) (by omega)] at posted
    exact ⟨first, q, qm, ret, posted, cast0, cast1⟩
  exact walk (.refl nj) List.suffix_rfl ahead bound

theorem LiquidityJoinAt.afterSkip_finish {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt :=
  liquidity_join_afterSkip_finish (f := 0x300) J.path J.run J.context J.stack J.memory
    ((Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by decide)).trans J.record.entry.free)
    (by decide) (by decide) finish ahead bound skip

/-- `LiquidityJoinAt.afterSkip_finish` for a join at a record base `r`. -/
theorem LiquidityJoinAtB.afterSkip_finish {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB F ne nf nj pool p r off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    ∃ first, QuietPrefix nj first ∧ QuietPrefix nj m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context first m nj.start.state.world (Mf.wordAt 0x120).toAddress (Mf.wordAt 0xa0)
        (Mf.wordAt 0xc0) 0 (joinDeltaWord pd fees) fees True ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt :=
  liquidity_join_afterSkip_finish J.path J.run J.context J.stack J.memory
    ((Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by have := J.record.entry.fits; omega)).trans
      J.record.entry.free) (by have := J.record.entry.positionMemory.low; omega) J.record.entry.fits finish ahead bound skip

/-! ### Above-range principal after a negative liquidity change -/

open Blanc.Lift.WordBits
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

/-- The above-range caller drops the current price and calls TickMath on the lower endpoint. -/
private theorem principal_above_tick_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {up lo sqrtP d : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (up :: lo :: sqrtP :: d :: S) m G c)
    (gas : c + 38 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (lo :: 0x18dd :: 0x19bf :: d :: up :: 0x18ed :: 0x19c5 :: S)
      m G (c + 38) → Reach ⟨0x4158, ctx, t⟩ P) :
    Reach ⟨0x19a9, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x19a9) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x19aa) 0 (S' := lo :: up :: sqrtP :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x19ab) [0x18, 0xed] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18ed (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x19ae) 2 (S' := sqrtP :: lo :: up :: 0x18ed :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.pop hc (pc := 0x19af) (nextAt_trie (by decide +kernel))
    (by omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.swap hc (pc := 0x19b0) 2 (S' := d :: up :: 0x18ed :: lo :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.push hc (pc := 0x19b1) [0x19, 0xbf] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x19bf (c + 18) rfl (by omega) fun _ h18 => ?_
  refine h18.push hc (pc := 0x19b4) [0x18, 0xdd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18dd (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := 0x19b7) [0x19, 0xc5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x19c5 (c + 24) rfl (by omega) fun _ h24 => ?_
  refine h24.swap hc (pc := 0x19ba) 5 (S' := lo :: 0x18dd :: 0x19bf :: d :: up :: 0x18ed :: 0x19c5 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 27) (by omega) fun _ h27 => ?_
  refine h27.push hc (pc := 0x19bb) [0x41, 0x58] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4158 (c + 30) rfl (by omega) fun _ h30 => ?_
  exact h30.jump hc (pc := 0x19be) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4158 (c + 38) rfl (by omega) k

/-- Set up the second endpoint TickMath call after the first price returns. -/
private theorem principal_second_tick_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {p0 ret d up : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (p0 :: ret :: d :: up :: S) m G c)
    (gas : c + 26 ≤ G) (room : S.length + 6 < 1024)
    (k : ∀ t, Sh W t (up :: ret :: p0 :: U256.signextend 0xf d :: S)
      m G (c + 26) → Reach ⟨0x4158, ctx, t⟩ P) :
    Reach ⟨0x18dd, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x18dd) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x18de) 1 (S' := d :: ret :: p0 :: up :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x18df) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.binLow hc (pc := 0x18e1) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.signextend 0xf d) rfl
    (c + 12) (by omega) fun _ h12 => ?_
  refine h12.swap hc (pc := 0x18e2) 2 (S' := up :: ret :: p0 :: U256.signextend 0xf d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.push hc (pc := 0x18e3) [0x41, 0x58] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4158 (c + 18) rfl (by omega) fun _ h18 => ?_
  exact h18.jump hc (pc := 0x18e6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4158 (c + 26) rfl (by omega) k

/-- The upper endpoint return sets up the signed token-1 helper. -/
private theorem principal_above_amount_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b d ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (b :: a :: d :: ret :: S) m G c)
    (gas : c + 15 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (a :: b :: d :: ret :: S) m G (c + 15) → Reach ⟨0x44ca, ctx, t⟩ P) :
    Reach ⟨0x19bf, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x19bf) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x19c0) 0 (S' := a :: b :: d :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x19c1) [0x44, 0xca] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x44ca (c + 7) rfl (by omega) fun _ h7 => ?_
  exact h7.jump hc (pc := 0x19c4) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x44ca (c + 15) rfl (by omega) k

/-- Deployed dispatch from an amount helper's return address to the signed cast. -/
private theorem principal_amount_cast_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s S m G c)
    (gas : c + 12 ≤ G) (room : S.length < 1024)
    (k : ∀ t, Sh W t S m G (c + 12) → Reach ⟨0x3785, ctx, t⟩ P) :
    Reach ⟨0x18ed, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x18ed) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x18ee) [0x37, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) room 0x3785 (c + 4) rfl (by omega) fun _ h4 => ?_
  exact h4.jump hc (pc := 0x18f1) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3785 (c + 12) rfl (by omega) k

/-- The three principal arms use the same jump back to the fee and principal join. -/
private theorem principal_amount_join
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {principal pid fees off len : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (principal :: amountsTail pid fees off len) m G c)
    (gas : c + 21 ≤ G)
    (k : ∀ t, Sh W t (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
      m G (c + 21) → Reach ⟨0x179e, ctx, t⟩ P) :
    Reach ⟨0x18f6, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x18f6) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x18f7) 11 (v := 0x5a6bcfda) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x18f8) 0 (v := 0x5a6bcfda) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x18f9) 0 (v := 0x5a6bcfda) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x18fa) [0x17, 0x9e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x179e (c + 13) rfl (by omega) fun _ h13 => ?_
  exact h13.jump hc (pc := 0x18fd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x179e (c + 21) rfl (by omega) k

/-- The above-range amount occupies the low lane of the principal word. -/
private theorem principal_above_pack
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a pid fees off len : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (a :: amountsTail pid fees off len) m G c)
    (gas : c + 39 ≤ G)
    (k : ∀ t, Sh W t (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: mask128W.and a :: amountsTail pid fees off len)
      m G (c + 39) → Reach ⟨0x179e, ctx, t⟩ P) :
    Reach ⟨0x19c5, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x19c5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x19c6) (List.replicate 16 255) (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide) mask128W (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.bin hc (pc := 0x19d7) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 11 < 1024; decide) (mask128W.and a) rfl (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x19d8) [0x18, 0xf6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide) 0x18f6 (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.jump hc (pc := 0x19db) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x18f6 (c + 18) rfl (by omega) fun _ h18 => ?_
  refine principal_amount_join hc h18 (by omega) fun t ht => k t ?_
  have charge : c + 18 + 21 = c + 39 := by omega
  exact charge ▸ ht

/-- Execute the above-range negative principal arm up to the fee-and-principal join.
The gas premise admits both TickMath calls at their verified worst case. The
checkpoint records the exact cost of the observed ticks and principal path. -/
theorem principal_above_negative_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {up lo sqrtP d pid fees off len pLo pUp a1 : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (up :: lo :: sqrtP :: d :: amountsTail pid fees off len) m G c)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (amount : Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
      some a1.toInt)
    (cast : Blanc.CL.toInt128 a1.toInt = some a1.toInt)
    (gas : c + 2891 ≤ G)
    (k : ∀ t, Sh W t
      (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: mask128W.and a1 :: amountsTail pid fees off len)
      m G (c + (497 + tickMathGas lo + tickMathGas up)) → Reach ⟨0x179e, ctx, t⟩ P) :
    Reach ⟨0x19a9, ctx, s⟩ P := by
  let dz := U256.signextend 0xf d
  have dSame : dz.toInt.bmod (2 ^ 128) = d.toInt.bmod (2 ^ 128) := by
    change (U256.signextend (Bytes.toU256 [15]) d).toInt.bmod (2 ^ 128) = _
    rw [toInt_sx15, Int.bmod_bmod]
  have loClean := getSqrtPriceAtTick_lt loPrice
  have upClean := getSqrtPriceAtTick_lt upPrice
  have math : Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (dz.toInt.bmod (2 ^ 128)) =
      some a1.toInt := by
    rw [dSame]
    exact amount
  have dzNeg : dz.toInt.bmod (2 ^ 128) < 0 := by rwa [dSame]
  have productFits := amount1_negative_product_fits_of_cast loClean upClean dzNeg math cast
  have a1Fits : U256.signextend 0xf a1 = a1 := by
    apply U256.toInt_inj
    change (U256.signextend (Bytes.toU256 [15]) a1).toInt = a1.toInt
    rw [toInt_sx15]
    have width := (Blanc.CL.toInt128_some cast).2
    exact bmod_eq_self (k := 128) (by decide) width.1 width.2
  have loGas := tickMathGas_le lo
  have upGas := tickMathGas_le up
  refine principal_above_tick_entry hc h (by omega) (by change 19 < 1024; decide) fun _ h38 => ?_
  refine tickMath_forward hc fork h38 loValid (by decide +kernel) (by omega)
    (by change 24 < 1024; decide) fun _ p0 p0Price hLo => ?_
  have loEq : p0 = pLo := U256.toNat_inj _ _ (Option.some.inj (p0Price.symm.trans loPrice))
  subst p0
  refine principal_second_tick_entry hc hLo (by omega) (by change 19 < 1024; decide) fun _ h26 => ?_
  refine tickMath_forward hc fork h26 upValid (by decide +kernel) (by omega)
    (by change 23 < 1024; decide) fun _ p1 p1Price hUp => ?_
  have upEq : p1 = pUp := U256.toNat_inj _ _ (Option.some.inj (p1Price.symm.trans upPrice))
  subst p1
  refine principal_above_amount_entry hc hUp (by omega) (by change 17 < 1024; decide) fun _ h15 => ?_
  refine amount1_negative_forward (z := dz) hc fork h15 loClean upClean dzNeg productFits
    (by decide +kernel) (by omega) (by change 22 < 1024; decide) fun _ r rMath h322 => ?_
  have amountEq : r = a1 := U256.toInt_inj (Option.some.inj (rMath.symm.trans math))
  subst r
  refine principal_amount_cast_entry hc h322 (by omega) (by change 13 < 1024; decide) fun _ h12 => ?_
  refine GasModify.signed_cast128_forward hc h12 a1Fits (by decide +kernel) (by omega)
    (by change 15 < 1024; decide) fun _ h45 => ?_
  refine principal_above_pack hc h45 (by omega) fun t h39 => k t ?_
  have exactGas : c + 38 + tickMathGas lo + 26 + tickMathGas up + 15 + 322 + 12 + 45 + 39 =
      c + (497 + tickMathGas lo + tickMathGas up) := by omega
  exact exactGas ▸ h39

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World}

private theorem accountDeltaGas_le (old signed : U256) : accountDeltaGas old signed ≤ 696 := by
  unfold accountDeltaGas accountDeltaCountGas
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- The zero-delta path from the position fee calculation through the event, hook bypass,
the two caller postings, and the actual successful 64-byte return. -/
theorem positionZero_finish {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot pid off len up lo tp : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, 0, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : c + 53560 ≤ G) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let delta := feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let w1 := accountDeltaWorld checkpoints ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget checkpoints ctx key0
    let old1 := tget w1 ctx key1
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Nonempty (Frame.Run ⟨0x173e, ctx, s⟩
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 48200 ∧
      out.machine.gasLeft = G' - (c + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees delta events high low key0 key1 checkpoints w1 w2 old0 old1 guard0 guard1
  let charge := c + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low
  have eventPaid : events.size = 896 := modifyEventMemory_size paid
  have eventFree : events.wordAt 0x40 = 0x300 :=
    (modifyEventMemory_wordAt m 0x40 (by decide)).trans free
  have eventSign : (events.wordAt 0x180).toInt ≤ 0 := by
    change ((modifyEventMemory m).wordAt 0x180).toInt ≤ 0
    rw [modifyEventMemory_wordAt _ _ (by decide)]
    exact nonpositive
  have path : Reach ⟨0x173e, ctx, s⟩ (fun t => t.pc = 0x3652 ∧ t.context = ctx ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 48200 ∧
        Sh checkpoints t.state [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40, 0x5a6bcfda]
          events G' (c + 52036)) := by
    refine positionZeroToEvent R h fits0 fits1 (by omega) fun _ G' f0 f1 lower upper owed joined => ?_
    have canonical := position_checkpoint_fees_owed W ctx slot liq in0 in1 fits0 fits1
    have f0_eq := U256.toNat_inj _ _ (Option.some.inj (owed.1.symm.trans canonical.1))
    have f1_eq := U256.toNat_inj _ _ (Option.some.inj (owed.2.1.symm.trans canonical.2.1))
    subst f0
    subst f1
    refine modifyEvent_walk R joined paid free (by omega) fun _ atHook => ?_
    refine after_removal_skip_to_post R.code R.fork atHook eventPaid other eventSign disabled
      (by omega) fun _ atPosting => ?_
    exact Reach.here ⟨rfl, rfl, G', lower, upper,
      atPosting.regas (G' := G') (c' := c + 52036) (by omega) (by omega)⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨beforePostingRun⟩, atPosting, sameContext, G', lower, upper, ready⟩ := path
  change pc = 0x3652 at atPosting
  change actual = ctx at sameContext
  subst pc
  subst actual
  have upper0 := accountDeltaGas_le old0 high
  have upper1 := accountDeltaGas_le old1 low
  have postGas : c + 52036 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) ≤ G' := by omega
  obtain ⟨out, ⟨tail⟩, world, left⟩ :=
    callerDelta_finish R ready eventPaid eventFree guard0 guard1 postGas
  have spent : c + 52036 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) = charge := by
    dsimp only [charge]
    omega
  exact ⟨out, G', ⟨Frame.Run.append beforePostingRun tail⟩, world, lower, upper, by rw [left, spent]⟩

/-- A fresh zero-delta modification enters the fee-growth body at the deployed fall-through. -/
theorem headZero_walk {s : Frame.State} {G : Nat} {P : Frame.Running → Prop} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0)
    (zero : U256.signextend 0xf (cw ctx 0xe4) = 0) (gas : 4523 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [0, 0x140, poolId ctx, 0x280, 0x164, 0, U256.signextend 2 (cw ctx 0xc4), 0,
        U256.signextend 2 (cw ctx 0xa4), 0xa0, 0x1c0, 0x5a6bcfda] (mm27 ctx) G' 4523 →
      Reach ⟨0x165a, ctx, t⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have sign : U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)) = 0 :=
    (congrArg (U256.signextend 0xf) zero).trans (by decide)
  have stackZero := congrArg (fun d : U256 =>
    [0, 0x140, poolId ctx, 0x280, 0x164, 0, U256.signextend 2 (cw ctx 0xc4), d,
      U256.signextend 2 (cw ctx 0xa4), 0xa0, 0x1c0, 0x5a6bcfda]) zero
  refine head_walk R F initial (by omega) fun _ G' lower upper atTest => ?_
  refine (atTest.snd_eq sign).jumpi_fall R.code (pc := 0x1659)
    (GasUnlock.jumpAt_trie (by decide +kernel)) (by omega) 4523 rfl fun t inside => ?_
  exact k t G' lower upper (inside.stack_eq stackZero)

end Blanc.Lift.UniswapV4.PoolManager.GasModify

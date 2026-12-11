import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicks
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
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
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

/-! ### Below-range principal after a negative liquidity change -/

/-- The below-range caller drops the current tick and price and calls TickMath on `lo`. -/
private theorem principal_below_tick_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {tick sqrtP lo up d : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (tick :: sqrtP :: lo :: up :: d :: S) m G c)
    (gas : c + 36 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (lo :: 0x18dd :: 0x18e7 :: d :: up :: 0x18ed :: 0x18f2 :: S)
      m G (c + 36) → Reach ⟨0x4158, ctx, t⟩ P) :
    Reach ⟨0x18c8, ctx, s⟩ P := by
  refine h.pop hc (pc := 0x18c8) (nextAt_trie (by decide +kernel))
    (by omega) (c + 2) (by omega) fun _ h2 => ?_
  refine h2.pop hc (pc := 0x18c9) (nextAt_trie (by decide +kernel))
    (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x18ca) 0 (S' := up :: lo :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x18cb) [0x18, 0xf2] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18f2 (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x18ce) 2 (S' := d :: up :: lo :: 0x18f2 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push hc (pc := 0x18cf) [0x18, 0xe7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18e7 (c + 16) rfl (by omega) fun _ h16 => ?_
  refine h16.push hc (pc := 0x18d2) [0x18, 0xdd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18dd (c + 19) rfl (by omega) fun _ h19 => ?_
  refine h19.push hc (pc := 0x18d5) [0x18, 0xed] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x18ed (c + 22) rfl (by omega) fun _ h22 => ?_
  refine h22.swap hc (pc := 0x18d8) 4
    (S' := lo :: 0x18dd :: 0x18e7 :: d :: up :: 0x18ed :: 0x18f2 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x18d9) [0x41, 0x58] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4158 (c + 28) rfl (by omega) fun _ h28 => ?_
  exact h28.jump hc (pc := 0x18dc) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4158 (c + 36) rfl (by omega) k

/-- The upper endpoint return at 0x18e7 sets up the signed amount0 helper. -/
private theorem principal_below_amount_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b d ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (b :: a :: d :: ret :: S) m G c)
    (gas : c + 15 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (a :: b :: d :: ret :: S) m G (c + 15) → Reach ⟨0x4527, ctx, t⟩ P) :
    Reach ⟨0x18e7, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x18e7) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x18e8) 0 (S' := a :: b :: d :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x18e9) [0x45, 0x27] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4527 (c + 7) rfl (by omega) fun _ h7 => ?_
  exact h7.jump hc (pc := 0x18ec) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4527 (c + 15) rfl (by omega) k

/-- The below-range amount occupies the high lane of the principal word. -/
private theorem principal_below_pack
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a pid fees off len : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (a :: amountsTail pid fees off len) m G c) (gas : c + 28 ≤ G)
    (k : ∀ t, Sh W t
      (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: (a <<< (Bytes.toU256 [0x80]).toNat) ::
        amountsTail pid fees off len) m G (c + 28) → Reach ⟨0x179e, ctx, t⟩ P) :
    Reach ⟨0x18f2, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x18f2) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x18f3) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide)
    (Bytes.toU256 [0x80]) (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.shl hc (pc := 0x18f5) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by change 11 < 1024; decide) (a <<< (Bytes.toU256 [0x80]).toNat) rfl
    (c + 7) (by omega) fun _ h7 => ?_
  refine principal_amount_join hc h7 (by omega) fun t ht => k t ?_
  have charge : c + 7 + 21 = c + 28 := by omega
  exact charge ▸ ht

/-- Execute the below-range negative principal arm with positive endpoint prices.
The actual delta passed to c165 is the sign extension of the low 128 bits. -/
theorem principal_below_negative_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {tick sqrtP lo up d pid fees off len pLo pUp a0 : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (tick :: sqrtP :: lo :: up :: d :: amountsTail pid fees off len) m G c)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (positive : 0 < min pLo.toNat pUp.toNat)
    (amount : Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
      some a0.toInt)
    (cast : Blanc.CL.toInt128 a0.toInt = some a0.toInt)
    (gas : c + 3240 ≤ G)
    (k : ∀ t, Sh W t
      (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: (a0 <<< (Bytes.toU256 [0x80]).toNat) ::
        amountsTail pid fees off len) m G
      (c + (162 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up)) →
      Reach ⟨0x179e, ctx, t⟩ P) :
    Reach ⟨0x18c8, ctx, s⟩ P := by
  let dz := U256.signextend 0xf d
  have dSame : dz.toInt.bmod (2 ^ 128) = d.toInt.bmod (2 ^ 128) := by
    change (U256.signextend (Bytes.toU256 [15]) d).toInt.bmod (2 ^ 128) = _
    rw [toInt_sx15, Int.bmod_bmod]
  have loClean := getSqrtPriceAtTick_lt loPrice
  have upClean := getSqrtPriceAtTick_lt upPrice
  have math : Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (dz.toInt.bmod (2 ^ 128)) =
      some a0.toInt := by
    rw [dSame]
    exact amount
  have dzNeg : dz.toInt.bmod (2 ^ 128) < 0 := by rwa [dSame]
  have a0Fits : U256.signextend 0xf a0 = a0 := by
    apply U256.toInt_inj
    change (U256.signextend (Bytes.toU256 [15]) a0).toInt = a0.toInt
    rw [toInt_sx15]
    have width := (Blanc.CL.toInt128_some cast).2
    exact bmod_eq_self (k := 128) (by decide) width.1 width.2
  have loGas := tickMathGas_le lo
  have upGas := tickMathGas_le up
  have amountGas := amount0NegativeGas_le pLo pUp dz
  refine principal_below_tick_entry hc h (by omega) (by change 19 < 1024; decide) fun _ h36 => ?_
  refine tickMath_forward hc fork h36 loValid (by decide +kernel) (by omega)
    (by change 24 < 1024; decide) fun _ p0 p0Price hLo => ?_
  have loEq : p0 = pLo := U256.toNat_inj _ _ (Option.some.inj (p0Price.symm.trans loPrice))
  subst p0
  refine principal_second_tick_entry hc hLo (by omega) (by change 19 < 1024; decide) fun _ h26 => ?_
  refine tickMath_forward hc fork h26 upValid (by decide +kernel) (by omega)
    (by change 23 < 1024; decide) fun _ p1 p1Price hUp => ?_
  have upEq : p1 = pUp := U256.toNat_inj _ _ (Option.some.inj (p1Price.symm.trans upPrice))
  subst p1
  refine principal_below_amount_entry hc hUp (by omega) (by change 17 < 1024; decide) fun _ h15 => ?_
  refine amount0_negative_forward (z := dz) hc fork h15 loClean upClean positive dzNeg
    (by decide +kernel) (by omega) (by change 26 < 1024; decide) fun _ r rMath hAmount => ?_
  have amountEq : r = a0 := U256.toInt_inj (Option.some.inj (rMath.symm.trans math))
  subst r
  refine principal_amount_cast_entry hc hAmount (by omega) (by change 13 < 1024; decide) fun _ h12 => ?_
  refine GasModify.signed_cast128_forward hc h12 a0Fits (by decide +kernel) (by omega)
    (by change 15 < 1024; decide) fun _ h45 => ?_
  refine principal_below_pack hc (forks_opcodes _ fork).2 h45 (by omega) fun t h28 => k t ?_
  have exactGas : c + 36 + tickMathGas lo + 26 + tickMathGas up + 15 +
      amount0NegativeGas pLo pUp dz + 12 + 45 + 28 =
      c + (162 + amount0NegativeGas pLo pUp dz + tickMathGas lo + tickMathGas up) := by omega
  exact exactGas ▸ h28

/-! ### In-range principal arithmetic -/

open Blanc.CL.SqrtPriceMath

/-- Arrange the upper endpoint price call inside the range. -/
private theorem principal_inside_upper_tick_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {up lo sqrtP d : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (up :: lo :: sqrtP :: d :: S) m G c)
    (gas : c + 46 ≤ G) (room : S.length + 11 < 1024)
    (k : ∀ t, Sh W t (up :: 0x1924 :: U256.signextend 0xf d :: 0x18ed :: 0x192a :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: S)
      m G (c + 46) → Reach ⟨0x4158, ctx, t⟩ P) :
    Reach ⟨0x190a, ctx, s⟩ P := by
  refine h.push hc (pc := 0x190a) [0x19, 0x3d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 4 < 1024; omega)
    0x193d (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.swap hc (pc := 0x190d) 1 (S' := lo :: up :: 0x193d :: sqrtP :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x190e) [0x19, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 5 < 1024; omega)
    0x192a (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x1911) [0x18, 0xed] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 6 < 1024; omega)
    0x18ed (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.push hc (pc := 0x1914) [0x18, 0xed] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 7 < 1024; omega)
    0x18ed (c + 15) rfl (by omega) fun _ h15 => ?_
  refine h15.swap hc (pc := 0x1917) 3 (S' := up :: 0x18ed :: 0x192a :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.push hc (pc := 0x1918) [0x19, 0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega)
    0x1924 (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.dup hc (pc := 0x191b) 8 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 9 < 1024; omega) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.push hc (pc := 0x191c) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 10 < 1024; omega)
    0xf (c + 27) rfl (by omega) fun _ h27 => ?_
  refine h27.binLow hc (pc := 0x191e) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 9 < 1024; omega)
    (U256.signextend 0xf d) rfl (c + 32) (by omega) fun _ h32 => ?_
  refine h32.swap hc (pc := 0x191f) 1 (S' := up :: 0x1924 :: U256.signextend 0xf d :: 0x18ed :: 0x192a :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 35) (by omega) fun _ h35 => ?_
  refine h35.push hc (pc := 0x1920) [0x41, 0x58] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 10 < 1024; omega)
    0x4158 (c + 38) rfl (by omega) fun _ h38 => ?_
  exact h38.jump hc (pc := 0x1923) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4158 (c + 46) rfl (by omega) k

/-- Use the returned upper price and current price for token 0. -/
private theorem principal_inside_amount0_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {pUp lo sqrtP d : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (pUp :: U256.signextend 0xf d :: 0x18ed :: 0x192a :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: S) m G c)
    (gas : c + 15 ≤ G) (room : S.length + 11 < 1024)
    (k : ∀ t, Sh W t (sqrtP :: pUp :: U256.signextend 0xf d :: 0x18ed :: 0x192a :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: S)
      m G (c + 15) → Reach ⟨0x4527, ctx, t⟩ P) :
    Reach ⟨0x1924, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1924) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x1925) 7 (v := sqrtP) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 9 < 1024; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x1926) [0x45, 0x27] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 10 < 1024; omega)
    0x4527 (c + 7) rfl (by omega) fun _ h7 => ?_
  exact h7.jump hc (pc := 0x1929) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4527 (c + 15) rfl (by omega) k

/-- Keep the checked token-0 word and calculate the lower price. -/
private theorem principal_inside_lower_tick_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 lo sqrtP d : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (a0 :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: S) m G c)
    (gas : c + 32 ≤ G) (room : S.length + 9 < 1024)
    (k : ∀ t, Sh W t (lo :: 0x1938 :: sqrtP :: U256.signextend 0xf d :: 0x18ed :: 0x193d :: a0 :: d :: S)
      m G (c + 32) → Reach ⟨0x4158, ctx, t⟩ P) :
    Reach ⟨0x192a, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x192a) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x192b) 3 (S' := sqrtP :: lo :: 0x18ed :: 0x193d :: a0 :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x192c) [0x19, 0x38] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 6 < 1024; omega)
    0x1938 (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x192f) 6 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x1930) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega)
    0xf (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.binLow hc (pc := 0x1932) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega)
    (U256.signextend 0xf d) rfl (c + 18) (by omega) fun _ h18 => ?_
  refine h18.swap hc (pc := 0x1933) 2 (S' := lo :: 0x1938 :: sqrtP :: U256.signextend 0xf d :: 0x18ed :: 0x193d :: a0 :: d :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := 0x1934) [0x41, 0x58] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega)
    0x4158 (c + 24) rfl (by omega) fun _ h24 => ?_
  exact h24.jump hc (pc := 0x1937) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4158 (c + 32) rfl (by omega) k

/-- Use the returned lower price and current price for token 1. -/
private theorem principal_inside_amount1_entry
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {pLo sqrtP a0 d : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (pLo :: sqrtP :: U256.signextend 0xf d :: 0x18ed :: 0x193d :: a0 :: d :: S) m G c)
    (gas : c + 12 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (pLo :: sqrtP :: U256.signextend 0xf d :: 0x18ed :: 0x193d :: a0 :: d :: S)
      m G (c + 12) → Reach ⟨0x44ca, ctx, t⟩ P) :
    Reach ⟨0x1938, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1938) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x1939) [0x44, 0xca] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 7 < 1024; omega)
    0x44ca (c + 4) rfl (by omega) fun _ h4 => ?_
  exact h4.jump hc (pc := 0x193c) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x44ca (c + 12) rfl (by omega) k

private theorem principal_inside_amount0_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {up lo sqrtP d pid fees off len pUp a0 : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (up :: lo :: sqrtP :: d :: amountsTail pid fees off len) m G c)
    (valid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (price : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (clean : sqrtP.toNat < 2 ^ 160) (positive : 0 < min sqrtP.toNat pUp.toNat)
    (neg : (U256.signextend 0xf d).toInt.bmod (2 ^ 128) < 0)
    (amount : getAmount0DeltaSigned sqrtP.toNat pUp.toNat
      ((U256.signextend 0xf d).toInt.bmod (2 ^ 128)) = some a0.toInt)
    (cast : U256.signextend 0xf a0 = a0)
    (gas : c + 1999 ≤ G)
    (k : ∀ t, Sh W t (a0 :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: amountsTail pid fees off len)
      m G (c + (118 + tickMathGas up + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d))) →
      Reach ⟨0x192a, ctx, t⟩ P) :
    Reach ⟨0x190a, ctx, s⟩ P := by
  let dz := U256.signextend 0xf d
  have priceGas := tickMathGas_le up
  have amountGas := amount0NegativeGas_le sqrtP pUp dz
  refine principal_inside_upper_tick_entry hc h (by omega) (by change 22 < 1024; decide) fun _ h46 => ?_
  refine tickMath_forward hc fork h46 valid (by decide +kernel) (by omega)
    (by change 27 < 1024; decide) fun _ p priceEq atPrice => ?_
  have pEq : p = pUp := U256.toNat_inj _ _ (Option.some.inj (priceEq.symm.trans price))
  subst p
  refine principal_inside_amount0_entry hc atPrice (by omega) (by change 22 < 1024; decide) fun _ h15 => ?_
  refine amount0_negative_forward (z := dz) hc fork h15 clean (getSqrtPriceAtTick_lt price) positive neg
    (by decide +kernel) (by omega) (by change 31 < 1024; decide) fun _ r value atAmount => ?_
  have rEq : r = a0 := U256.toInt_inj (Option.some.inj (value.symm.trans amount))
  subst r
  refine principal_amount_cast_entry hc atAmount (by omega) (by change 18 < 1024; decide) fun _ h12 => ?_
  refine GasModify.signed_cast128_forward hc h12 cast (by decide +kernel) (by omega)
    (by change 20 < 1024; decide) fun t h45 => ?_
  have charge :
      c + 46 + tickMathGas up + 15 + amount0NegativeGas sqrtP pUp dz + 12 + 45 =
      c + (118 + tickMathGas up + amount0NegativeGas sqrtP pUp dz) := by omega
  exact k t (charge ▸ h45)

private theorem principal_inside_amount1_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {lo sqrtP d pid fees off len pLo a0 a1 : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (a0 :: lo :: 0x18ed :: 0x193d :: sqrtP :: d :: amountsTail pid fees off len) m G c)
    (valid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (price : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (clean : sqrtP.toNat < 2 ^ 160)
    (neg : (U256.signextend 0xf d).toInt.bmod (2 ^ 128) < 0)
    (amount : getAmount1DeltaSigned pLo.toNat sqrtP.toNat
      ((U256.signextend 0xf d).toInt.bmod (2 ^ 128)) = some a1.toInt)
    (cast : Blanc.CL.toInt128 a1.toInt = some a1.toInt)
    (gas : c + 1620 ≤ G)
    (k : ∀ t, Sh W t (a1 :: a0 :: d :: amountsTail pid fees off len)
      m G (c + (423 + tickMathGas lo)) → Reach ⟨0x193d, ctx, t⟩ P) :
    Reach ⟨0x192a, ctx, s⟩ P := by
  let dz := U256.signextend 0xf d
  have priceGas := tickMathGas_le lo
  have loClean := getSqrtPriceAtTick_lt price
  have productFits := amount1_negative_product_fits_of_cast loClean clean neg amount cast
  have a1Fits : U256.signextend 0xf a1 = a1 := by
    apply U256.toInt_inj
    change (U256.signextend (Bytes.toU256 [15]) a1).toInt = a1.toInt
    rw [toInt_sx15]
    have width := (Blanc.CL.toInt128_some cast).2
    exact bmod_eq_self (k := 128) (by decide) width.1 width.2
  refine principal_inside_lower_tick_entry hc h (by omega) (by change 20 < 1024; decide) fun _ h32 => ?_
  refine tickMath_forward hc fork h32 valid (by decide +kernel) (by omega)
    (by change 25 < 1024; decide) fun _ p priceEq atPrice => ?_
  have pEq : p = pLo := U256.toNat_inj _ _ (Option.some.inj (priceEq.symm.trans price))
  subst p
  refine principal_inside_amount1_entry hc atPrice (by omega) (by change 19 < 1024; decide) fun _ h12 => ?_
  refine amount1_negative_forward (z := dz) hc fork h12 loClean clean neg productFits
    (by decide +kernel) (by omega) (by change 24 < 1024; decide) fun _ r value atAmount => ?_
  have rEq : r = a1 := U256.toInt_inj (Option.some.inj (value.symm.trans amount))
  subst r
  refine principal_amount_cast_entry hc atAmount (by omega) (by change 15 < 1024; decide) fun _ castEntry => ?_
  refine GasModify.signed_cast128_forward hc castEntry a1Fits (by decide +kernel) (by omega)
    (by change 17 < 1024; decide) fun t h45 => ?_
  have charge : c + 32 + tickMathGas lo + 12 + 322 + 12 + 45 = c + (423 + tickMathGas lo) := by omega
  exact k t (charge ▸ h45)

/-- Carry the actual in-range active-liquidity write through the principal join. -/
private theorem principal_inside_active_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d pid fees off len : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (gas : c + 26482 ≤ G) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := feesDeltaWord a0 a1
    new >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 26100 →
      Sh (sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new))
        t (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + 26482) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key old new principal fits k
  refine GasModify.principal_inside_active_store R h paid sign (by omega)
    (by change 20 < 1024; decide) fits fun t G' lower upper packed => ?_
  have ready : Sh (sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new))
      t (principal :: amountsTail pid fees off len) m G' (c + 26461) := packed
  refine principal_amount_join R.code ready (by omega) fun u joined => ?_
  have charge : c + 26461 + 21 = c + 26482 := by omega
  exact k u G' lower upper (charge ▸ joined)

/-- Execute the deployed in-range negative principal path, including the
checked pool-liquidity update, to the principal and fee join. -/
theorem principal_inside_negative_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {up lo sqrtP d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (up :: lo :: sqrtP :: d :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (clean : sqrtP.toNat < 2 ^ 160)
    (positive : 0 < min sqrtP.toNat pUp.toNat)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (amount0 : getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) = some a0.toInt)
    (amount1 : getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) = some a1.toInt)
    (cast0 : Blanc.CL.toInt128 a0.toInt = some a0.toInt)
    (cast1 : Blanc.CL.toInt128 a1.toInt = some a1.toInt) (gas : c + 30101 ≤ G) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := feesDeltaWord a0 a1
    new >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 26100 →
      Sh (sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new))
        t (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + (27023 + tickMathGas up + tickMathGas lo +
          amount0NegativeGas sqrtP pUp (U256.signextend 0xf d))) →
      Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x190a, ctx, s⟩ P := by
  intro key old new principal fits k
  let dz := U256.signextend 0xf d
  have dzNeg : dz.toInt.bmod (2 ^ 128) < 0 := by change (U256.signextend 0xf d).toInt.bmod (2 ^ 128) < 0; rw [sign]; exact neg
  have amt0 : getAmount0DeltaSigned sqrtP.toNat pUp.toNat (dz.toInt.bmod (2 ^ 128)) = some a0.toInt := by
    change getAmount0DeltaSigned sqrtP.toNat pUp.toNat ((U256.signextend 0xf d).toInt.bmod (2 ^ 128)) = _
    rw [sign]
    exact amount0
  have amt1 : getAmount1DeltaSigned pLo.toNat sqrtP.toNat (dz.toInt.bmod (2 ^ 128)) = some a1.toInt := by
    change getAmount1DeltaSigned pLo.toNat sqrtP.toNat ((U256.signextend 0xf d).toInt.bmod (2 ^ 128)) = _
    rw [sign]
    exact amount1
  have cast0Fits : U256.signextend 0xf a0 = a0 := by
    apply U256.toInt_inj
    change (U256.signextend (Bytes.toU256 [15]) a0).toInt = a0.toInt
    rw [toInt_sx15]
    have width := (Blanc.CL.toInt128_some cast0).2
    exact bmod_eq_self (k := 128) (by decide) width.1 width.2
  have upBound := tickMathGas_le up
  have loBound := tickMathGas_le lo
  have amountBound := amount0NegativeGas_le sqrtP pUp (U256.signextend 0xf d)
  refine principal_inside_amount0_forward R.code R.fork h upValid upPrice clean positive dzNeg amt0
    cast0Fits (by omega) fun _ afterAmount0 => ?_
  refine principal_inside_amount1_forward R.code R.fork afterAmount0 loValid loPrice clean dzNeg amt1
    cast1 (by omega) fun _ afterAmount1 => ?_
  refine principal_inside_active_forward R afterAmount1 paid sign (by omega) fits fun t G' lower upper joined => ?_
  have exactCharge :
      c + (118 + tickMathGas up + amount0NegativeGas sqrtP pUp dz) + (423 + tickMathGas lo) + 26482 =
      c + (27023 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp dz) := by omega
  exact k t G' lower upper (exactCharge ▸ joined)

/-- **The gas the negative principal route needs, by where the price lies**: `5439` below the
range (currency 0 only), `32334` inside it (both currencies and the pool's active liquidity), `5124`
at or above it (currency 1 only); each at least the route's charge (`negativeRouteCharge_le`). The
numerals of the route's reserve sit here only. -/
def negativeRouteReserve (tick lo up : U256) : Nat :=
  if tick.toInt < lo.toInt then 5439 else if tick.toInt < up.toInt then 32334 else 5124

theorem negativeRouteReserve_le (tick lo up : U256) : negativeRouteReserve tick lo up ≤ 32334 := by
  unfold negativeRouteReserve
  split
  · decide
  · split <;> decide

theorem negativeRouteReserve_ge (tick lo up : U256) : 5124 ≤ negativeRouteReserve tick lo up := by
  unfold negativeRouteReserve
  split
  · decide
  · split <;> decide

/-- The negative principal route's charge is at most its branch's reserve. -/
theorem negativeRouteCharge_le (tick lo up pLo pUp sqrtP d : U256) :
    (if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up) ≤ negativeRouteReserve tick lo up := by
  have loMax := tickMathGas_le lo
  have upMax := tickMathGas_le up
  have extMax := amount0NegativeGas_le pLo pUp (U256.signextend 0xf d)
  have intMax := amount0NegativeGas_le sqrtP pUp (U256.signextend 0xf d)
  unfold negativeRouteReserve
  split
  · omega
  · split <;> omega

/-- **The negative principal route, with the gas its branch needs** (`negativeRouteReserve` of the
tick the route reads) rather than the costliest branch's: as `principal_negative_route_forward`. -/
theorem principal_negative_route_forwardAt
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {base head lo up d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (head :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (gas : c + negativeRouteReserve (U256.signextend 2 (GasModify.sget W ctx base >>> (160 : Nat)))
      lo up ≤ G) :
    let slot0 := GasModify.sget W ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W
      else if tick.toInt < up.toInt then
        sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new)
      else W
    let charge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      U256.signextend 0xf d = d ∧ 0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    (∀ t G', G ≤ G' → G' ≤ G + 28100 →
      Sh finalWorld t
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + charge) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x1794, ctx, s⟩ P := by
  intro slot0 tick sqrtP key old new principal finalWorld charge belowMath insideMath aboveMath k
  have nonzero : U256.signextend 0xf d ≠ 0 := by
    intro zero
    have same := congrArg U256.toInt zero
    change (U256.signextend (Bytes.toU256 [15]) d).toInt = (0 : U256).toInt at same
    rw [toInt_sx15, show (0 : U256).toInt = 0 by decide] at same
    omega
  have least := negativeRouteReserve_ge tick lo up
  have gas' : c + negativeRouteReserve tick lo up ≤ G := gas
  refine GasModify.principal_nonzero_route R h nonzero paid baseWord (by omega)
    (by change 23 < 1024; decide) ?_ ?_ ?_
  · dsimp only
    intro t G' lower upper below ready
    change tick.toInt < lo.toInt at below
    obtain ⟨positive, amount, cast⟩ := belowMath below
    have reserve : c + 5439 ≤ G := by
      rw [show (5439 : Nat) = negativeRouteReserve tick lo up from (if_pos below).symm]
      exact gas
    refine principal_below_negative_forward R.code R.fork ready neg loValid upValid loPrice upPrice
      positive amount cast (by omega) fun u joined => ?_
    refine k u G' lower (by omega) ?_
    simp only [principal, finalWorld, charge, ite_eq_left below]
    have exactGas : c + 2199 +
        (162 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up) =
        c + (2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up) :=
      by omega
    exact exactGas ▸ joined
  · dsimp only
    intro t G' lower upper notBelow inside ready
    change ¬ tick.toInt < lo.toInt at notBelow
    change tick.toInt < up.toInt at inside
    obtain ⟨sign, positive, amount0, amount1, cast0, cast1, fits⟩ := insideMath notBelow inside
    have reserve : c + 32334 ≤ G := by
      rw [show (32334 : Nat) = negativeRouteReserve tick lo up from
        ((if_neg notBelow).trans (if_pos inside)).symm]
      exact gas
    have clean : sqrtP.toNat < 2 ^ 160 := by
      change (slot0.and mask160W).toNat < 2 ^ 160
      rw [toNat_and_mask160]
      exact Nat.mod_lt _ (by decide)
    refine principal_inside_negative_forward R ready paid sign neg clean positive loValid upValid
      loPrice upPrice amount0 amount1 cast0 cast1 (by omega) fits ?_
    intro u G'' insideLower insideUpper joined
    refine k u G'' (le_trans lower insideLower) (by omega) ?_
    simp only [principal, finalWorld, charge, ite_eq_right notBelow, ite_eq_left inside]
    have exactGas : c + 2233 +
        (27023 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)) =
        c + (29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)) :=
      by omega
    exact exactGas ▸ joined
  · dsimp only
    intro t G' lower upper notBelow notInside ready
    change ¬ tick.toInt < lo.toInt at notBelow
    change ¬ tick.toInt < up.toInt at notInside
    obtain ⟨amount, cast⟩ := aboveMath notBelow notInside
    have reserve : c + 5124 ≤ G := by
      rw [show (5124 : Nat) = negativeRouteReserve tick lo up from
        ((if_neg notBelow).trans (if_neg notInside)).symm]
      exact gas
    refine principal_above_negative_forward R.code R.fork ready neg loValid upValid loPrice upPrice
      amount cast (by omega) fun u joined => ?_
    refine k u G' lower (by omega) ?_
    simp only [principal, finalWorld, charge, ite_eq_right notBelow, ite_eq_right notInside]
    have exactGas : c + 2233 + (497 + tickMathGas lo + tickMathGas up) =
        c + (2730 + tickMathGas lo + tickMathGas up) := by omega
    exact exactGas ▸ joined

/-- Execute the nonzero negative principal route from the amount branch to the
fee-and-principal join, keeping the exact selected principal word and world. -/
theorem principal_negative_route_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {base head lo up d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (head :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (gas : c + 32334 ≤ G) :
    let slot0 := GasModify.sget W ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W
      else if tick.toInt < up.toInt then
        sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new)
      else W
    let charge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      U256.signextend 0xf d = d ∧ 0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    (∀ t G', G ≤ G' → G' ≤ G + 28100 →
      Sh finalWorld t
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + charge) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x1794, ctx, s⟩ P := by
  exact principal_negative_route_forwardAt R h paid baseWord neg loValid upValid loPrice upPrice
    ((Nat.add_le_add_left (negativeRouteReserve_le _ lo up) c).trans gas)

/-- **The clears and the principal route, with the gas their branch needs**: the clears' charges
and `negativeRouteReserve` of the tick the route reads, rather than the costliest branch's; as
`principal_negative_clear_forward`. -/
theorem principal_negative_clear_forwardAt
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {base lo up d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat) :
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then W else GasModify.clearTickWorld W ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else GasModify.clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (GasModify.positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    c + lowerCost + upperCost + 15 + negativeRouteReserve tick lo up ≤ G →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      U256.signextend 0xf d = d ∧ 0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    (∀ t G', G ≤ G' → G' ≤ G + 160700 →
      Sh finalWorld t
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m2 G' (c + charge) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x19dc, ctx, s⟩ P := by
  intro lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new principal
    finalWorld routeCharge charge budget belowMath insideMath aboveMath k
  let clearSpent := c + lowerCost + upperCost + 15
  have reserve : clearSpent + negativeRouteReserve tick lo up ≤ G := budget
  have clearBudget : clearSpent ≤ G := by omega
  obtain ⟨paid2, keeps⟩ := GasModify.clearTicks_memory_keeps (m := m) base lo up paid
  change m2.size = 864 at paid2
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have baseWord2 : m2.wordAt 0x80 = base :=
    (keeps 0x80 (by decide)).trans baseWord
  refine GasModify.clearTicks_walk (S := amountsTail pid fees off len) R h paid baseWord
    rfl rfl (by change 11 + 16 < 1024; decide) clearBudget ?_
  dsimp only
  intro t G1 lower1 upper1 cleared
  change Sh W2 t (0x5a6bcfda :: lo :: up :: d :: 0 :: amountsTail pid fees off len)
    m2 G1 clearSpent at cleared
  have routeBudget : clearSpent + negativeRouteReserve tick lo up ≤ G1 := reserve.trans lower1
  refine principal_negative_route_forwardAt (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
    R cleared paid2 baseWord2 neg loValid upValid loPrice upPrice routeBudget
    belowMath insideMath aboveMath ?_
  intro u G2 lower2 upper2 joined
  change Sh finalWorld u
    (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
    m2 G2 (clearSpent + routeCharge) at joined
  have exactCharge : clearSpent + routeCharge = c + charge := by
    change c + lowerCost + upperCost + 15 + routeCharge =
      c + (lowerCost + upperCost + 15 + routeCharge)
    omega
  exact k u G2 (lower1.trans lower2) (by omega) (exactCharge ▸ joined)

/-- Walk the negative fee exit through both conditional tick clears and the selected
principal route to the common join. The route reads the world and memory left by the clears. -/
theorem principal_negative_clear_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {base lo up d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (gas : c + 165265 ≤ G) :
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then W else GasModify.clearTickWorld W ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else GasModify.clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (GasModify.positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      U256.signextend 0xf d = d ∧ 0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    (∀ t G', G ≤ G' → G' ≤ G + 160700 →
      Sh finalWorld t
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m2 G' (c + charge) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x19dc, ctx, s⟩ P := by
  intro lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new principal
    finalWorld routeCharge charge
  have lowerMax : lowerCost ≤ 66461 := by
    change (if lower = 0 then 26 else 66461 : Nat) ≤ 66461
    split <;> decide
  have upperMax : upperCost ≤ 66455 := by
    change (if upper = 0 then 20 else 66455 : Nat) ≤ 66455
    split <;> decide
  have routeMax := negativeRouteReserve_le tick lo up
  exact principal_negative_clear_forwardAt R h paid baseWord neg loValid upValid loPrice upPrice
    (show c + lowerCost + upperCost + 15 + negativeRouteReserve tick lo up ≤ G by omega)

/-! ### The principal route and the clears, priced

The negative route and the clears with the stretches priced by what the walk knows: the pool's
first word, read by the head (`head_walk_mark`), is warm where the route reads it
(`principal_nonzero_route_priced`); in range the active liquidity is re-read warm and written warm
and nonzero (`principal_inside_active_store_priced`); a cleared tick's words are written zero
(`clearTicks_walkPriced`). The warmth is carried across the clears with `Sh.warm`. -/

/-- **The gas the priced negative principal route needs, by where the price lies**: `3439` below,
`9134` inside, `3124` at or above; `negativeRouteReserve` less the `2000` of the warm read of the
pool's first word, and in range less `21200` more for the active liquidity's warm re-read and
write. -/
def negativeRouteReservePriced (tick lo up : U256) : Nat :=
  if tick.toInt < lo.toInt then 3439 else if tick.toInt < up.toInt then 9134 else 3124

theorem negativeRouteReservePriced_le (tick lo up : U256) :
    negativeRouteReservePriced tick lo up ≤ negativeRouteReserve tick lo up := by
  unfold negativeRouteReservePriced negativeRouteReserve
  split
  · decide
  · split <;> decide

/-- The priced negative principal route's charge is at most its branch's priced reserve. -/
theorem negativeRouteChargePriced_le (tick lo up pLo pUp sqrtP d : U256) :
    (if tick.toInt < lo.toInt then
        361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + tickMathGas lo + tickMathGas up) ≤ negativeRouteReservePriced tick lo up := by
  have loMax := tickMathGas_le lo
  have upMax := tickMathGas_le up
  have extMax := amount0NegativeGas_le pLo pUp (U256.signextend 0xf d)
  have intMax := amount0NegativeGas_le sqrtP pUp (U256.signextend 0xf d)
  unfold negativeRouteReservePriced
  split
  · omega
  · split <;> omega

/-- `principal_inside_active_forward`, priced: the active liquidity re-read warm and written warm
and nonzero (`principal_inside_active_store_priced`), `5282` in place of `26482`. -/
private theorem principal_inside_active_forward_priced
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d pid fees off len : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (negWord : U256.eqCheck (U256.sltCheck d 0) 0 = 0)
    (gas : c + 5282 ≤ G) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := feesDeltaWord a0 a1
    new >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 4900 →
      Sh (sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new))
        t (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + 5282) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key old new principal fits k
  refine GasModify.principal_inside_active_store_priced R h paid sign negWord (by omega)
    (by change 20 < 1024; decide) fits fun t G' lower upper packed => ?_
  have ready : Sh (sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new))
      t (principal :: amountsTail pid fees off len) m G' (c + 5261) := packed
  refine principal_amount_join R.code ready (by omega) fun u joined => ?_
  have charge : c + 5261 + 21 = c + 5282 := by omega
  exact k u G' lower upper (charge ▸ joined)

/-- `principal_inside_negative_forward`, priced (`principal_inside_active_forward_priced`):
`5823` in place of `27023` besides the two square-root amounts. -/
theorem principal_inside_negative_forward_priced
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {up lo sqrtP d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (up :: lo :: sqrtP :: d :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (clean : sqrtP.toNat < 2 ^ 160)
    (positive : 0 < min sqrtP.toNat pUp.toNat)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (amount0 : getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) = some a0.toInt)
    (amount1 : getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) = some a1.toInt)
    (cast0 : Blanc.CL.toInt128 a0.toInt = some a0.toInt)
    (cast1 : Blanc.CL.toInt128 a1.toInt = some a1.toInt) (gas : c + 8901 ≤ G) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := feesDeltaWord a0 a1
    new >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 4900 →
      Sh (sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new))
        t (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + (5823 + tickMathGas up + tickMathGas lo +
          amount0NegativeGas sqrtP pUp (U256.signextend 0xf d))) →
      Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x190a, ctx, s⟩ P := by
  intro key old new principal fits k
  let dz := U256.signextend 0xf d
  have dzNeg : dz.toInt.bmod (2 ^ 128) < 0 := by change (U256.signextend 0xf d).toInt.bmod (2 ^ 128) < 0; rw [sign]; exact neg
  have amt0 : getAmount0DeltaSigned sqrtP.toNat pUp.toNat (dz.toInt.bmod (2 ^ 128)) = some a0.toInt := by
    change getAmount0DeltaSigned sqrtP.toNat pUp.toNat ((U256.signextend 0xf d).toInt.bmod (2 ^ 128)) = _
    rw [sign]
    exact amount0
  have amt1 : getAmount1DeltaSigned pLo.toNat sqrtP.toNat (dz.toInt.bmod (2 ^ 128)) = some a1.toInt := by
    change getAmount1DeltaSigned pLo.toNat sqrtP.toNat ((U256.signextend 0xf d).toInt.bmod (2 ^ 128)) = _
    rw [sign]
    exact amount1
  have cast0Fits : U256.signextend 0xf a0 = a0 := by
    apply U256.toInt_inj
    change (U256.signextend (Bytes.toU256 [15]) a0).toInt = a0.toInt
    rw [toInt_sx15]
    have width := (Blanc.CL.toInt128_some cast0).2
    exact bmod_eq_self (k := 128) (by decide) width.1 width.2
  have signedInt : d.toInt.bmod (2 ^ 128) = d.toInt :=
    (toInt_sx15 d).symm.trans (congrArg U256.toInt sign)
  have dNeg : d.toInt < (0 : U256).toInt := by
    rw [show (0 : U256).toInt = 0 by decide, ← signedInt]
    exact neg
  have negWord : U256.eqCheck (U256.sltCheck d 0) 0 = 0 :=
    U256.eqCheck_eq_zero_iff.mpr (U256.sltCheck_ne_zero_iff.mpr dNeg)
  have upBound := tickMathGas_le up
  have loBound := tickMathGas_le lo
  have amountBound := amount0NegativeGas_le sqrtP pUp (U256.signextend 0xf d)
  refine principal_inside_amount0_forward R.code R.fork h upValid upPrice clean positive dzNeg amt0
    cast0Fits (by omega) fun _ afterAmount0 => ?_
  refine principal_inside_amount1_forward R.code R.fork afterAmount0 loValid loPrice clean dzNeg amt1
    cast1 (by omega) fun _ afterAmount1 => ?_
  refine principal_inside_active_forward_priced R afterAmount1 paid sign negWord (by omega) fits
    fun t G' lower upper joined => ?_
  have exactCharge :
      c + (118 + tickMathGas up + amount0NegativeGas sqrtP pUp dz) + (423 + tickMathGas lo) + 5282 =
      c + (5823 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp dz) := by omega
  exact k t G' lower upper (exactCharge ▸ joined)

/-- **The negative principal route, priced** (`principal_nonzero_route_priced`): as
`principal_negative_route_forwardAt`, with the pool's first word warm in the frame, so the
branch needs `negativeRouteReservePriced` of the tick the route reads. -/
theorem principal_negative_route_forwardAtPriced
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {base head lo up d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (head :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ s.accessedStorageKeys)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (gas : c + negativeRouteReservePriced
      (U256.signextend 2 (GasModify.sget W ctx base >>> (160 : Nat))) lo up ≤ G) :
    let slot0 := GasModify.sget W ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W
      else if tick.toInt < up.toInt then
        sstoreWorld W ctx.recipient key (GasModify.positionLiquidityStoreWord old new)
      else W
    let charge := if tick.toInt < lo.toInt then
        361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + tickMathGas lo + tickMathGas up
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      U256.signextend 0xf d = d ∧ 0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    (∀ t G', G ≤ G' → G' ≤ G + 4900 →
      Sh finalWorld t
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m G' (c + charge) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x1794, ctx, s⟩ P := by
  intro slot0 tick sqrtP key old new principal finalWorld charge belowMath insideMath aboveMath k
  have nonzero : U256.signextend 0xf d ≠ 0 := by
    intro zero
    have same := congrArg U256.toInt zero
    change (U256.signextend (Bytes.toU256 [15]) d).toInt = (0 : U256).toInt at same
    rw [toInt_sx15, show (0 : U256).toInt = 0 by decide] at same
    omega
  have least : 3124 ≤ negativeRouteReservePriced tick lo up := by
    unfold negativeRouteReservePriced
    split
    · decide
    · split <;> decide
  have gas' : c + negativeRouteReservePriced tick lo up ≤ G := gas
  refine GasModify.principal_nonzero_route_priced R h nonzero paid baseWord hot (by omega)
    (by change 23 < 1024; decide) ?_ ?_ ?_
  · dsimp only
    intro t G' lower upper below ready
    change tick.toInt < lo.toInt at below
    obtain ⟨positive, amount, cast⟩ := belowMath below
    have reserve : c + 3439 ≤ G := by
      rw [show (3439 : Nat) = negativeRouteReservePriced tick lo up from (if_pos below).symm]
      exact gas
    refine principal_below_negative_forward R.code R.fork ready neg loValid upValid loPrice upPrice
      positive amount cast (by omega) fun u joined => ?_
    refine k u G' lower (by omega) ?_
    simp only [principal, finalWorld, charge, ite_eq_left below]
    have exactGas : c + 199 +
        (162 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up) =
        c + (361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up) :=
      by omega
    exact exactGas ▸ joined
  · dsimp only
    intro t G' lower upper notBelow inside ready
    change ¬ tick.toInt < lo.toInt at notBelow
    change tick.toInt < up.toInt at inside
    obtain ⟨sign, positive, amount0, amount1, cast0, cast1, fits⟩ := insideMath notBelow inside
    have reserve : c + 9134 ≤ G := by
      rw [show (9134 : Nat) = negativeRouteReservePriced tick lo up from
        ((if_neg notBelow).trans (if_pos inside)).symm]
      exact gas
    have clean : sqrtP.toNat < 2 ^ 160 := by
      change (slot0.and mask160W).toNat < 2 ^ 160
      rw [toNat_and_mask160]
      exact Nat.mod_lt _ (by decide)
    refine principal_inside_negative_forward_priced R ready paid sign neg clean positive loValid
      upValid loPrice upPrice amount0 amount1 cast0 cast1 (by omega) fits ?_
    intro u G'' insideLower insideUpper joined
    refine k u G'' (le_trans lower insideLower) (by omega) ?_
    simp only [principal, finalWorld, charge, ite_eq_right notBelow, ite_eq_left inside]
    have exactGas : c + 233 +
        (5823 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)) =
        c + (6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)) :=
      by omega
    exact exactGas ▸ joined
  · dsimp only
    intro t G' lower upper notBelow notInside ready
    change ¬ tick.toInt < lo.toInt at notBelow
    change ¬ tick.toInt < up.toInt at notInside
    obtain ⟨amount, cast⟩ := aboveMath notBelow notInside
    have reserve : c + 3124 ≤ G := by
      rw [show (3124 : Nat) = negativeRouteReservePriced tick lo up from
        ((if_neg notBelow).trans (if_neg notInside)).symm]
      exact gas
    refine principal_above_negative_forward R.code R.fork ready neg loValid upValid loPrice upPrice
      amount cast (by omega) fun u joined => ?_
    refine k u G' lower (by omega) ?_
    simp only [principal, finalWorld, charge, ite_eq_right notBelow, ite_eq_right notInside]
    have exactGas : c + 233 + (497 + tickMathGas lo + tickMathGas up) =
        c + (730 + tickMathGas lo + tickMathGas up) := by omega
    exact exactGas ▸ joined

/-- **The clears and the principal route, priced**: as `principal_negative_clear_forwardAt`, with
each cleared tick's words written zero (`clearTicks_walkPriced`) and the pool's first word, warm
where the clears start, carried across them (`Sh.warm`) into the priced route. -/
theorem principal_negative_clear_forwardAtPriced
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {base lo up d pid fees off len pLo pUp a0 a1 : U256} {P : Frame.Running → Prop}
    (R : GasModify.Req ctx)
    (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ s.accessedStorageKeys)
    (neg : d.toInt.bmod (2 ^ 128) < 0)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat) :
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then W else GasModify.clearTickWorld W ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else GasModify.clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx.recipient key
    let new := GasModify.positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (GasModify.positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    c + lowerCost + upperCost + 15 + negativeRouteReservePriced tick lo up ≤ G →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      U256.signextend 0xf d = d ∧ 0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    (∀ t G', G ≤ G' → G' ≤ G + 34900 →
      Sh finalWorld t
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m2 G' (c + charge) → Reach ⟨0x179e, ctx, t⟩ P) →
    Reach ⟨0x19dc, ctx, s⟩ P := by
  intro lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new principal
    finalWorld routeCharge charge budget belowMath insideMath aboveMath k
  let clearSpent := c + lowerCost + upperCost + 15
  have reserve : clearSpent + negativeRouteReservePriced tick lo up ≤ G := budget
  have clearBudget : clearSpent ≤ G := by omega
  obtain ⟨paid2, keeps⟩ := GasModify.clearTicks_memory_keeps (m := m) base lo up paid
  change m2.size = 864 at paid2
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have baseWord2 : m2.wordAt 0x80 = base :=
    (keeps 0x80 (by decide)).trans baseWord
  refine Sh.warm (pc' := 0x1794) (R := fun t => ∃ G1, G ≤ G1 ∧ G1 ≤ G + 30000 ∧
      Sh W2 t (0x5a6bcfda :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m2 G1 clearSpent)
    hot (fun kw => GasModify.clearTicks_walkPriced (S := amountsTail pid fees off len) R h paid
      baseWord rfl rfl (by change 11 + 16 < 1024; decide) clearBudget
      fun t G1 lower1 upper1 cleared => kw t ⟨G1, lower1, upper1, cleared⟩) ?_
  rintro t ⟨G1, lower1, upper1, cleared⟩ hot1
  have routeBudget : clearSpent + negativeRouteReservePriced tick lo up ≤ G1 := reserve.trans lower1
  refine principal_negative_route_forwardAtPriced (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
    R cleared paid2 baseWord2 hot1 neg loValid upValid loPrice upPrice routeBudget
    belowMath insideMath aboveMath ?_
  intro u G2 lower2 upper2 joined
  change Sh finalWorld u
    (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
    m2 G2 (clearSpent + routeCharge) at joined
  have exactCharge : clearSpent + routeCharge = c + charge := by
    change c + lowerCost + upperCost + 15 + routeCharge =
      c + (lowerCost + upperCost + 15 + routeCharge)
    omega
  exact k u G2 (lower1.trans lower2) (by omega) (exactCharge ▸ joined)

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

/-- The zero-delta position path returns without making a call. -/
theorem positionZero_finishKeeps {s : Frame.State} {m : Memory} {G c : Nat}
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
    ∃ out G', RunKeeps ⟨0x173e, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
        (Blanc.Chain.CallView.CallsAre · []) ∧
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
  obtain ⟨out, tail, world, left⟩ :=
    callerDelta_finishKeeps R ready eventPaid eventFree guard0 guard1 postGas
  have spent : c + 52036 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) = charge := by
    dsimp only [charge]
    omega
  exact ⟨out, G', RunKeeps.prefix beforePostingRun tail, world, lower, upper, by rw [left, spent]⟩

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
  obtain ⟨out, G', run, world, lower, upper, left⟩ :=
    positionZero_finishKeeps R h paid free fits0 fits1 other nonpositive disabled gas guard0 guard1
  exact ⟨out, G', run.nonempty, world, lower, upper, left⟩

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

/-- The principal and fee join returns without making a call. -/
theorem principalJoin_finishKeeps {s : Frame.State} {m : Memory} {G c : Nat}
    {pd pid fees off len : U256} (R : Req ctx)
    (h : Sh W s (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: pd :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : c + 4609 ≤ G) :
    let hi := pd.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128
    let lo := U256.signextend 0xf pd + U256.signextend 0xf fees
    let delta := joinDeltaWord pd fees
    let events := modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld W ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget W ctx key0
    let old1 := tget w1 ctx key1
    U256.signextend 0xf hi = hi → U256.signextend 0xf lo = lo →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out, RunKeeps ⟨0x179e, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
        (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧
      out.machine.gasLeft = G - (c + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro hi lo delta events high low key0 key1 w1 w2 old0 old1 hiFits loFits guard0 guard1
  have eventPaid : events.size = 896 := modifyEventMemory_size paid
  have eventFree : events.wordAt 0x40 = 0x300 :=
    (modifyEventMemory_wordAt m 0x40 (by decide)).trans free
  have eventSign : (events.wordAt 0x180).toInt ≤ 0 :=
    (congrArg U256.toInt (modifyEventMemory_wordAt m 0x180 (by decide))).le.trans nonpositive
  have deltaEq : delta = feesDeltaWord hi lo := by
    change joinDeltaWord pd fees = _
    have shift : (Bytes.toU256 [128]).toNat = 128 := by decide
    have width : Bytes.toU256 [15] = (0xf : U256) := by decide
    simp only [joinDeltaWord, shift, width, hi, lo]
  let Post (t : Frame.Running) : Prop :=
    t.pc = 0x3652 ∧ t.context = ctx ∧
      Sh W t.state [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40, 0x5a6bcfda]
        events G (c + 3085)
  have path : Reach ⟨0x179e, ctx, s⟩ Post := by
    refine principal_fee_join_amounts_forward R.code R.fork h hiFits loFits (by omega) fun _ joined => ?_
    refine modifyEvent_walk R joined paid free (by omega) fun _ atHook => ?_
    refine after_removal_skip_to_post R.code R.fork atHook eventPaid other eventSign disabled
      (by omega) fun _ atPosting => ?_
    have sameStack := congrArg (fun word : U256 =>
      [0xa0, word, ctx.caller.toU256, 0x1860, fees, word, 0x40, 0x5a6bcfda]) deltaEq.symm
    exact Reach.here ⟨rfl, rfl,
      (atPosting.stack_eq sameStack).regas (G' := G) (c' := c + 3085) (by omega) (by omega)⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨beforePosting⟩, atPosting, sameContext, ready⟩ := path
  change pc = 0x3652 at atPosting
  change actual = ctx at sameContext
  subst pc
  subst actual
  have gas0 := accountDeltaGas_le old0 high
  have gas1 := accountDeltaGas_le old1 low
  have postGas : c + 3085 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) ≤ G := by omega
  obtain ⟨out, afterPosting, world, gasLeft⟩ :=
    callerDelta_finishKeeps R ready eventPaid eventFree guard0 guard1 postGas
  have spent : c + 3085 + (132 + accountDeltaGas old0 high + accountDeltaGas old1 low) =
      c + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low := by omega
  exact ⟨out, RunKeeps.prefix beforePosting afterPosting, world, by rw [gasLeft, spent]⟩

/-- From the principal-and-fee join, execute the removal event, caller
accounting, and deployed 64-byte return under the no-after-hook guard. -/
theorem principalJoin_finish {s : Frame.State} {m : Memory} {G c : Nat}
    {pd pid fees off len : U256} (R : Req ctx)
    (h : Sh W s (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: pd :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : c + 4609 ≤ G) :
    let hi := pd.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128
    let lo := U256.signextend 0xf pd + U256.signextend 0xf fees
    let delta := joinDeltaWord pd fees
    let events := modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld W ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget W ctx key0
    let old1 := tget w1 ctx key1
    U256.signextend 0xf hi = hi → U256.signextend 0xf lo = lo →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out, Nonempty (Frame.Run ⟨0x179e, ctx, s⟩
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧
      out.machine.gasLeft = G - (c + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro hi lo delta events high low key0 key1 w1 w2 old0 old1 hiFits loFits guard0 guard1
  obtain ⟨out, run, world, left⟩ :=
    principalJoin_finishKeeps R h paid free other nonpositive disabled gas hiFits loFits guard0 guard1
  exact ⟨out, run.nonempty, world, left⟩

/-- The zero-delta fee-growth body reaches position fees without changing the world. -/
theorem zeroPosition_fromInside {s : Frame.State} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    {base lo up salt pid tp off len : U256} (R : Req ctx)
    (entry : Sh W s [0, 0x140, pid, tp, off, len, up, 0, lo, 0xa0, 0x1c0, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (free : m.wordAt 0x40 = 0x300)
    (ownerWord : m.wordAt 0x1c0 = ctx.caller.toU256) (saltWord : m.wordAt 0x260 = salt)
    (baseWord : m.wordAt 0x80 = base)
    (live : (sget W ctx (positionSlot base ctx.caller lo up salt)).and mask128W ≠ 0)
    (gas : c + 4746 + insideBranchReserve (insideCurrentTick W ctx base) lo up ≤ G) :
    let slot := positionSlot base ctx.caller lo up salt
    let scratch := insideScratch (insideScratch m base lo) base up
    let result := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let spent := c + 4746 + insideBranchReserve (insideCurrentTick W ctx base) lo up
    (∀ t G', G ≤ G' → G' ≤ G + 16000 →
      Sh W t (positionFeeStack (sget W ctx slot) slot up 0 pid tp off len
        (insideWord W ctx.recipient base lo up 1) lo (insideWord W ctx.recipient base lo up 2))
        result G' spent → Reach ⟨0x173e, ctx, t⟩ P) →
    Reach ⟨0x165a, ctx, s⟩ P := by
  intro slot scratch result spent k
  let ct := insideCurrentTick W ctx base
  let branch := insideBranchReserve ct lo up
  let firstSpent := c + 2297
  let positionSpent := firstSpent + branch
  let loadedSpent := positionSpent + 2365
  let in0 := insideWord W ctx.recipient base lo up 1
  let in1 := insideWord W ctx.recipient base lo up 2
  change c + 4746 + branch ≤ G at gas
  have scratchPaid : scratch.size = 768 :=
    insideScratch_size (insideScratch_size paid base lo) base up
  have scratchWord (i : Nat) (outside : 64 ≤ i) : scratch.wordAt i = m.wordAt i :=
    (insideScratch_wordAt (insideScratch m base lo) base up i outside).trans
      (insideScratch_wordAt m base lo i outside)
  have scratchBase : scratch.wordAt 0x80 = base :=
    (scratchWord 0x80 (by decide)).trans baseWord
  have reads : insideBranchReads ct lo up ≤ 6 := by
    unfold insideBranchReads
    split
    · decide
    · split <;> decide
  have launch : firstSpent ≤ G := by
    change c + 2297 ≤ G
    omega
  refine inside_to_first_branch (ctx := ctx) (P := P) (W := W) (s := s) (m := m) (G := G) (c := c)
    (base := base) (pid := pid) (tp := tp) (off := off) (len := len) (up := up) (d := 0)
    (lo := lo) (rp := 0x1c0) R.code R.fork entry paid baseWord launch
    fun atBranch G1 lower1 upper1 rawBranch => ?_
  have branchReady : Sh W atBranch [0x1acf, U256.eqCheck 0 (U256.sltCheck ct lo),
      ct, tickSlot base up, 0, 0, 0x140, pid, tp, off, len, up, tickSlot base lo, lo, 0xa0,
      0x1c0, 0x5a6bcfda] scratch G1 firstSpent := rawBranch
  have branchGas : positionSpent ≤ G1 := by
    change c + 2297 + branch ≤ G1
    omega
  refine inside_branch_to_position (ctx := ctx) (P := P) (W := W) (s := atBranch)
    (m := scratch) (G := G1) (c := firstSpent) (base := base) (pid := pid) (tp := tp)
    (off := off) (len := len) (up := up) (d := 0) (lo := lo) (rp := 0x1c0)
    R.code R.fork branchReady scratchPaid scratchBase branchGas
    fun atPosition G2 lower2 upper2 rawPosition => ?_
  have positionReady : Sh W atPosition [0x1c0, 0, 0, 0x140, pid, tp, off, len, up, in0, lo,
      0xa0, in1, 0x5a6bcfda] scratch G2 positionSpent := rawPosition
  have upper2' : G2 ≤ G1 + 2000 * insideBranchReads ct lo up := upper2
  have loadGas : loadedSpent ≤ G2 := by
    change c + 2297 + branch + 2365 ≤ G2
    omega
  refine positionLoad_walk (ctx := ctx) (P := P) (W := W) (s := atPosition) (m := scratch)
    (G := G2) (c := positionSpent) (up := up) (d := 0) (pid := pid) (tp := tp) (off := off)
    (len := len) (in0 := in0) (lo := lo) (in1 := in1) (owner := ctx.caller) (base := base)
    (salt := salt) R positionReady scratchPaid ((scratchWord 0x40 (by decide)).trans free)
    ((scratchWord 0x1c0 (by decide)).trans ownerWord) ((scratchWord 0x260 (by decide)).trans saltWord)
    scratchBase loadGas fun atLoaded G3 lower3 upper3 rawLoaded => ?_
  let old := sget W ctx slot
  have loadReady : Sh W atLoaded (positionLoadedStack old slot up 0 pid tp off len in0 lo in1)
      result G3 loadedSpent := by
    change Sh W atLoaded [old, mask128W, up, 0, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0,
      in1, 0x5a6bcfda] result G3 loadedSpent
    exact rawLoaded
  have zero : (0 : U256) = 0 := rfl
  have zeroCharge : (if (0 : U256) = 0 then 84 else 24387) = 84 := ite_eq_left zero
  have zeroRefund : (if (0 : U256) = 0 then 0 else 24100) = 0 := ite_eq_left zero
  have zeroWorld :
      (if (0 : U256) = 0 then W else sstoreWorld W ctx.recipient slot
        (positionLiquidityStoreWord old (positionLiquiditySum old 0))) = W := ite_eq_left zero
  have updateGas : loadedSpent + (if (0 : U256) = 0 then 84 else 24387) ≤ G3 := by
    rw [zeroCharge]
    change c + 2297 + branch + 2365 + 84 ≤ G3
    omega
  refine positionUpdate_walk (ctx := ctx) (P := P) (W := W) (s := atLoaded) (m := result)
    (G := G3) (c := loadedSpent) (slot := slot) (up := up) (d := 0) (pid := pid) (tp := tp)
    (off := off) (len := len) (in0 := in0) (lo := lo) (in1 := in1) R loadReady
    (show U256.signextend 0xf 0 = 0 by decide) (fun _ => live) (fun impossible => absurd zero impossible)
    updateGas fun t G4 lower4 upper4 rawUpdated => ?_
  have rawUpper4 : G4 ≤ G3 + 0 :=
    Eq.mp (congrArg (fun refund : Nat => G4 ≤ G3 + refund) zeroRefund) upper4
  have upper4' : G4 ≤ G3 := rawUpper4.trans (Nat.le_of_eq (Nat.add_zero G3))
  have exactSpent : loadedSpent + (if (0 : U256) = 0 then 84 else 24387) = spent := by
    rw [zeroCharge]
    change c + 2297 + branch + 2365 + 84 = c + 4746 + branch
    omega
  have lower : G ≤ G4 := lower1.trans (lower2.trans (lower3.trans lower4))
  have upper : G4 ≤ G + 16000 := by omega
  exact k t G4 lower upper
    ⟨rawUpdated.stack, rawUpdated.memory,
      rawUpdated.gas.trans (congrArg (fun n : Nat => G4 - n) exactSpent),
      exactSpent ▸ rawUpdated.le, rawUpdated.world.trans zeroWorld⟩

/-- Exact position-fee memory of a fresh zero-delta call. -/
def freshZeroPositionMemory (ctx : CallContext) : Memory :=
  positionFeeEntryMemory ctx (mm27 ctx)

/-- Exact position-fee stack of a fresh zero-delta call. -/
def freshZeroPositionStack (W : World) (ctx : CallContext) : List U256 :=
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let slot := positionSlot base ctx.caller lo up (cw ctx 0x104)
  positionFeeStack (sget W ctx slot) slot up 0 (poolId ctx) 0x280 0x164 0
    (insideWord W ctx.recipient base lo up 1) lo (insideWord W ctx.recipient base lo up 2)

/-- Charge of the fresh zero prefix at the position-fee entry. -/
def freshZeroPositionCharge (W : World) (ctx : CallContext) : Nat :=
  9269 + insideBranchReserve (insideCurrentTick W ctx (poolSlot ctx))
    (U256.signextend 2 (cw ctx 0xa4)) (U256.signextend 2 (cw ctx 0xc4))

theorem freshZeroPositionCharge_le (W : World) (ctx : CallContext) :
    freshZeroPositionCharge W ctx ≤ 22013 := by
  unfold freshZeroPositionCharge insideBranchReserve
  split
  · decide
  · split <;> decide

private theorem zeroPosition_fromHead {s : Frame.State} {m : Memory} {G : Nat}
    {P : Frame.Running → Prop} (R : Req ctx)
    (h : Sh W s [0, 0x140, poolId ctx, 0x280, 0x164, 0, U256.signextend 2 (cw ctx 0xc4), 0,
      U256.signextend 2 (cw ctx 0xa4), 0xa0, 0x1c0, 0x5a6bcfda] m G 4523)
    (paid : m.size = 768) (free : m.wordAt 0x40 = 0x300)
    (owner : m.wordAt 0x1c0 = ctx.caller.toU256) (salt : m.wordAt 0x260 = cw ctx 0x104)
    (pool : m.wordAt 0x80 = poolSlot ctx)
    (live : (sget W ctx
      (positionSlot (poolSlot ctx) ctx.caller (U256.signextend 2 (cw ctx 0xa4))
        (U256.signextend 2 (cw ctx 0xc4)) (cw ctx 0x104))).and mask128W ≠ 0)
    (gas : freshZeroPositionCharge W ctx ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 16000 →
      Sh W t (freshZeroPositionStack W ctx) (positionFeeEntryMemory ctx m)
        G' (freshZeroPositionCharge W ctx) → Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x165a, ctx, s⟩ P := by
  let base := poolSlot ctx
  let lower := U256.signextend 2 (cw ctx 0xa4)
  let upper := U256.signextend 2 (cw ctx 0xc4)
  have enough : 4523 + 4746 + insideBranchReserve (insideCurrentTick W ctx base) lower upper ≤ G := gas
  refine zeroPosition_fromInside (ctx := ctx) (W := W) (P := P) (s := s) (m := m) (G := G) (c := 4523)
    (base := base) (lo := lower) (up := upper) (salt := cw ctx 0x104) (pid := poolId ctx)
    (tp := 0x280) (off := 0x164) (len := 0) R h paid free owner salt pool live enough ?_
  intro t G' lowerGas upperGas atFees
  exact k t G' lowerGas upperGas atFees

/-- Reach the exact position-fee entry and retain the savings from both pieces of the walk. -/
theorem freshZero_toFees {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0)
    (zero : U256.signextend 0xf (cw ctx 0xe4) = 0)
    (live : (sget W ctx
      (positionSlot (poolSlot ctx) ctx.caller (U256.signextend 2 (cw ctx 0xa4))
        (U256.signextend 2 (cw ctx 0xc4)) (cw ctx 0x104))).and mask128W ≠ 0)
    (gas : 22013 ≤ G) :
    Reach ⟨0, ctx, s⟩ (fun t => t.pc = 0x173e ∧ t.context = ctx ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 18000 ∧
        Sh W t.state (freshZeroPositionStack W ctx) (freshZeroPositionMemory ctx)
          G' (freshZeroPositionCharge W ctx)) := by
  let Cut (t : Frame.Running) : Prop := t.pc = 0x173e ∧ t.context = ctx ∧
    ∃ G', G ≤ G' ∧ G' ≤ G + 18000 ∧
      Sh W t.state (freshZeroPositionStack W ctx) (freshZeroPositionMemory ctx)
        G' (freshZeroPositionCharge W ctx)
  change Reach ⟨0, ctx, s⟩ Cut
  have enough : 4523 ≤ G := (show 4523 ≤ 22013 by decide).trans gas
  refine headZero_walk (ctx := ctx) (W := W) (P := Cut) (s := s) (G := G)
    R F initial zero enough ?_
  intro t G1 lower1 upper1 atInside
  obtain ⟨free, owner, salt⟩ := zero_mm27_positionWords ctx
  have bodyGas := (freshZeroPositionCharge_le W ctx).trans (gas.trans lower1)
  refine zeroPosition_fromHead (ctx := ctx) (W := W) (P := Cut) (s := t) (m := mm27 ctx) (G := G1)
    R atInside (mm27_size ctx) free owner salt (mm27_w80 ctx) live bodyGas ?_
  intro result G2 lower2 upper2 ready
  have upper : G2 ≤ G + 18000 := calc
    G2 ≤ G1 + 16000 := upper2
    _ ≤ (G + 2000) + 16000 := Nat.add_le_add_right upper1 16000
    _ = G + 18000 := Nat.add_assoc G 2000 16000
  exact Reach.here ⟨rfl, rfl, G2, lower1.trans lower2, upper, ready⟩

/-- Repacking the two signed int128 lanes of any fee word yields the original word. -/
theorem feesDeltaWord_roundtrip (w : U256) :
    feesDeltaWord (w.arithmeticShiftRight 128) (U256.signextend 0xf w) = w := by
  have shift : (Bytes.toU256 [128]).toNat = 128 := by decide
  have modulus : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
  have signFill : (2 : Nat) ^ 256 - 2 ^ 128 = (2 ^ 128 - 1) * 2 ^ 128 := by decide
  have highWidth : w.toNat >>> (128 : Nat) < (2 : Nat) ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128), ← modulus]
    exact U256.toNat_lt w
  have highMod :
      (w.arithmeticShiftRight 128).toNat % 2 ^ 128 = w.toNat >>> (128 : Nat) := by
    rw [U256.toNat_arithmeticShiftRight]
    change (if w.isNegative then
        (w.toNat >>> (128 : Nat)) + (2 ^ 256 - 2 ^ 128)
      else w.toNat >>> (128 : Nat)) % 2 ^ 128 = w.toNat >>> (128 : Nat)
    split
    · rw [signFill, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt highWidth]
    · exact Nat.mod_eq_of_lt highWidth
  have high : ((w.arithmeticShiftRight 128) <<< (128 : Nat)).toNat =
      Nat.clearLowBits w.toNat 128 := by
    calc
      ((w.arithmeticShiftRight 128) <<< (128 : Nat)).toNat =
          ((w.arithmeticShiftRight 128).toNat % 2 ^ 128) * 2 ^ 128 := by
        rw [U256.toNat_shiftLeft, Nat.shiftLeft_eq, modulus, Nat.mul_mod_mul_right]
      _ = (w.toNat >>> (128 : Nat)) * 2 ^ 128 :=
        congrArg (fun n : Nat => n * 2 ^ 128) highMod
      _ = Nat.clearLowBits w.toNat 128 := by
        change (w.toNat >>> (128 : Nat)) * 2 ^ 128 = w.toNat >>> 128 <<< 128
        rw [Nat.shiftLeft_eq]
  have low : (mask128W.and (U256.signextend 0xf w)).toNat = w.toNat % 2 ^ 128 := by
    rw [toNat_mask128_and, U256.toNat_signextend, ite_eq_left (show (0xf : U256).toNat < 31 by decide)]
    change (if w.toNat.testBit 127 then 2 ^ 256 - 2 ^ 128 + w.toNat % 2 ^ 128
      else w.toNat % 2 ^ 128) % 2 ^ 128 = w.toNat % 2 ^ 128
    split
    · rw [signFill, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    · exact Nat.mod_mod _ _
  apply U256.toNat_inj
  rw [feesDeltaWord, shift, U256.toNat_or, high, low]
  exact Nat.clearLowBits_or_lowBits w.toNat 128

/-- The exact zero-modification return, with the fee-entry operands carried symbolically. -/
private def ZeroModifyRawAt
    (W : World) (ctx : CallContext) (m : Memory) (start : Frame.Running) (G c : Nat)
    (liq in0 in1 slot : U256) : Prop :=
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
  (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
  (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
  (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
  (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
  ∃ out G', Nonempty (Frame.Run start (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
    out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 66200 ∧
    out.machine.gasLeft = G' - (c + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low)

private def ZeroModifyRawAtWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (W : World) (ctx : CallContext) (m : Memory) (start : Frame.Running) (G c : Nat)
    (liq in0 in1 slot : U256) : Prop :=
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
  (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
  (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
  (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
  (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
  ∃ out G', Witness start (.ok (.finished (delta.toBytes ++ fees.toBytes) out)) ∧
    out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 66200 ∧
    out.machine.gasLeft = G' - (c + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low)

/-- Compose a witnessed prefix with the zero-delta suffix using symbolic fee operands. -/
private theorem positionZero_prependWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    {start : Frame.Running} {state : Frame.State} {m : Memory} {G G1 c : Nat}
    {old in0 in1 slot pid off len up lo tp : U256} (R : Req ctx)
    (prepend : ∀ {e}, RunKeeps ⟨0x173e, ctx, state⟩ e
      (Blanc.Chain.CallView.CallsAre · []) → Witness start e)
    (atFees : Sh W state (positionFeeStack old slot up 0 pid tp off len in0 lo in1) m G1 c)
    (lower : G ≤ G1) (upper : G1 ≤ G + 18000)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (offFlag : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : c + 53560 ≤ G1) : ZeroModifyRawAtWith Witness W ctx m start G c (old.and mask128W) in0 in1 slot := by
  unfold ZeroModifyRawAtWith
  intro fees delta events high low key0 key1 checkpoints w1 w2 old0 old1 fits0 fits1 guard0 guard1
  obtain ⟨out, G2, afterFees, world, lower2, upper2, left⟩ :=
    positionZero_finishKeeps (ctx := ctx) (W := W) (s := state) (m := m) (G := G1) (c := c)
      (liq := old.and mask128W) (in0 := in0) (in1 := in1) (slot := slot)
      (pid := pid) (off := off) (len := len) (up := up) (lo := lo) (tp := tp)
      R atFees paid free fits0 fits1 other nonpositive offFlag gas guard0 guard1
  have rebate : G2 ≤ G + 66200 := calc
    G2 ≤ G1 + 48200 := upper2
    _ ≤ (G + 18000) + 48200 := Nat.add_le_add_right upper 48200
    _ = G + 66200 := Nat.add_assoc G 18000 48200
  exact ⟨out, G2, prepend afterFees, world, lower.trans lower2, rebate, left⟩

private theorem positionZero_prepend
    {start : Frame.Running} {state : Frame.State} {m : Memory} {G G1 c : Nat}
    {old in0 in1 slot pid off len up lo tp : U256} (R : Req ctx)
    (beforeFees : Frame.Run.Prefix start ⟨0x173e, ctx, state⟩)
    (atFees : Sh W state (positionFeeStack old slot up 0 pid tp off len in0 lo in1) m G1 c)
    (lower : G ≤ G1) (upper : G1 ≤ G + 18000)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (offFlag : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : c + 53560 ≤ G1) : ZeroModifyRawAt W ctx m start G c (old.and mask128W) in0 in1 slot := by
  exact positionZero_prependWith (fun r e => Nonempty (Frame.Run r (.exit e))) R
    (fun h => h.nonempty.elim fun t => ⟨Frame.Run.append beforeFees t⟩)
    atFees lower upper paid free other nonpositive offFlag gas

/-- Exact raw result of a zero-liquidity modification, including both caller postings. -/
def ZeroModifyRawResult (W : World) (ctx : CallContext) (m : Memory) (s : Frame.State) (G : Nat) : Prop :=
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let slot := positionSlot base ctx.caller lo up (cw ctx 0x104)
  let old := sget W ctx slot
  let in0 := insideWord W ctx.recipient base lo up 1
  let in1 := insideWord W ctx.recipient base lo up 2
  old.and mask128W ≠ 0 →
  ZeroModifyRawAt W ctx m ⟨0, ctx, s⟩ G (freshZeroPositionCharge W ctx) (old.and mask128W) in0 in1 slot

private def ZeroModifyRawResultWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop) (W : World) (ctx : CallContext) (m : Memory) (s : Frame.State) (G : Nat) : Prop :=
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let slot := positionSlot base ctx.caller lo up (cw ctx 0x104)
  let old := sget W ctx slot
  let in0 := insideWord W ctx.recipient base lo up 1
  let in1 := insideWord W ctx.recipient base lo up 2
  old.and mask128W ≠ 0 →
  ZeroModifyRawAtWith Witness W ctx m ⟨0, ctx, s⟩ G (freshZeroPositionCharge W ctx) (old.and mask128W) in0 in1 slot

private theorem modifyZero_finish_fromPrefixWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (retain : ∀ {r e}, RunKeeps r e (Blanc.Chain.CallView.CallsAre · []) → Witness r e) {s : Frame.State} {m : Memory} {G : Nat} (R : Req ctx)
    (beforeFees : (sget W ctx
      (positionSlot (poolSlot ctx) ctx.caller (U256.signextend 2 (cw ctx 0xa4))
        (U256.signextend 2 (cw ctx 0xc4)) (cw ctx 0x104))).and mask128W ≠ 0 →
      Reach ⟨0, ctx, s⟩ fun t => t.pc = 0x173e ∧ t.context = ctx ∧
        ∃ G', G ≤ G' ∧ G' ≤ G + 18000 ∧
          Sh W t.state (freshZeroPositionStack W ctx) m G' (freshZeroPositionCharge W ctx))
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (off : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : 75573 ≤ G) : ZeroModifyRawResultWith Witness W ctx m s G := by
  unfold ZeroModifyRawResultWith
  intro base lo up slot old in0 in1 live
  obtain ⟨⟨pc, actual, state⟩, ⟨walked⟩, atFees, sameContext, G1, lower, upper, ready⟩ :=
    beforeFees live
  change pc = 0x173e at atFees
  change actual = ctx at sameContext
  subst pc
  subst actual
  let c := freshZeroPositionCharge W ctx
  have sameStack : freshZeroPositionStack W ctx =
      positionFeeStack old slot up 0 (poolId ctx) 0x280 0x164 0 in0 lo in1 := rfl
  have atFeeState : Sh W state (positionFeeStack old slot up 0 (poolId ctx) 0x280 0x164 0 in0 lo in1)
      m G1 c := ready.stack_eq sameStack
  have reserve : c ≤ 22013 := freshZeroPositionCharge_le W ctx
  have enough : c + 53560 ≤ G1 := (Nat.add_le_add_right reserve 53560).trans (gas.trans lower)
  exact positionZero_prependWith Witness (ctx := ctx) (W := W) (start := ⟨0, ctx, s⟩) (state := state)
    (m := m) (G := G) (G1 := G1) (c := c) (old := old) (in0 := in0) (in1 := in1)
    (slot := slot) (pid := poolId ctx) (off := 0x164) (len := 0) (up := up) (lo := lo) (tp := 0x280)
    R (fun h => retain (RunKeeps.prefix walked h)) atFeeState lower upper paid free other nonpositive off enough

private theorem modifyZero_finish_fromPrefix {s : Frame.State} {m : Memory} {G : Nat} (R : Req ctx)
    (beforeFees : (sget W ctx
      (positionSlot (poolSlot ctx) ctx.caller (U256.signextend 2 (cw ctx 0xa4))
        (U256.signextend 2 (cw ctx 0xc4)) (cw ctx 0x104))).and mask128W ≠ 0 →
      Reach ⟨0, ctx, s⟩ fun t => t.pc = 0x173e ∧ t.context = ctx ∧
        ∃ G', G ≤ G' ∧ G' ≤ G + 18000 ∧
          Sh W t.state (freshZeroPositionStack W ctx) m G' (freshZeroPositionCharge W ctx))
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (off : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (gas : 75573 ≤ G) : ZeroModifyRawResult W ctx m s G := by
  exact modifyZero_finish_fromPrefixWith (fun r e => Nonempty (Frame.Run r (.exit e))) (fun h => h.nonempty)
    R beforeFees paid free other nonpositive off gas

private theorem freshZero_returnMemory (F : Facts W ctx)
    (zero : U256.signextend 0xf (cw ctx 0xe4) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) :
    let m := freshZeroPositionMemory ctx
    m.size = 864 ∧ m.wordAt 0x40 = 0x300 ∧
      ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W ∧
      (m.wordAt 0x180).toInt ≤ 0 ∧ ((m.wordAt 0x120).and mask160W).and 0x100 = 0 := by
  intro m
  let entry := match (false : Bool) with
    | false => mm27 ctx
    | true => tickFlagsMemory W ctx
  have selected : entry = mm27 ctx := rfl
  have observedMemory : positionFeeEntryMemory ctx entry = m :=
    congrArg (positionFeeEntryMemory ctx) selected
  let observations := positionFeeMemory_facts W ctx false
  have paid : m.size = 864 :=
    Eq.mp (congrArg (fun memory : Memory => memory.size = 864) observedMemory) observations.1
  have free : m.wordAt 0x40 = 0x300 :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x40 = 0x300) observedMemory) observations.2.1
  have hook : m.wordAt 0x120 = cw ctx 0x84 :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x120 = cw ctx 0x84) observedMemory)
      observations.2.2.2.1
  have delta : m.wordAt 0x180 = cw ctx 0xe4 :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x180 = cw ctx 0xe4) observedMemory)
      observations.2.2.2.2.1
  have rawZero : cw ctx 0xe4 = 0 :=
    (Blanc.Lift.WordBits.U256.sub_eq_zero_iff'.mp F.deltaWidth).symm.trans zero
  have other : ctx.caller.toU256 ≠ (cw ctx 0x84).and mask160W :=
    fun eq => F.callerNotHook (Blanc.Lift.WordBits.U256.sub_eq_zero_iff'.mpr eq)
  refine ⟨paid, free, ?_, ?_, ?_⟩
  · exact Eq.mp (congrArg (fun word : U256 => ctx.caller.toU256 ≠ word.and mask160W) hook.symm) other
  · exact (congrArg U256.toInt (delta.trans rawZero)).le
  · exact Eq.mp (congrArg (fun word : U256 => (word.and mask160W).and 0x100 = 0) hook.symm) disabled

/-- A fresh zero-liquidity modification posts both fee lanes and returns the two ABI words. -/
private theorem modifyZero_fresh_finishWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (retain : ∀ {r e}, RunKeeps r e (Blanc.Chain.CallView.CallsAre · []) → Witness r e) {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0)
    (zero : U256.signextend 0xf (cw ctx 0xe4) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) (gas : 75573 ≤ G) :
    ZeroModifyRawResultWith Witness W ctx (freshZeroPositionMemory ctx) s G := by
  let WalksToFees (m : Memory) : Prop :=
    (sget W ctx (positionSlot (poolSlot ctx) ctx.caller (U256.signextend 2 (cw ctx 0xa4))
      (U256.signextend 2 (cw ctx 0xc4)) (cw ctx 0x104))).and mask128W ≠ 0 →
    Reach ⟨0, ctx, s⟩ fun t => t.pc = 0x173e ∧ t.context = ctx ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 18000 ∧
        Sh W t.state (freshZeroPositionStack W ctx) m G' (freshZeroPositionCharge W ctx)
  let MemoryReady (m : Memory) : Prop :=
    m.size = 864 ∧ m.wordAt 0x40 = 0x300 ∧
      ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W ∧
      (m.wordAt 0x180).toInt ≤ 0 ∧ ((m.wordAt 0x120).and mask160W).and 0x100 = 0
  have prefixGas : 22013 ≤ G := (show 22013 ≤ 75573 by decide).trans gas
  have concreteWalk : WalksToFees (freshZeroPositionMemory ctx) :=
    fun live => freshZero_toFees R F initial zero live prefixGas
  have concreteMemory : MemoryReady (freshZeroPositionMemory ctx) := freshZero_returnMemory F zero disabled
  generalize chosenMemory : freshZeroPositionMemory ctx = m
  have beforeFees : WalksToFees m := Eq.mp (congrArg WalksToFees chosenMemory) concreteWalk
  have observed : MemoryReady m := Eq.mp (congrArg MemoryReady chosenMemory) concreteMemory
  obtain ⟨paid, free, other, nonpositive, off⟩ := observed
  exact modifyZero_finish_fromPrefixWith Witness retain (ctx := ctx) (W := W) (m := m)
    (s := s) (G := G) R beforeFees paid free other nonpositive off gas

theorem modifyZero_fresh_finish {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0)
    (zero : U256.signextend 0xf (cw ctx 0xe4) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) (gas : 75573 ≤ G) :
    ZeroModifyRawResult W ctx (freshZeroPositionMemory ctx) s G := by
  exact modifyZero_fresh_finishWith (fun r e => Nonempty (Frame.Run r (.exit e))) (fun h => h.nonempty)
    R F initial zero disabled gas

/-- A fresh zero-liquidity modification enters and settles the supplied non-precompile call
child with its two ABI words, both caller postings, and its exact remaining gas. -/
theorem modifyZero_successfulCallKeeps {f : Frame} {a : Address}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (zero : U256.signextend 0xf (cw f.message.context 0xe4) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (gas : 75573 ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let slot := positionSlot base ctx.caller lo up (cw ctx 0x104)
    let liq := (sget W ctx slot).and mask128W
    let in0 := insideWord W ctx.recipient base lo up 1
    let in1 := insideWord W ctx.recipient base lo up 2
    let m := freshZeroPositionMemory ctx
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
    let bytes := delta.toBytes ++ fees.toBytes
    let charge := freshZeroPositionCharge W ctx + 52168
      + accountDeltaGas old0 high + accountDeltaGas old1 low
    liq ≠ 0 →
    (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 66200 ∧
      out.machine.gasLeft = G' - charge ∧ charge ≤ 75573 ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - charge) meter w2 sub trail) := by
  intro ctx W base lo up slot liq in0 in1 m fees delta events high low key0 key1
    checkpoints w1 w2 old0 old1 bytes charge live fits0 fits1 guard0 guard1
  obtain ⟨⟨pc, context, state⟩, entered, atEntry, sameContext, initial⟩ :=
    enter_call_fresh kind R.noValue callee notPrecompile
  change pc = 0 at atEntry
  change context = ctx at sameContext
  subst pc
  subst context
  obtain ⟨out, G', run, world, lower, upper, left⟩ :=
    modifyZero_fresh_finishWith (fun r e => RunKeeps r e (Blanc.Chain.CallView.CallsAre · [])) (fun h => h)
      (ctx := ctx) (W := W) (s := state) (G := f.message.gas)
      R F initial zero disabled gas live fits0 fits1 guard0 guard1
  change RunKeeps ⟨0, ctx, state⟩ (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) at run
  change out.world = w2 at world
  change out.machine.gasLeft = G' - charge at left
  have bounded : charge ≤ 75573 := by
    change freshZeroPositionCharge W ctx + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low ≤ 75573
    have startBound := freshZeroPositionCharge_le W ctx
    have firstBound := accountDeltaGas_le old0 high
    have secondBound := accountDeltaGas_le old1 low
    omega
  let touched := out.recordTouch ctx.block.rules true ctx.recipient
  refine ⟨?_, ⟨0, ctx, state⟩, out, G', touched.machine.stateGas, touched.substate,
    touched.trail, entered, run, world, lower, upper, left, bounded, ?_⟩
  · change (delta.toBytes ++ fees.toBytes).length = 64
    simp only [List.length_append, U256.length_toBytes]
  · rw [MessageExecution.settle_ok_call f bytes out kind]
    change (Except.ok (.success bytes out.machine.gasLeft touched.machine.stateGas out.world
        touched.substate touched.trail) : Except Fault Frame.Result) = _
    rw [left, world]

theorem modifyZero_successfulCall {f : Frame} {a : Address}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (zero : U256.signextend 0xf (cw f.message.context 0xe4) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (gas : 75573 ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let slot := positionSlot base ctx.caller lo up (cw ctx 0x104)
    let liq := (sget W ctx slot).and mask128W
    let in0 := insideWord W ctx.recipient base lo up 1
    let in1 := insideWord W ctx.recipient base lo up 2
    let m := freshZeroPositionMemory ctx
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
    let bytes := delta.toBytes ++ fees.toBytes
    let charge := freshZeroPositionCharge W ctx + 52168
      + accountDeltaGas old0 high + accountDeltaGas old1 low
    liq ≠ 0 →
    (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished bytes out)))) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 66200 ∧
      out.machine.gasLeft = G' - charge ∧ charge ≤ 75573 ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - charge) meter w2 sub trail) := by
  intro ctx W base lo up slot liq in0 in1 m fees delta events high low key0 key1
    checkpoints w1 w2 old0 old1 bytes charge live fits0 fits1 guard0 guard1
  obtain ⟨length, running, out, allowance, meter, sub, trail, entered, run, effects⟩ :=
    modifyZero_successfulCallKeeps kind callee notPrecompile R F zero disabled gas live fits0 fits1 guard0 guard1
  exact ⟨length, running, out, allowance, meter, sub, trail, entered, run.nonempty, effects⟩

private theorem negativePositionPrefixCharge_le
    (W : World) (ctx : CallContext) (beforeTick lo up : U256) :
    tickFlagsCharge W ctx + 2297 + insideBranchReserve beforeTick lo up + 2365 + 24387 ≤ 144367 := by
  have headMax : tickFlagsCharge W ctx ≤ 102574 := by
    unfold tickFlagsCharge
    split <;> split <;> decide
  have insideMax : insideBranchReserve beforeTick lo up ≤ 12744 := by
    unfold insideBranchReserve
    split
    · decide
    · split <;> decide
  omega

/-- **The negative-delta position path, with the gas its branch needs**: the clears' charges and
`negativeRouteReserve` of the tick the route reads, besides the fees' `48924` and the `4609` of the
event and both postings; as `positionNegative_finishKeeps`. -/
theorem positionNegative_finishKeepsAt {s : Frame.State} {m : Memory} {G c : Nat}
    {base liq in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, 0x280, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (valid : Blanc.CL.InI 128 d.toInt)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    c + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤ G →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', RunKeeps ⟨0x173e, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
        (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 208900 ∧
      out.machine.gasLeft = G' -
        (c + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new
    principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    budget belowMath insideMath aboveMath highFits lowFits guard0 guard1
  have signed : d.toInt.bmod (2 ^ 128) = d.toInt := by
    unfold Blanc.CL.InI at valid
    exact bmod_eq_self (k := 128) (by decide) valid.1 valid.2
  have signWord : U256.signextend 0xf d = d := clear_signextend valid.1 valid.2
  have negative : d.toInt < 0 := Eq.mp (congrArg (fun x : Int => x < 0) signed) neg
  have exitPc : positionFeeExitPc d = 0x19dc := by
    simp only [positionFeeExitPc, ite_eq_left negative]
  let Joined (t : Frame.Running) : Prop := t.pc = 0x179e ∧ t.context = ctx ∧
    ∃ G', G ≤ G' ∧ G' ≤ G + 208900 ∧
      Sh finalWorld t.state
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m2 G' (c + 48924 + charge)
  have beforeJoin : Reach ⟨0x173e, ctx, s⟩ Joined := by
    refine position_fees_forward (ctx := ctx) (P := Joined) (W := W) (s := s) (m := m)
      (G := G) (c := c) (liq := liq) (in0 := in0) (in1 := in1) (slot := slot)
      (d := d) (pid := pid) (off := off) (len := len) (up := up) (lo := lo) (tp := 0x280)
      R.code R.fork R.notStatic h fits0 fits1 valid (by omega) ?_
    intro atClear G1 f0 f1 start1 rebate1 owed ready
    rw [exitPc]
    have canonical := position_checkpoint_fees_owed W ctx slot liq in0 in1 fits0 fits1
    let fee0 := feeMulDivWord (in0 - sget W ctx (slot + 1)) liq
    let fee1 := feeMulDivWord (in1 - sget W ctx (slot + 2)) liq
    have f0Eq : f0 = fee0 :=
      U256.toNat_inj f0 fee0 (Option.some.inj (owed.1.symm.trans canonical.1))
    have f1Eq : f1 = fee1 :=
      U256.toNat_inj f1 fee1 (Option.some.inj (owed.2.1.symm.trans canonical.2.1))
    have packedEq : feesDeltaWord f0 f1 = fees :=
      (congrArg (fun word : U256 => feesDeltaWord word f1) f0Eq).trans
        (congrArg (feesDeltaWord fee0) f1Eq)
    have stackEq := congrArg (fun word : U256 =>
      0x280 :: lo :: up :: d :: 0 :: amountsTail pid word off len) packedEq
    have nextReady :
        Sh checkpoints atClear (0x280 :: lo :: up :: d :: 0 :: amountsTail pid fees off len)
          m G1 (c + 48924) := ready.stack_eq stackEq
    refine principal_negative_clear_forwardAt (ctx := ctx) (P := Joined) (W := checkpoints)
      (s := atClear) (m := m) (G := G1) (c := c + 48924) (base := base) (lo := lo) (up := up)
      (d := d) (pid := pid) (fees := fees) (off := off) (len := len)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1) R nextReady paid baseWord neg loValid upValid loPrice upPrice
      (show c + 48924 + lowerCost + upperCost + 15 + negativeRouteReserve tick lo up ≤ G1 by omega)
      belowMath (fun notBelow inside => ⟨signWord, insideMath notBelow inside⟩) aboveMath ?_
    intro t G2 start2 rebate2 joined
    exact Reach.here ⟨rfl, rfl, G2, start1.trans start2, by omega, joined⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨beforeJoinRun⟩, atJoin, sameContext, G', start, rebate, ready⟩ := beforeJoin
  change pc = 0x179e at atJoin
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨paid2, keeps⟩ := clearTicks_memory_keeps (m := m) base lo up paid
  change m2.size = 864 at paid2
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have free2 := (keeps 0x40 (by decide)).trans free
  have hook2 : m2.wordAt 0x120 = m.wordAt 0x120 := keeps 0x120 (by decide)
  have other2 : ctx.caller.toU256 ≠ (m2.wordAt 0x120).and mask160W :=
    Eq.mp (congrArg (fun h : U256 => ctx.caller.toU256 ≠ h.and mask160W) hook2.symm) other
  have disabled2 : ((m2.wordAt 0x120).and mask160W).and 0x100 = 0 :=
    Eq.mp (congrArg (fun h : U256 => (h.and mask160W).and 0x100 = 0) hook2.symm) disabled
  have nonpositive2 : (m2.wordAt 0x180).toInt ≤ 0 :=
    (congrArg U256.toInt (keeps 0x180 (by decide))).le.trans nonpositive
  have routeBound : routeCharge ≤ negativeRouteReserve tick lo up :=
    negativeRouteCharge_le tick lo up pLo pUp sqrtP d
  have suffixGas : c + 48924 + charge + 4609 ≤ G' := by omega
  obtain ⟨out, suffix, world, left⟩ :=
    principalJoin_finishKeeps (ctx := ctx) (W := finalWorld) (s := state) (m := m2)
      (G := G') (c := c + 48924 + charge) (pd := principal) (pid := pid) (fees := fees)
      (off := off) (len := len) R ready paid2 free2 other2 nonpositive2 disabled2
      suffixGas highFits lowFits guard0 guard1
  exact ⟨out, G', RunKeeps.prefix beforeJoinRun suffix, world, start, rebate, left⟩

/-- The negative-delta position path returns without making a call. -/
theorem positionNegative_finishKeeps {s : Frame.State} {m : Memory} {G c : Nat}
    {base liq in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, 0x280, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (valid : Blanc.CL.InI 128 d.toInt)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (gas : c + 218798 ≤ G) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', RunKeeps ⟨0x173e, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
        (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 208900 ∧
      out.machine.gasLeft = G' -
        (c + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new
    principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
  have lowerMax : lowerCost ≤ 66461 := by
    change (if lower = 0 then 26 else 66461 : Nat) ≤ 66461
    split <;> decide
  have upperMax : upperCost ≤ 66455 := by
    change (if upper = 0 then 20 else 66455 : Nat) ≤ 66455
    split <;> decide
  have routeMax := negativeRouteReserve_le tick lo up
  exact positionNegative_finishKeepsAt R h paid free baseWord other nonpositive disabled neg valid
    loValid upValid loPrice upPrice fits0 fits1
    (show c + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤ G by
      omega)

/-- A successful negative position update runs the deployed fee checkpoints, tick
clears, principal calculation, event, both caller postings and 64-byte return. -/
theorem positionNegative_finish {s : Frame.State} {m : Memory} {G c : Nat}
    {base liq in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, 0x280, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (valid : Blanc.CL.InI 128 d.toInt)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (gas : c + 218798 ≤ G) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Nonempty (Frame.Run ⟨0x173e, ctx, s⟩
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 208900 ∧
      out.machine.gasLeft = G' -
        (c + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new
    principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    belowMath insideMath aboveMath highFits lowFits guard0 guard1
  obtain ⟨out, G', run, world, lower, upper, left⟩ :=
    positionNegative_finishKeeps (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      R h paid free baseWord other nonpositive disabled neg valid loValid upValid loPrice upPrice
      fits0 fits1 gas belowMath insideMath aboveMath highFits lowFits guard0 guard1
  exact ⟨out, G', run.nonempty, world, lower, upper, left⟩

/-- As `positionNegative_finish`, with the gas its branch needs (`positionNegative_finishKeepsAt`). -/
theorem positionNegative_finishAt {s : Frame.State} {m : Memory} {G c : Nat}
    {base liq in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, 0x280, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (valid : Blanc.CL.InI 128 d.toInt)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    c + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤ G →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Nonempty (Frame.Run ⟨0x173e, ctx, s⟩
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 208900 ∧
      out.machine.gasLeft = G' -
        (c + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new
    principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    budget belowMath insideMath aboveMath highFits lowFits guard0 guard1
  obtain ⟨out, G', run, world, lower, upper, left⟩ :=
    positionNegative_finishKeepsAt (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      R h paid free baseWord other nonpositive disabled neg valid loValid upValid loPrice upPrice
      fits0 fits1 budget belowMath insideMath aboveMath highFits lowFits guard0 guard1
  exact ⟨out, G', run.nonempty, world, lower, upper, left⟩

private theorem modifyPrefix_sstoreTransient (W : World) (recipient : Address) (key value : U256) :
    (sstoreWorld W recipient key value).transientStorage = W.transientStorage := rfl

private theorem modifyPrefix_conditionalTransient (keep : Prop) [Decidable keep]
    (W updated : World) (same : updated.transientStorage = W.transientStorage) :
    (if keep then W else updated).transientStorage = W.transientStorage := by
  by_cases h : keep
  · exact congrArg World.transientStorage (ite_eq_left h)
  · exact (congrArg World.transientStorage (ite_eq_right h)).trans same

private theorem modifyPrefix_tickWordsTransient (W : World) (ctx : CallContext) :
    (worldTicks W ctx).transientStorage = W.transientStorage := by
  unfold worldTicks
  exact (modifyPrefix_sstoreTransient (worldLower W ctx) ctx.recipient _ _).trans
    (by rfl : (worldLower W ctx).transientStorage = W.transientStorage)

private theorem modifyPrefix_flipTransient
    (W : World) (ctx : CallContext) (base tick spacing : U256) :
    (flipTickWorld W ctx base tick spacing).transientStorage = W.transientStorage := by
  unfold flipTickWorld
  exact modifyPrefix_sstoreTransient W ctx.recipient _ _

private theorem modifyPrefix_tickFlagsTransient (W : World) (ctx : CallContext) :
    (tickFlagsWorld W ctx).transientStorage = W.transientStorage := by
  let base := poolSlot ctx + 5
  let spacing := U256.signextend 2 (U256.signextend 2 (cw ctx 0x64))
  let initial := worldTicks W ctx
  let lower := if U256.eqCheck (lowerSame W ctx) 0 = 0 then initial
    else flipTickWorld initial ctx base (U256.signextend 2 (cw ctx 0xa4)) spacing
  change (if U256.eqCheck (upperSame W ctx) 0 = 0 then lower
    else flipTickWorld lower ctx base (U256.signextend 2 (cw ctx 0xc4)) spacing).transientStorage =
      W.transientStorage
  have lowerKeeps : lower.transientStorage = initial.transientStorage :=
    modifyPrefix_conditionalTransient _ initial _
      (modifyPrefix_flipTransient initial ctx base (U256.signextend 2 (cw ctx 0xa4)) spacing)
  have upperKeeps : (if U256.eqCheck (upperSame W ctx) 0 = 0 then lower
      else flipTickWorld lower ctx base (U256.signextend 2 (cw ctx 0xc4)) spacing).transientStorage =
      lower.transientStorage :=
    modifyPrefix_conditionalTransient _ lower _
      (modifyPrefix_flipTransient lower ctx base (U256.signextend 2 (cw ctx 0xc4)) spacing)
  exact upperKeeps.trans (lowerKeeps.trans (modifyPrefix_tickWordsTransient W ctx))

private theorem modifyPrefix_checkpointsTransient
    (W : World) (recipient : Address) (key growth0 growth1 : U256) :
    (positionCheckpointWorld W recipient key growth0 growth1).transientStorage =
      W.transientStorage := by
  unfold positionCheckpointWorld
  exact (modifyPrefix_sstoreTransient (sstoreWorld W recipient (key + 1) growth0)
    recipient (key + 2) growth1).trans
      (modifyPrefix_sstoreTransient W recipient (key + 1) growth0)

private theorem modifyPrefix_clearTransient (W : World) (recipient : Address) (key : U256) :
    (clearTickWorld W recipient key).transientStorage = W.transientStorage := by
  unfold clearTickWorld
  exact (modifyPrefix_sstoreTransient
    (sstoreWorld (sstoreWorld W recipient key 0) recipient (key + 1) 0)
    recipient (key + 2) 0).trans
      ((modifyPrefix_sstoreTransient (sstoreWorld W recipient key 0) recipient (key + 1) 0).trans
        (modifyPrefix_sstoreTransient W recipient key 0))

private theorem modifyPrefix_activeTransient (W : World) (recipient : Address)
    (tick lo up key value : U256) :
    (if tick.toInt < lo.toInt then W else if tick.toInt < up.toInt then
      sstoreWorld W recipient key value else W).transientStorage = W.transientStorage := by
  have inside : (if tick.toInt < up.toInt then sstoreWorld W recipient key value
      else W).transientStorage = W.transientStorage := by
    by_cases h : tick.toInt < up.toInt
    · exact (congrArg World.transientStorage (ite_eq_left h)).trans
        (modifyPrefix_sstoreTransient W recipient key value)
    · exact congrArg World.transientStorage (ite_eq_right h)
  exact modifyPrefix_conditionalTransient _ W _ inside

/-- Every world update before the negative modification's account-delta postings
preserves transient storage, regardless of the tick-clear flags and principal route. -/
theorem modifyNegative_storagePrefix_transientStorage (W : World) (ctx : CallContext)
    (slot packed growth0 growth1 base lo up lower upper tick liquidityKey liquidityWord : U256) :
    let tickWorld := tickFlagsWorld W ctx
    let written := sstoreWorld tickWorld ctx.recipient slot packed
    let checkpoints := positionCheckpointWorld written ctx.recipient slot growth0 growth1
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then sstoreWorld W2 ctx.recipient liquidityKey liquidityWord else W2
    finalWorld.transientStorage = W.transientStorage := by
  intro tickWorld written checkpoints W1 W2 finalWorld
  have packedSame : written.transientStorage = tickWorld.transientStorage :=
    modifyPrefix_sstoreTransient tickWorld ctx.recipient slot packed
  have checkpointSame : checkpoints.transientStorage = written.transientStorage :=
    modifyPrefix_checkpointsTransient written ctx.recipient slot growth0 growth1
  have lowerKeeps : W1.transientStorage = checkpoints.transientStorage :=
    modifyPrefix_conditionalTransient (lower = 0) checkpoints _
      (modifyPrefix_clearTransient checkpoints ctx.recipient (tickSlot base lo))
  have upperKeeps : W2.transientStorage = W1.transientStorage :=
    modifyPrefix_conditionalTransient (upper = 0) W1 _
      (modifyPrefix_clearTransient W1 ctx.recipient (tickSlot base up))
  have activeSame : finalWorld.transientStorage = W2.transientStorage :=
    modifyPrefix_activeTransient W2 ctx.recipient tick lo up liquidityKey liquidityWord
  calc
    finalWorld.transientStorage = W2.transientStorage := activeSame
    _ = W1.transientStorage := upperKeeps
    _ = checkpoints.transientStorage := lowerKeeps
    _ = written.transientStorage := checkpointSame
    _ = tickWorld.transientStorage := packedSame
    _ = W.transientStorage := modifyPrefix_tickFlagsTransient W ctx

/-- Select the nonzero receipt of a conditional position-fee walk while its
stack, memory, write and charging functions are abstract. -/
private theorem positionFees_nonzero_of_walk
    {ctx : CallContext} {s : Frame.State} {G : Nat} {P : Frame.Running → Prop}
    {d delta : U256} {W tickWorld : World} {initialMemory tickMemory : Memory} {head : Nat}
    (live fits : World → Prop) (store : World → World) (stack : World → List U256)
    (load : Memory → Memory) (charge : World → Nat → Nat → Nat)
    (walk :
      let entryWorld := if delta = 0 then W else tickWorld
      let entryMemory := if delta = 0 then initialMemory else tickMemory
      let headCharge := if delta = 0 then 4523 else head
      (d = 0 → live entryWorld) → (d ≠ 0 → fits entryWorld) →
      (if d = 0 then 22013 else 144367) ≤ G →
      (∀ t G', G ≤ G' → G' ≤ G + 114400 + (if d = 0 then 0 else 24100) →
        Sh (if d = 0 then entryWorld else store entryWorld) t
          (stack entryWorld) (load entryMemory) G'
          (charge entryWorld headCharge (if d = 0 then 84 else 24387)) →
        Reach ⟨0x173e, ctx, t⟩ P) →
      Reach ⟨0, ctx, s⟩ P)
    (nonzero : d ≠ 0) (deltaNonzero : delta ≠ 0) (gas : 144367 ≤ G)
    (fit : fits tickWorld)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 138500 →
      Sh (store tickWorld) t (stack tickWorld) (load tickMemory) G' (charge tickWorld head 24387) →
      Reach ⟨0x173e, ctx, t⟩ P) : Reach ⟨0, ctx, s⟩ P := by
  let We := if delta = 0 then W else tickWorld
  let Me := if delta = 0 then initialMemory else tickMemory
  let Ce := if delta = 0 then 4523 else head
  have eqW : We = tickWorld := ite_eq_right deltaNonzero
  have eqM : Me = tickMemory := ite_eq_right deltaNonzero
  have eqC : Ce = head := ite_eq_right deltaNonzero
  have entryGas : (if d = 0 then 22013 else 144367) ≤ G :=
    Eq.mp (congrArg (fun n : Nat => n ≤ G)
      (show (if d = 0 then 22013 else 144367) = 144367 from ite_eq_right nonzero).symm) gas
  have entryFit : fits We := Eq.mp (congrArg fits eqW.symm) fit
  have writeEq : (if d = 0 then We else store We) = store tickWorld :=
    (ite_eq_right nonzero).trans (congrArg store eqW)
  have feeCharge : (if d = 0 then 84 else 24387 : Nat) = 24387 := ite_eq_right nonzero
  have chargeEq : charge We Ce (if d = 0 then 84 else 24387) = charge tickWorld head 24387 :=
    calc
      charge We Ce (if d = 0 then 84 else 24387) = charge We Ce 24387 :=
        congrArg (charge We Ce) feeCharge
      _ = charge We head 24387 := congrArg (fun n => charge We n 24387) eqC
      _ = charge tickWorld head 24387 := congrArg (fun w => charge w head 24387) eqW
  have rebateEq : G + 114400 + (if d = 0 then 0 else 24100) = G + 138500 :=
    (congrArg (fun n : Nat => G + 114400 + n) (ite_eq_right nonzero)).trans
      (Nat.add_assoc G 114400 24100)
  refine walk (fun h => absurd h nonzero) (fun _ => entryFit) entryGas ?_
  intro t G' start rebate raw
  exact k t G' start (Eq.mp (congrArg (fun n : Nat => G' ≤ n) rebateEq) rebate)
    ⟨raw.stack.trans (congrArg stack eqW), raw.memory.trans (congrArg load eqM),
      raw.gas.trans (congrArg (fun n : Nat => G' - n) chargeEq),
      Eq.mp (congrArg (fun n : Nat => n ≤ G') chargeEq) raw.le, raw.world.trans writeEq⟩

/-- Reach the negative position-fee entry in the actual world after its liquidity store. -/
theorem freshNegative_toFees {s : Frame.State} {G : Nat} {P : Frame.Running → Prop}
    (R : Req ctx) (F : Facts W ctx) (initial : Sh W s [] Memory.empty G 0)
    (negative : (U256.signextend 0xf (cw ctx 0xe4)).toInt < 0)
    (ticks : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (gas : 144367 ≤ G) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let result := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 138500 → spent ≤ 144367 →
      Sh written t (positionFeeStack old slot up d (poolId ctx) 0x280 0x164 0 in0 lo in1)
        result G' spent → Reach ⟨0x173e, ctx, t⟩ P) →
    Reach ⟨0, ctx, s⟩ P := by
  intro d base lo up salt slot tickWorld tickMemory old in0 in1 scratch result written spent positionFit k
  let delta := U256.signextend 0xf d
  let head := tickFlagsCharge W ctx
  let live (w : World) := (sget w ctx slot).and mask128W ≠ 0
  let fits (w : World) := positionLiquiditySum (sget w ctx slot) d >>> (128 : Nat) = 0
  let store (w : World) := sstoreWorld w ctx.recipient slot
    (positionLiquidityStoreWord (sget w ctx slot) (positionLiquiditySum (sget w ctx slot) d))
  let stack (w : World) := positionFeeStack (sget w ctx slot) slot up d (poolId ctx) 0x280 0x164 0
    (insideWord w ctx.recipient base lo up 1) lo (insideWord w ctx.recipient base lo up 2)
  let load (m : Memory) := positionLoadMemory
    (positionKeyMemory (insideScratch (insideScratch m base lo) base up) ctx.caller lo up salt)
    (positionKey ctx.caller lo up salt) base
  let charge (w : World) (beforeFees update : Nat) := beforeFees + 2297 +
    insideBranchReserve (insideCurrentTick w ctx base) lo up + 2365 + update
  have nonzero : d ≠ 0 := by
    change d.toInt < 0 at negative
    intro h
    rw [h, show (0 : U256).toInt = 0 by decide] at negative
    exact (Int.lt_irrefl 0) negative
  have deltaEq : delta = d := signextend_15_idem (cw ctx 0xe4)
  have deltaNonzero : delta ≠ 0 := fun h => nonzero (deltaEq.symm.trans h)
  have spentBound : spent ≤ 144367 :=
    negativePositionPrefixCharge_le W ctx (insideCurrentTick tickWorld ctx base) lo up
  have conditionalWalk :
      let entryWorld := if delta = 0 then W else tickWorld
      let entryMemory := if delta = 0 then mm27 ctx else tickMemory
      let headCharge := if delta = 0 then 4523 else head
      (d = 0 → live entryWorld) → (d ≠ 0 → fits entryWorld) →
      (if d = 0 then 22013 else 144367) ≤ G →
      (∀ t G', G ≤ G' → G' ≤ G + 114400 + (if d = 0 then 0 else 24100) →
        Sh (if d = 0 then entryWorld else store entryWorld) t
          (stack entryWorld) (load entryMemory) G'
          (charge entryWorld headCharge (if d = 0 then 84 else 24387)) →
        Reach ⟨0x173e, ctx, t⟩ P) →
      Reach ⟨0, ctx, s⟩ P :=
    to_position_fees (ctx := ctx) (W := W) (P := P) (s := s) (G := G)
      R F initial (fun _ => ticks) lowerAligned upperAligned
  exact positionFees_nonzero_of_walk (ctx := ctx) (s := s) (G := G) (P := P)
    (d := d) (delta := delta) (W := W) (tickWorld := tickWorld) (initialMemory := mm27 ctx)
    (tickMemory := tickMemory) (head := head) live fits store stack load charge conditionalWalk
    nonzero deltaNonzero gas positionFit
    (fun t G' start rebate ready => k t G' start rebate spentBound ready)

/-- The negative modification result, with the fee-entry operands symbolic. -/
private def NegativeModifyRawAt
    (W : World) (ctx : CallContext) (m : Memory) (start : Frame.Running) (G c : Nat)
    (base liq in0 in1 slot d lo up pLo pUp a0 a1 : U256) : Prop :=
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Nonempty (Frame.Run start
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 347400 ∧
      out.machine.gasLeft = G' -
        (c + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low)

private def NegativeModifyRawAtWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (W : World) (ctx : CallContext) (m : Memory) (start : Frame.Running) (G c : Nat)
    (base liq in0 in1 slot d lo up pLo pUp a0 a1 : U256) : Prop :=
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    c + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤ G →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Witness start (.ok (.finished (delta.toBytes ++ fees.toBytes) out)) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 347400 ∧
      out.machine.gasLeft = G' -
        (c + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low)

/-- Join an actual prefix to the negative local suffix with symbolic fee inputs. -/
private theorem positionNegative_prependWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    {start : Frame.Running} {state : Frame.State} {m : Memory} {G G1 c : Nat}
    {base old in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (prepend : ∀ {e}, RunKeeps ⟨0x173e, ctx, state⟩ e
      (Blanc.Chain.CallView.CallsAre · []) → Witness start e)
    (atFees : Sh W state (positionFeeStack old slot up d pid 0x280 off len in0 lo in1) m G1 c)
    (lowerGas : G ≤ G1) (upperGas : G1 ≤ G + 138500)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (negative : d.toInt < 0) (signed : U256.signextend 0xf d = d) :
    NegativeModifyRawAtWith Witness W ctx m start G c base (old.and mask128W) in0 in1 slot d lo up pLo pUp a0 a1 := by
  unfold NegativeModifyRawAtWith
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key current
    new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    budget loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits guard0 guard1
  have signedInt : d.toInt.bmod (2 ^ 128) = d.toInt :=
    (toInt_sx15 d).symm.trans (congrArg U256.toInt signed)
  have bmodWidth : Blanc.CL.InI 128 (d.toInt.bmod (2 ^ 128)) := by
    change -2 ^ 127 ≤ d.toInt.bmod (2 ^ 128) ∧ d.toInt.bmod (2 ^ 128) < 2 ^ 127
    have left : -(((2 ^ 128 : Nat) : Int) / 2) ≤ d.toInt.bmod (2 ^ 128) :=
      Int.le_bmod (x := d.toInt) (m := 2 ^ 128) (by decide)
    have boundary : -(((2 ^ 128 : Nat) : Int) / 2) = (-2 ^ 127 : Int) := by decide
    exact ⟨Eq.mp (congrArg (fun n : Int => n ≤ d.toInt.bmod (2 ^ 128)) boundary) left,
      (Int.bmod_lt (x := d.toInt) (m := 2 ^ 128) (by decide)).trans_eq (by decide)⟩
  have valid : Blanc.CL.InI 128 d.toInt :=
    Eq.mp (congrArg (Blanc.CL.InI 128) signedInt) bmodWidth
  have neg : d.toInt.bmod (2 ^ 128) < 0 :=
    Eq.mp (congrArg (fun n : Int => n < 0) signedInt.symm) negative
  obtain ⟨out, G2, afterFees, world, lower2, upper2, left⟩ :=
    positionNegative_finishKeepsAt (ctx := ctx) (W := W) (s := state) (m := m) (G := G1)
      (c := c) (base := base) (liq := old.and mask128W) (in0 := in0) (in1 := in1)
      (slot := slot) (d := d) (pid := pid) (off := off) (len := len) (up := up) (lo := lo)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      R atFees paid free baseWord other nonpositive disabled neg valid loValid upValid
      loPrice upPrice fits0 fits1 (budget.trans lowerGas) belowMath insideMath aboveMath highFits lowFits guard0 guard1
  have rebate : G2 ≤ G + 347400 := calc
    G2 ≤ G1 + 208900 := upper2
    _ ≤ (G + 138500) + 208900 := Nat.add_le_add_right upperGas 208900
    _ = G + 347400 := Nat.add_assoc G 138500 208900
  exact ⟨out, G2, prepend afterFees, world, lowerGas.trans lower2, rebate, left⟩

/- Keep NegativeModifyRawAt and positionNegative_prepend from
negative-raw-symbolic-prepend.lean. Replace only its final concrete theorem
with the following observer and wrapper. The prefix callback matches
negative-fee-prefix-reuse-finish.lean. -/

private theorem freshNegative_returnMemory (F : Facts W ctx)
    (negative : (U256.signextend 0xf (cw ctx 0xe4)).toInt < 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) :
    let m := positionFeeEntryMemory ctx (tickFlagsMemory W ctx)
    m.size = 864 ∧ m.wordAt 0x40 = 0x300 ∧ m.wordAt 0x80 = poolSlot ctx ∧
      ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W ∧
      (m.wordAt 0x180).toInt ≤ 0 ∧ ((m.wordAt 0x120).and mask160W).and 0x100 = 0 := by
  intro m
  let entry := match (true : Bool) with
    | false => mm27 ctx
    | true => tickFlagsMemory W ctx
  have selected : entry = tickFlagsMemory W ctx := rfl
  have observedMemory : positionFeeEntryMemory ctx entry = m :=
    congrArg (positionFeeEntryMemory ctx) selected
  let observations := positionFeeMemory_facts W ctx true
  have paid : m.size = 864 :=
    Eq.mp (congrArg (fun memory : Memory => memory.size = 864) observedMemory) observations.1
  have free : m.wordAt 0x40 = 0x300 :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x40 = 0x300) observedMemory) observations.2.1
  have baseWord : m.wordAt 0x80 = poolSlot ctx :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x80 = poolSlot ctx) observedMemory)
      observations.2.2.1
  have hook : m.wordAt 0x120 = cw ctx 0x84 :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x120 = cw ctx 0x84) observedMemory)
      observations.2.2.2.1
  have delta : m.wordAt 0x180 = cw ctx 0xe4 :=
    Eq.mp (congrArg (fun memory : Memory => memory.wordAt 0x180 = cw ctx 0xe4) observedMemory)
      observations.2.2.2.2.1
  have rawSign : cw ctx 0xe4 = U256.signextend 0xf (cw ctx 0xe4) :=
    (Blanc.Lift.WordBits.U256.sub_eq_zero_iff'.mp F.deltaWidth).symm
  have other : ctx.caller.toU256 ≠ (cw ctx 0x84).and mask160W :=
    fun eq => F.callerNotHook (Blanc.Lift.WordBits.U256.sub_eq_zero_iff'.mpr eq)
  refine ⟨paid, free, baseWord, ?_, ?_, ?_⟩
  · exact Eq.mp (congrArg (fun word : U256 => ctx.caller.toU256 ≠ word.and mask160W) hook.symm) other
  · exact (congrArg U256.toInt (delta.trans rawSign)).le.trans negative.le
  · exact Eq.mp (congrArg (fun word : U256 => (word.and mask160W).and 0x100 = 0) hook.symm) disabled

/-- A fresh negative modification returns the two deployed ABI words from its
actual post-position-store fee entry. -/
private theorem modifyNegative_fresh_finishWith (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (retain : ∀ {r e}, RunKeeps r e (Blanc.Chain.CallView.CallsAre · []) → Witness r e) {s : Frame.State} {G : Nat} {pLo pUp a0 a1 : U256}
    (R : Req ctx) (F : Facts W ctx) (initial : Sh W s [] Memory.empty G 0)
    (negative : (U256.signextend 0xf (cw ctx 0xe4)).toInt < 0)
    (ticks : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) (gas : 144367 ≤ G) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let m := positionFeeEntryMemory ctx tickMemory
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    NegativeModifyRawAtWith Witness written ctx m ⟨0, ctx, s⟩ G spent base (old.and mask128W)
      in0 in1 slot d lo up pLo pUp a0 a1 := by
  intro d base lo up salt slot tickWorld tickMemory old in0 in1 entryMemory written spent pid off len positionFits
  let Cut (memory : Memory) (r : Frame.Running) : Prop := r.pc = 0x173e ∧ r.context = ctx ∧
    ∃ G1, G ≤ G1 ∧ G1 ≤ G + 138500 ∧ spent ≤ 144367 ∧
      Sh written r.state (positionFeeStack old slot up d pid 0x280 off len in0 lo in1) memory G1 spent
  let WalksToFees (memory : Memory) : Prop := Reach ⟨0, ctx, s⟩ (Cut memory)
  let MemoryReady (memory : Memory) : Prop :=
    memory.size = 864 ∧ memory.wordAt 0x40 = 0x300 ∧ memory.wordAt 0x80 = base ∧
      ctx.caller.toU256 ≠ (memory.wordAt 0x120).and mask160W ∧
      (memory.wordAt 0x180).toInt ≤ 0 ∧ ((memory.wordAt 0x120).and mask160W).and 0x100 = 0
  have cutMemory :
      positionLoadMemory
        (positionKeyMemory (insideScratch (insideScratch tickMemory base lo) base up)
          ctx.caller lo up salt)
        (positionKey ctx.caller lo up salt) base =
        positionFeeEntryMemory ctx (tickFlagsMemory W ctx) := rfl
  have concreteWalk : WalksToFees (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)) := by
    refine freshNegative_toFees (ctx := ctx) (W := W)
      (P := Cut (positionFeeEntryMemory ctx (tickFlagsMemory W ctx))) (s := s) (G := G)
      R F initial negative ticks lowerAligned upperAligned
      gas positionFits ?_
    intro t G1 lower upper bound ready
    exact Reach.here ⟨rfl, rfl, G1, lower, upper, bound, ready.mem_eq cutMemory⟩
  have concreteMemory : MemoryReady (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)) :=
    freshNegative_returnMemory F negative disabled
  change NegativeModifyRawAtWith Witness written ctx (positionFeeEntryMemory ctx (tickFlagsMemory W ctx))
    ⟨0, ctx, s⟩ G spent base (old.and mask128W) in0 in1 slot d lo up pLo pUp a0 a1
  generalize chosenMemory : positionFeeEntryMemory ctx (tickFlagsMemory W ctx) = m
  have beforeFees : WalksToFees m := Eq.mp (congrArg WalksToFees chosenMemory) concreteWalk
  have observed : MemoryReady m := Eq.mp (congrArg MemoryReady chosenMemory) concreteMemory
  obtain ⟨⟨pc, actual, state⟩, ⟨beforeFeesRun⟩, atFees, sameContext, G1, start1, rebate1, bound, ready⟩ :=
    beforeFees
  change pc = 0x173e at atFees
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨paid, free, baseWord, other, nonpositive, offFlag⟩ := observed
  have negativeWord : d.toInt < 0 := negative
  have sign : U256.signextend 0xf d = d := signextend_15_idem (cw ctx 0xe4)
  exact positionNegative_prependWith Witness (ctx := ctx) (W := written) (start := ⟨0, ctx, s⟩)
    (state := state) (m := m) (G := G) (G1 := G1) (c := spent)
    (base := base) (old := old) (in0 := in0) (in1 := in1) (slot := slot) (d := d)
    (pid := pid) (off := off) (len := len) (up := up) (lo := lo)
    (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
    R (fun h => retain (RunKeeps.prefix beforeFeesRun h)) ready start1 rebate1 paid free baseWord other nonpositive offFlag
    negativeWord sign

/-- **The fresh negative modification, with the gas its branch needs**: as
`modifyNegative_fresh_finish`, for a walk given the prefix's costliest `144367`; the budget its
branch needs is the first premise of the result. -/
theorem modifyNegative_fresh_finishAt {s : Frame.State} {G : Nat} {pLo pUp a0 a1 : U256}
    (R : Req ctx) (F : Facts W ctx) (initial : Sh W s [] Memory.empty G 0)
    (negative : (U256.signextend 0xf (cw ctx 0xe4)).toInt < 0)
    (ticks : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) (gas : 144367 ≤ G) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let m := positionFeeEntryMemory ctx tickMemory
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    NegativeModifyRawAtWith (fun r e => Nonempty (Frame.Run r (.exit e))) written ctx m ⟨0, ctx, s⟩ G spent base (old.and mask128W)
      in0 in1 slot d lo up pLo pUp a0 a1 := by
  intro d base lo up salt slot tickWorld tickMemory old in0 in1 m written spent pid off len positionFits
  exact modifyNegative_fresh_finishWith (fun r e => Nonempty (Frame.Run r (.exit e)))
    (fun h => h.nonempty) (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
    R F initial negative ticks lowerAligned upperAligned disabled gas positionFits

theorem modifyNegative_fresh_finish {s : Frame.State} {G : Nat} {pLo pUp a0 a1 : U256}
    (R : Req ctx) (F : Facts W ctx) (initial : Sh W s [] Memory.empty G 0)
    (negative : (U256.signextend 0xf (cw ctx 0xe4)).toInt < 0)
    (ticks : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) (gas : 363165 ≤ G) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let m := positionFeeEntryMemory ctx tickMemory
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    NegativeModifyRawAt written ctx m ⟨0, ctx, s⟩ G spent base (old.and mask128W)
      in0 in1 slot d lo up pLo pUp a0 a1 := by
  intro d base lo up salt slot tickWorld tickMemory old in0 in1 m written spent pid off len positionFits
  have raw := modifyNegative_fresh_finishWith (fun r e => Nonempty (Frame.Run r (.exit e)))
    (fun h => h.nonempty) (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
    R F initial negative ticks lowerAligned upperAligned disabled
    ((show 144367 ≤ 363165 by decide).trans gas) positionFits
  unfold NegativeModifyRawAtWith at raw
  unfold NegativeModifyRawAt
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key current
    new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
  have spentMax : spent ≤ 144367 :=
    negativePositionPrefixCharge_le W ctx (insideCurrentTick tickWorld ctx base) lo up
  have lowerMax : lowerCost ≤ 66461 := by
    change (if lower = 0 then 26 else 66461 : Nat) ≤ 66461
    split <;> decide
  have upperMax : upperCost ≤ 66455 := by
    change (if upper = 0 then 20 else 66455 : Nat) ≤ 66455
    split <;> decide
  have routeMax := negativeRouteReserve_le tick lo up
  exact raw (show spent + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) +
    4609 ≤ G by omega)

/-- **The negative modification as a call, with the gas its branch needs.** As
`modifyNegative_successfulCallKeeps`, for a call given at least `M` gas, where `M` covers the
prefix's costliest `144367` and the branch's charges (the prefix's actual `spent`, the fees'
`48924`, the clears' charges, `negativeRouteReserve` of the tick the route reads, and the `4609` of
the event and both postings); the call's whole charge is then at most `M`. -/
theorem modifyNegative_successfulCallKeepsAt {f : Frame} {a : Address} {pLo pUp a0 a1 : U256}
    {M : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (negative : (U256.signextend 0xf (cw f.message.context 0xe4)).toInt < 0)
    (ticks : TickFacts f.checkpoint.world f.message.context)
    (lowerAligned : U256.eqCheck (lowerSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (prefixGas : 144367 ≤ M) (gas : M ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let liq := old.and mask128W
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let m := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget written ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget written ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let current := sget W2 ctx key
    let new := positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low
    let bytes : Bytes := delta.toBytes ++ fees.toBytes
    spent + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤ M →
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 347400 ∧
      out.machine.gasLeft = G' - finalCharge ∧ finalCharge ≤ M ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - finalCharge) meter w2 sub trail) := by
  intro ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    pid off len fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge bytes budget positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath
    aboveMath highFits lowFits guard0 guard1
  obtain ⟨⟨pc, context, state⟩, entered, atEntry, sameContext, initial⟩ :=
    enter_call_fresh kind R.noValue callee notPrecompile
  change pc = 0 at atEntry
  change context = ctx at sameContext
  subst pc
  subst context
  let RawAt (memory : Memory) : Prop :=
    NegativeModifyRawAtWith (fun r e => RunKeeps r e (Blanc.Chain.CallView.CallsAre · [])) written ctx memory ⟨0, ctx, state⟩ f.message.gas spent
      base liq in0 in1 slot d lo up pLo pUp a0 a1
  have raw : RawAt (positionFeeEntryMemory ctx tickMemory) :=
    modifyNegative_fresh_finishWith (fun r e => RunKeeps r e (Blanc.Chain.CallView.CallsAre · [])) (fun h => h)
      (ctx := ctx) (W := W) (s := state) (G := f.message.gas)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      R F initial negative ticks lowerAligned upperAligned disabled (prefixGas.trans gas) positionFits
  have sameMemory : positionFeeEntryMemory ctx tickMemory = m := rfl
  have rawHere : RawAt m := Eq.mp (congrArg RawAt sameMemory) raw
  obtain ⟨out, G', run, world, lowerGas, upperGas, left⟩ :=
    rawHere (budget.trans gas) loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath
      highFits lowFits guard0 guard1
  change RunKeeps ⟨0, ctx, state⟩ (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) at run
  change out.world = w2 at world
  change out.machine.gasLeft = G' - finalCharge at left
  have routeBound : routeCharge ≤ negativeRouteReserve tick lo up :=
    negativeRouteCharge_le tick lo up pLo pUp sqrtP d
  have firstMax := accountDeltaGas_le old0 high
  have secondMax := accountDeltaGas_le old1 low
  have bounded : finalCharge ≤ M := by
    change spent + 48924 + (lowerCost + upperCost + 15 + routeCharge) + 3217 +
      accountDeltaGas old0 high + accountDeltaGas old1 low ≤ M
    omega
  let touched := out.recordTouch ctx.block.rules true ctx.recipient
  refine ⟨?_, ⟨0, ctx, state⟩, out, G', touched.machine.stateGas, touched.substate,
    touched.trail, entered, run, world, lowerGas, upperGas, left, bounded, ?_⟩
  · change (delta.toBytes ++ fees.toBytes).length = 64
    simp only [List.length_append, U256.length_toBytes]
  · have settled := MessageExecution.settle_ok_call f bytes out kind
    change settle f (.finished bytes out) =
      .ok (.success bytes out.machine.gasLeft touched.machine.stateGas out.world
        touched.substate touched.trail) at settled
    calc
      settle f (.finished bytes out) =
          .ok (.success bytes out.machine.gasLeft touched.machine.stateGas out.world
            touched.substate touched.trail) := settled
      _ = .ok (.success bytes (G' - finalCharge) touched.machine.stateGas out.world
            touched.substate touched.trail) :=
        congrArg (fun gasLeft : Nat => (Except.ok (.success bytes gasLeft touched.machine.stateGas
          out.world touched.substate touched.trail) : Except Fault Frame.Result)) left
      _ = .ok (.success bytes (G' - finalCharge) touched.machine.stateGas w2
            touched.substate touched.trail) :=
        congrArg (fun after : World => (Except.ok (.success bytes (G' - finalCharge)
          touched.machine.stateGas after touched.substate touched.trail) : Except Fault Frame.Result)) world

/-- The supplied non-precompile call child enters, executes a negative modification,
and settles with its actual two ABI words, sequential posting world, and remaining gas. -/
theorem modifyNegative_successfulCallKeeps {f : Frame} {a : Address} {pLo pUp a0 a1 : U256}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (negative : (U256.signextend 0xf (cw f.message.context 0xe4)).toInt < 0)
    (ticks : TickFacts f.checkpoint.world f.message.context)
    (lowerAligned : U256.eqCheck (lowerSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (gas : 363165 ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let liq := old.and mask128W
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let m := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget written ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget written ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let current := sget W2 ctx key
    let new := positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low
    let bytes : Bytes := delta.toBytes ++ fees.toBytes
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 347400 ∧
      out.machine.gasLeft = G' - finalCharge ∧ finalCharge ≤ 363165 ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - finalCharge) meter w2 sub trail) := by
  intro ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    pid off len fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge bytes
  have spentMax : spent ≤ 144367 :=
    negativePositionPrefixCharge_le W ctx (insideCurrentTick tickWorld ctx base) lo up
  have lowerMax : lowerCost ≤ 66461 := by
    change (if lower = 0 then 26 else 66461 : Nat) ≤ 66461
    split <;> decide
  have upperMax : upperCost ≤ 66455 := by
    change (if upper = 0 then 20 else 66455 : Nat) ≤ 66455
    split <;> decide
  have routeMax := negativeRouteReserve_le tick lo up
  exact modifyNegative_successfulCallKeepsAt kind callee notPrecompile R F negative ticks
    lowerAligned upperAligned disabled (show 144367 ≤ 363165 by decide) gas
    (show spent + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤
      363165 by omega)

theorem modifyNegative_successfulCall {f : Frame} {a : Address} {pLo pUp a0 a1 : U256}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (negative : (U256.signextend 0xf (cw f.message.context 0xe4)).toInt < 0)
    (ticks : TickFacts f.checkpoint.world f.message.context)
    (lowerAligned : U256.eqCheck (lowerSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (gas : 363165 ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let liq := old.and mask128W
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let m := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget written ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget written ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let current := sget W2 ctx key
    let new := positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low
    let bytes : Bytes := delta.toBytes ++ fees.toBytes
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished bytes out)))) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 347400 ∧
      out.machine.gasLeft = G' - finalCharge ∧ finalCharge ≤ 363165 ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - finalCharge) meter w2 sub trail) := by
  intro ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    pid off len fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge bytes positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath
    aboveMath highFits lowFits guard0 guard1
  obtain ⟨length, running, out, allowance, meter, sub, trail, entered, run, effects⟩ :=
    modifyNegative_successfulCallKeeps (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      kind callee notPrecompile R F negative ticks lowerAligned upperAligned disabled gas
      positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath
      highFits lowFits guard0 guard1
  exact ⟨length, running, out, allowance, meter, sub, trail, entered, run.nonempty, effects⟩

/-- As `modifyNegative_successfulCall`, with the gas its branch needs
(`modifyNegative_successfulCallKeepsAt`). -/
theorem modifyNegative_successfulCallAt {f : Frame} {a : Address} {pLo pUp a0 a1 : U256}
    {M : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (negative : (U256.signextend 0xf (cw f.message.context 0xe4)).toInt < 0)
    (ticks : TickFacts f.checkpoint.world f.message.context)
    (lowerAligned : U256.eqCheck (lowerSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (prefixGas : 144367 ≤ M) (gas : M ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let liq := old.and mask128W
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let m := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsCharge W ctx + 2297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget written ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget written ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let current := sget W2 ctx key
    let new := positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 48924 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low
    let bytes : Bytes := delta.toBytes ++ fees.toBytes
    spent + 48924 + (lowerCost + upperCost + 15 + negativeRouteReserve tick lo up) + 4609 ≤ M →
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished bytes out)))) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 347400 ∧
      out.machine.gasLeft = G' - finalCharge ∧ finalCharge ≤ M ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - finalCharge) meter w2 sub trail) := by
  intro ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    pid off len fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge bytes budget positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath
    aboveMath highFits lowFits guard0 guard1
  obtain ⟨length, running, out, allowance, meter, sub, trail, entered, run, effects⟩ :=
    modifyNegative_successfulCallKeepsAt (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      kind callee notPrecompile R F negative ticks lowerAligned upperAligned disabled prefixGas gas budget
      positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath
      highFits lowFits guard0 guard1
  exact ⟨length, running, out, allowance, meter, sub, trail, entered, run.nonempty, effects⟩


/-! ### The removal, priced by what the walk knows

The negative-delta chain composed from the priced stretches: the prefix (`to_position_fees_priced`)
hands on the warmth of the pool's first word, which is carried across the fees owed
(`position_fees_forward_priced`) and the clears (`clearTicks_walkPriced`) into the route's read of
it (`principal_negative_clear_forwardAtPriced`). Its charge by branch is `modifyChargePriced`
(`GasPricedCharges.lean`). -/

/-- **The negative-delta position path, priced**: as `positionNegative_finishKeepsAt`, with the
pool's first word warm where the fees start; the fees' `44724`, the clears' priced charges and
`negativeRouteReservePriced` of the tick the route reads. -/
theorem positionNegative_finishKeepsAtPriced {s : Frame.State} {m : Memory} {G c : Nat}
    {base liq in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, 0x280, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ s.accessedStorageKeys)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (neg : d.toInt.bmod (2 ^ 128) < 0) (valid : Blanc.CL.InI 128 d.toInt)
    (loValid : U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0)
    (upValid : U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0)
    (loPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat)
    (upPrice : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127) :
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    c + 44724 + (lowerCost + upperCost + 15 + negativeRouteReservePriced tick lo up) + 4609 ≤ G →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', RunKeeps ⟨0x173e, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
        (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 78900 ∧
      out.machine.gasLeft = G' -
        (c + 44724 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low) := by
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key old new
    principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    budget belowMath insideMath aboveMath highFits lowFits guard0 guard1
  have signed : d.toInt.bmod (2 ^ 128) = d.toInt := by
    unfold Blanc.CL.InI at valid
    exact bmod_eq_self (k := 128) (by decide) valid.1 valid.2
  have signWord : U256.signextend 0xf d = d := clear_signextend valid.1 valid.2
  have negative : d.toInt < 0 := Eq.mp (congrArg (fun x : Int => x < 0) signed) neg
  have exitPc : positionFeeExitPc d = 0x19dc := by
    simp only [positionFeeExitPc, ite_eq_left negative]
  let Joined (t : Frame.Running) : Prop := t.pc = 0x179e ∧ t.context = ctx ∧
    ∃ G', G ≤ G' ∧ G' ≤ G + 78900 ∧
      Sh finalWorld t.state
        (0x5a6bcfda :: 0x5a6bcfda :: 0x5a6bcfda :: principal :: amountsTail pid fees off len)
        m2 G' (c + 44724 + charge)
  have beforeJoin : Reach ⟨0x173e, ctx, s⟩ Joined := by
    refine Sh.warm (pc' := positionFeeExitPc d) (R := fun t => ∃ G1 f0 f1, G ≤ G1 ∧ G1 ≤ G + 44000 ∧
        FeesOwedAt ctx.recipient slot liq in0 in1 f0 f1 W checkpoints ∧
        Sh checkpoints t
          [0x280, lo, up, d, 0, 0x140, pid, feesDeltaWord f0 f1, off, len,
            0x184e, 0x1860, feesDeltaWord f0 f1, 0xa0, 0x40, 0x5a6bcfda] m G1 (c + 44724)) hot
      (fun kw => position_fees_forward_priced (ctx := ctx) (W := W) (s := s) (m := m)
        (G := G) (c := c) (liq := liq) (in0 := in0) (in1 := in1) (slot := slot)
        (d := d) (pid := pid) (off := off) (len := len) (up := up) (lo := lo) (tp := 0x280)
        R.code R.fork R.notStatic h fits0 fits1 valid (by omega)
        fun t G1 f0 f1 start1 rebate1 owed ready => kw t ⟨G1, f0, f1, start1, rebate1, owed, ready⟩) ?_
    rintro atClear ⟨G1, f0, f1, start1, rebate1, owed, ready⟩ hot1
    rw [exitPc]
    have canonical := position_checkpoint_fees_owed W ctx slot liq in0 in1 fits0 fits1
    let fee0 := feeMulDivWord (in0 - sget W ctx (slot + 1)) liq
    let fee1 := feeMulDivWord (in1 - sget W ctx (slot + 2)) liq
    have f0Eq : f0 = fee0 :=
      U256.toNat_inj f0 fee0 (Option.some.inj (owed.1.symm.trans canonical.1))
    have f1Eq : f1 = fee1 :=
      U256.toNat_inj f1 fee1 (Option.some.inj (owed.2.1.symm.trans canonical.2.1))
    have packedEq : feesDeltaWord f0 f1 = fees :=
      (congrArg (fun word : U256 => feesDeltaWord word f1) f0Eq).trans
        (congrArg (feesDeltaWord fee0) f1Eq)
    have stackEq := congrArg (fun word : U256 =>
      0x280 :: lo :: up :: d :: 0 :: amountsTail pid word off len) packedEq
    have nextReady :
        Sh checkpoints atClear (0x280 :: lo :: up :: d :: 0 :: amountsTail pid fees off len)
          m G1 (c + 44724) := ready.stack_eq stackEq
    refine principal_negative_clear_forwardAtPriced (ctx := ctx) (P := Joined) (W := checkpoints)
      (s := atClear) (m := m) (G := G1) (c := c + 44724) (base := base) (lo := lo) (up := up)
      (d := d) (pid := pid) (fees := fees) (off := off) (len := len)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1) R nextReady paid baseWord hot1 neg loValid
      upValid loPrice upPrice
      (show c + 44724 + lowerCost + upperCost + 15 + negativeRouteReservePriced tick lo up ≤ G1 by omega)
      belowMath (fun notBelow inside => ⟨signWord, insideMath notBelow inside⟩) aboveMath ?_
    intro t G2 start2 rebate2 joined
    exact Reach.here ⟨rfl, rfl, G2, start1.trans start2, by omega, joined⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨beforeJoinRun⟩, atJoin, sameContext, G', start, rebate, ready⟩ := beforeJoin
  change pc = 0x179e at atJoin
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨paid2, keeps⟩ := clearTicks_memory_keeps (m := m) base lo up paid
  change m2.size = 864 at paid2
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have free2 := (keeps 0x40 (by decide)).trans free
  have hook2 : m2.wordAt 0x120 = m.wordAt 0x120 := keeps 0x120 (by decide)
  have other2 : ctx.caller.toU256 ≠ (m2.wordAt 0x120).and mask160W :=
    Eq.mp (congrArg (fun h : U256 => ctx.caller.toU256 ≠ h.and mask160W) hook2.symm) other
  have disabled2 : ((m2.wordAt 0x120).and mask160W).and 0x100 = 0 :=
    Eq.mp (congrArg (fun h : U256 => (h.and mask160W).and 0x100 = 0) hook2.symm) disabled
  have nonpositive2 : (m2.wordAt 0x180).toInt ≤ 0 :=
    (congrArg U256.toInt (keeps 0x180 (by decide))).le.trans nonpositive
  have routeBound : routeCharge ≤ negativeRouteReservePriced tick lo up :=
    negativeRouteChargePriced_le tick lo up pLo pUp sqrtP d
  have suffixGas : c + 44724 + charge + 4609 ≤ G' := by omega
  obtain ⟨out, suffix, world, left⟩ :=
    principalJoin_finishKeeps (ctx := ctx) (W := finalWorld) (s := state) (m := m2)
      (G := G') (c := c + 44724 + charge) (pd := principal) (pid := pid) (fees := fees)
      (off := off) (len := len) R ready paid2 free2 other2 nonpositive2 disabled2
      suffixGas highFits lowFits guard0 guard1
  exact ⟨out, G', RunKeeps.prefix beforeJoinRun suffix, world, start, rebate, left⟩

/-- The priced negative modification result (`positionNegative_finishKeepsAtPriced`), with the
fee-entry operands symbolic. -/
private def NegativeModifyRawAtWithPriced (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (W : World) (ctx : CallContext) (m : Memory) (start : Frame.Running) (G c : Nat)
    (base liq in0 in1 slot d lo up pLo pUp a0 a1 : U256) : Prop :=
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld W ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let old := sget W2 ctx key
    let new := positionLiquiditySum old d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord old new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    c + 44724 + (lowerCost + upperCost + 15 + negativeRouteReservePriced tick lo up) + 4609 ≤ G →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    ∃ out G', Witness start (.ok (.finished (delta.toBytes ++ fees.toBytes) out)) ∧
      out.world = w2 ∧ G ≤ G' ∧ G' ≤ G + 151600 ∧
      out.machine.gasLeft = G' -
        (c + 44724 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low)

/-- Join an actual prefix to the negative local suffix with symbolic fee inputs. -/
private theorem positionNegative_prependWithPriced (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    {start : Frame.Running} {state : Frame.State} {m : Memory} {G G1 c : Nat}
    {base old in0 in1 slot d pid off len up lo pLo pUp a0 a1 : U256} (R : Req ctx)
    (prepend : ∀ {e}, RunKeeps ⟨0x173e, ctx, state⟩ e
      (Blanc.Chain.CallView.CallsAre · []) → Witness start e)
    (atFees : Sh W state (positionFeeStack old slot up d pid 0x280 off len in0 lo in1) m G1 c)
    (lowerGas : G ≤ G1) (upperGas : G1 ≤ G + 72700)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (baseWord : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ state.accessedStorageKeys)
    (other : ctx.caller.toU256 ≠ (m.wordAt 0x120).and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : ((m.wordAt 0x120).and mask160W).and 0x100 = 0)
    (negative : d.toInt < 0) (signed : U256.signextend 0xf d = d) :
    NegativeModifyRawAtWithPriced Witness W ctx m start G c base (old.and mask128W) in0 in1 slot d lo up pLo pUp a0 a1 := by
  unfold NegativeModifyRawAtWithPriced
  intro fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key current
    new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    budget loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits guard0 guard1
  have signedInt : d.toInt.bmod (2 ^ 128) = d.toInt :=
    (toInt_sx15 d).symm.trans (congrArg U256.toInt signed)
  have bmodWidth : Blanc.CL.InI 128 (d.toInt.bmod (2 ^ 128)) := by
    change -2 ^ 127 ≤ d.toInt.bmod (2 ^ 128) ∧ d.toInt.bmod (2 ^ 128) < 2 ^ 127
    have left : -(((2 ^ 128 : Nat) : Int) / 2) ≤ d.toInt.bmod (2 ^ 128) :=
      Int.le_bmod (x := d.toInt) (m := 2 ^ 128) (by decide)
    have boundary : -(((2 ^ 128 : Nat) : Int) / 2) = (-2 ^ 127 : Int) := by decide
    exact ⟨Eq.mp (congrArg (fun n : Int => n ≤ d.toInt.bmod (2 ^ 128)) boundary) left,
      (Int.bmod_lt (x := d.toInt) (m := 2 ^ 128) (by decide)).trans_eq (by decide)⟩
  have valid : Blanc.CL.InI 128 d.toInt :=
    Eq.mp (congrArg (Blanc.CL.InI 128) signedInt) bmodWidth
  have neg : d.toInt.bmod (2 ^ 128) < 0 :=
    Eq.mp (congrArg (fun n : Int => n < 0) signedInt.symm) negative
  obtain ⟨out, G2, afterFees, world, lower2, upper2, left⟩ :=
    positionNegative_finishKeepsAtPriced (ctx := ctx) (W := W) (s := state) (m := m) (G := G1)
      (c := c) (base := base) (liq := old.and mask128W) (in0 := in0) (in1 := in1)
      (slot := slot) (d := d) (pid := pid) (off := off) (len := len) (up := up) (lo := lo)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      R atFees paid free baseWord hot other nonpositive disabled neg valid loValid upValid
      loPrice upPrice fits0 fits1 (budget.trans lowerGas) belowMath insideMath aboveMath highFits lowFits guard0 guard1
  have rebate : G2 ≤ G + 151600 := calc
    G2 ≤ G1 + 78900 := upper2
    _ ≤ (G + 72700) + 78900 := Nat.add_le_add_right upperGas 78900
    _ = G + 151600 := Nat.add_assoc G 72700 78900
  exact ⟨out, G2, prepend afterFees, world, lowerGas.trans lower2, rebate, left⟩


/-- A fresh negative modification, priced: as `modifyNegative_fresh_finishWith`, the prefix walked
by `to_position_fees_priced`, whose warmth of the pool's first word the suffix uses. -/
private theorem modifyNegative_fresh_finishWithPriced (Witness : Frame.Running → Except Fault Frame.Exit → Prop)
    (retain : ∀ {r e}, RunKeeps r e (Blanc.Chain.CallView.CallsAre · []) → Witness r e) {s : Frame.State} {G : Nat} {pLo pUp a0 a1 : U256}
    (R : Req ctx) (F : Facts W ctx) (initial : Sh W s [] Memory.empty G 0)
    (negative : (U256.signextend 0xf (cw ctx 0xe4)).toInt < 0)
    (ticks : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0)
    (disabled : ((cw ctx 0x84).and mask160W).and 0x100 = 0) (gas : 78567 ≤ G) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let m := positionFeeEntryMemory ctx tickMemory
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsChargePriced W ctx + 297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 3187
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    NegativeModifyRawAtWithPriced Witness written ctx m ⟨0, ctx, s⟩ G spent base (old.and mask128W)
      in0 in1 slot d lo up pLo pUp a0 a1 := by
  intro d base lo up salt slot tickWorld tickMemory old in0 in1 entryMemory written spent pid off len positionFits
  let Cut (memory : Memory) (r : Frame.Running) : Prop := r.pc = 0x173e ∧ r.context = ctx ∧
    ∃ G1, G ≤ G1 ∧ G1 ≤ G + 72700 ∧ (ctx.recipient, base) ∈ r.state.accessedStorageKeys ∧
      Sh written r.state (positionFeeStack old slot up d pid 0x280 off len in0 lo in1) memory G1 spent
  let WalksToFees (memory : Memory) : Prop := Reach ⟨0, ctx, s⟩ (Cut memory)
  let MemoryReady (memory : Memory) : Prop :=
    memory.size = 864 ∧ memory.wordAt 0x40 = 0x300 ∧ memory.wordAt 0x80 = base ∧
      ctx.caller.toU256 ≠ (memory.wordAt 0x120).and mask160W ∧
      (memory.wordAt 0x180).toInt ≤ 0 ∧ ((memory.wordAt 0x120).and mask160W).and 0x100 = 0
  have cutMemory :
      positionLoadMemory
        (positionKeyMemory (insideScratch (insideScratch tickMemory base lo) base up)
          ctx.caller lo up salt)
        (positionKey ctx.caller lo up salt) base =
        positionFeeEntryMemory ctx (tickFlagsMemory W ctx) := rfl
  have concreteWalk : WalksToFees (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)) := by
    have nonzero : d ≠ 0 := by
      change d.toInt < 0 at negative
      intro h
      rw [h, show (0 : U256).toInt = 0 by decide] at negative
      exact (Int.lt_irrefl 0) negative
    refine to_position_fees_priced (ctx := ctx) (W := W)
      (P := Cut (positionFeeEntryMemory ctx (tickFlagsMemory W ctx))) (s := s) (G := G)
      R F initial nonzero ticks lowerAligned upperAligned positionFits gas ?_
    intro t G1 lower upper ready hot
    exact Reach.here ⟨rfl, rfl, G1, lower, by omega, hot, ready.mem_eq cutMemory⟩
  have concreteMemory : MemoryReady (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)) :=
    freshNegative_returnMemory F negative disabled
  change NegativeModifyRawAtWithPriced Witness written ctx (positionFeeEntryMemory ctx (tickFlagsMemory W ctx))
    ⟨0, ctx, s⟩ G spent base (old.and mask128W) in0 in1 slot d lo up pLo pUp a0 a1
  generalize chosenMemory : positionFeeEntryMemory ctx (tickFlagsMemory W ctx) = m
  have beforeFees : WalksToFees m := Eq.mp (congrArg WalksToFees chosenMemory) concreteWalk
  have observed : MemoryReady m := Eq.mp (congrArg MemoryReady chosenMemory) concreteMemory
  obtain ⟨⟨pc, actual, state⟩, ⟨beforeFeesRun⟩, atFees, sameContext, G1, start1, rebate1, hot, ready⟩ :=
    beforeFees
  change pc = 0x173e at atFees
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨paid, free, baseWord, other, nonpositive, offFlag⟩ := observed
  have negativeWord : d.toInt < 0 := negative
  have sign : U256.signextend 0xf d = d := signextend_15_idem (cw ctx 0xe4)
  exact positionNegative_prependWithPriced Witness (ctx := ctx) (W := written) (start := ⟨0, ctx, s⟩)
    (state := state) (m := m) (G := G) (G1 := G1) (c := spent)
    (base := base) (old := old) (in0 := in0) (in1 := in1) (slot := slot) (d := d)
    (pid := pid) (off := off) (len := len) (up := up) (lo := lo)
    (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
    R (fun h => retain (RunKeeps.prefix beforeFeesRun h)) ready start1 rebate1 paid free baseWord hot other nonpositive offFlag
    negativeWord sign


/-- **The negative modification as a call, priced by what the walk knows.** As
`modifyNegative_successfulCallKeepsAt`, with every stretch of the walk priced
(`modifyChargePriced`): for a call given at least `M` gas, where `M` covers the priced prefix's
costliest `78567` and the branch's priced charges (the prefix's `spent`, the fees' `44724`, the
clears' `15161` and `15155`, `negativeRouteReservePriced` of the tick the route reads, and the
`4609` of the event and both postings), the call's whole charge is at most `M`. -/
theorem modifyNegative_successfulCallKeepsAtPriced {f : Frame} {a : Address} {pLo pUp a0 a1 : U256}
    {M : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (R : Req f.message.context) (F : Facts f.checkpoint.world f.message.context)
    (negative : (U256.signextend 0xf (cw f.message.context 0xe4)).toInt < 0)
    (ticks : TickFacts f.checkpoint.world f.message.context)
    (lowerAligned : U256.eqCheck (lowerSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (upperAligned : U256.eqCheck (upperSame f.checkpoint.world f.message.context) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw f.message.context 0x64)))) = 0)
    (disabled : ((cw f.message.context 0x84).and mask160W).and 0x100 = 0)
    (prefixGas : 78567 ≤ M) (gas : M ≤ f.message.gas) :
    let ctx := f.message.context
    let W := f.checkpoint.world
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let tickWorld := tickFlagsWorld W ctx
    let tickMemory := tickFlagsMemory W ctx
    let old := sget tickWorld ctx slot
    let liq := old.and mask128W
    let in0 := insideWord tickWorld ctx.recipient base lo up 1
    let in1 := insideWord tickWorld ctx.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let m := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
      (positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsChargePriced W ctx + 297 +
      insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 3187
    let _pid := poolId ctx
    let _off : U256 := 0x164
    let _len : U256 := 0
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget written ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget written ctx (slot + 2)) liq)
    let checkpoints := positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
    let m1 := if lower = 0 then m else insideScratch m base lo
    let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
    let m2 := if upper = 0 then m1 else insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and mask160W
    let key := poolLiquiditySlot (m2.wordAt 0x80)
    let current := sget W2 ctx key
    let new := positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then feesDeltaWord a0 a1 else mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        361 + amount0NegativeGas pLo pUp (U256.signextend 0xf d) + tickMathGas lo + tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + tickMathGas up + tickMathGas lo + amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + tickMathGas lo + tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := joinDeltaWord principal fees
    let events := modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := accountDeltaWorld w1 ctx key1 low
    let old0 := tget finalWorld ctx key0
    let old1 := tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 44724 + charge + 3217 + accountDeltaGas old0 high + accountDeltaGas old1 low
    let bytes : Bytes := delta.toBytes ++ fees.toBytes
    spent + 44724 + (lowerCost + upperCost + 15 + negativeRouteReservePriced tick lo up) + 4609 ≤ M →
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    bytes.length = 64 ∧ ∃ running out G' meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ f.message.gas ≤ G' ∧ G' ≤ f.message.gas + 347400 ∧
      out.machine.gasLeft = G' - finalCharge ∧ finalCharge ≤ M ∧
      settle f (.finished bytes out) = .ok (.success bytes (G' - finalCharge) meter w2 sub trail) := by
  intro ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    pid off len fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge bytes budget positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath
    aboveMath highFits lowFits guard0 guard1
  obtain ⟨⟨pc, context, state⟩, entered, atEntry, sameContext, initial⟩ :=
    enter_call_fresh kind R.noValue callee notPrecompile
  change pc = 0 at atEntry
  change context = ctx at sameContext
  subst pc
  subst context
  let RawAt (memory : Memory) : Prop :=
    NegativeModifyRawAtWithPriced (fun r e => RunKeeps r e (Blanc.Chain.CallView.CallsAre · [])) written ctx memory ⟨0, ctx, state⟩ f.message.gas spent
      base liq in0 in1 slot d lo up pLo pUp a0 a1
  have raw : RawAt (positionFeeEntryMemory ctx tickMemory) :=
    modifyNegative_fresh_finishWithPriced (fun r e => RunKeeps r e (Blanc.Chain.CallView.CallsAre · [])) (fun h => h)
      (ctx := ctx) (W := W) (s := state) (G := f.message.gas)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      R F initial negative ticks lowerAligned upperAligned disabled (prefixGas.trans gas) positionFits
  have sameMemory : positionFeeEntryMemory ctx tickMemory = m := rfl
  have rawHere : RawAt m := Eq.mp (congrArg RawAt sameMemory) raw
  obtain ⟨out, G', run, world, lowerGas, upperGas, left⟩ :=
    rawHere (budget.trans gas) loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath
      highFits lowFits guard0 guard1
  change RunKeeps ⟨0, ctx, state⟩ (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) at run
  change out.world = w2 at world
  change out.machine.gasLeft = G' - finalCharge at left
  have routeBound : routeCharge ≤ negativeRouteReservePriced tick lo up :=
    negativeRouteChargePriced_le tick lo up pLo pUp sqrtP d
  have firstMax := accountDeltaGas_le old0 high
  have secondMax := accountDeltaGas_le old1 low
  have bounded : finalCharge ≤ M := by
    change spent + 44724 + (lowerCost + upperCost + 15 + routeCharge) + 3217 +
      accountDeltaGas old0 high + accountDeltaGas old1 low ≤ M
    omega
  let touched := out.recordTouch ctx.block.rules true ctx.recipient
  refine ⟨?_, ⟨0, ctx, state⟩, out, G', touched.machine.stateGas, touched.substate,
    touched.trail, entered, run, world, lowerGas, by omega, left, bounded, ?_⟩
  · change (delta.toBytes ++ fees.toBytes).length = 64
    simp only [List.length_append, U256.length_toBytes]
  · have settled := MessageExecution.settle_ok_call f bytes out kind
    change settle f (.finished bytes out) =
      .ok (.success bytes out.machine.gasLeft touched.machine.stateGas out.world
        touched.substate touched.trail) at settled
    calc
      settle f (.finished bytes out) =
          .ok (.success bytes out.machine.gasLeft touched.machine.stateGas out.world
            touched.substate touched.trail) := settled
      _ = .ok (.success bytes (G' - finalCharge) touched.machine.stateGas out.world
            touched.substate touched.trail) :=
        congrArg (fun gasLeft : Nat => (Except.ok (.success bytes gasLeft touched.machine.stateGas
          out.world touched.substate touched.trail) : Except Fault Frame.Result)) left
      _ = .ok (.success bytes (G' - finalCharge) touched.machine.stateGas w2
            touched.substate touched.trail) :=
        congrArg (fun after : World => (Except.ok (.success bytes (G' - finalCharge)
          touched.machine.stateGas after touched.substate touched.trail) : Except Fault Frame.Result)) world

/-- **The gas the removal's branch needs** of a frame entered with world `W` and context `ctx`: the
budget `modifyNegative_successfulCallKeepsAtPriced` asks for (the priced prefix's `spent`, the fees'
`44724`, the clears' priced charges, `negativeRouteReservePriced` of the tick the route reads, and
the `4609` of the event and both postings), named. It is at most the budget the walk with every
read cold and every write `22100` asks for (`modifyNegative_successfulCallKeepsAt`), and at most
`363165` (`negativeModifyBudget_le`). -/
def negativeModifyBudget (W : World) (ctx : CallContext) : Nat :=
  let d := U256.signextend 0xf (cw ctx 0xe4)
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let salt := cw ctx 0x104
  let slot := positionSlot base ctx.caller lo up salt
  let tickWorld := tickFlagsWorld W ctx
  let tickMemory := tickFlagsMemory W ctx
  let old := sget tickWorld ctx slot
  let in0 := insideWord tickWorld ctx.recipient base lo up 1
  let in1 := insideWord tickWorld ctx.recipient base lo up 2
  let scratch := insideScratch (insideScratch tickMemory base lo) base up
  let m := positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
    (positionKey ctx.caller lo up salt) base
  let written := sstoreWorld tickWorld ctx.recipient slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d))
  let spent := tickFlagsChargePriced W ctx + 297 +
    insideBranchReserve (insideCurrentTick tickWorld ctx base) lo up + 2365 + 3187
  let checkpoints := positionCheckpointWorld written ctx.recipient slot in0 in1
  let lower := m.wordAt 0x280
  let upper := m.wordAt 0x2c0
  let W1 := if lower = 0 then checkpoints else clearTickWorld checkpoints ctx.recipient (tickSlot base lo)
  let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
  let lowerCost := if lower = 0 then 26 else 15161
  let upperCost := if upper = 0 then 20 else 15155
  let slot0 := sget W2 ctx base
  let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
  spent + 44724 + (lowerCost + upperCost + 15 + negativeRouteReservePriced tick lo up) + 4609

private theorem negativeModifyBudget_le_of (W : World) (ctx : CallContext)
    (ct tick lo up lower upper : U256) :
    tickFlagsChargePriced W ctx + 297 + insideBranchReserve ct lo up + 2365 + 3187 + 44724 +
        ((if lower = 0 then 26 else 15161) + (if upper = 0 then 20 else 15155) + 15 +
          negativeRouteReservePriced tick lo up) + 4609 ≤ 363165 := by
  have spentMax := negativePositionPrefixCharge_le W ctx ct lo up
  have pricedHead := tickFlagsChargePriced_add W ctx
  have pricedRoute := negativeRouteReservePriced_le tick lo up
  have lowerMax : (if lower = 0 then 26 else 15161 : Nat) ≤ 66461 := by split <;> decide
  have upperMax : (if upper = 0 then 20 else 15155 : Nat) ≤ 66455 := by split <;> decide
  have routeMax := negativeRouteReserve_le tick lo up
  omega

/-- Every branch's need is at most the costliest branch's, `363165`. -/
theorem negativeModifyBudget_le (W : World) (ctx : CallContext) :
    negativeModifyBudget W ctx ≤ 363165 :=
  negativeModifyBudget_le_of W ctx _ _ _ _ _ _

end Blanc.Lift.UniswapV4.PoolManager.GasModify

import Blanc.Lift.UniswapV4.PositionManager.GasCallbackHeadA
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackHeadB
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackBranch
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackTailA
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackTailB
import Blanc.Lift.GasWalkPriced

/-!
# W12, continued: the position manager's `unlockCallback(bytes)` to its `modifyLiquidity` `CALL`

The deployed position manager from pc `0`, entered by the manager with the call data of
`unlockCallback(bytes)` (selector `0x91dd7346`) on a withdrawal's two actions, to the `CALL` of the
manager's `modifyLiquidity` at pc `0x5791`, **bounded**: at most `21371` gas of own code with
every storage read priced cold, then the `CALL`'s own step, which opens the child with all but
one sixty-fourth of what is left after the account access, priced at most cold (`2600`).

The path: the prologue; the dispatcher (twenty-seven comparisons miss, the twenty-eighth hits);
`unlockCallback` rejects value, checks that the caller is the manager, and decodes the two
actions and their parameters; the `DECREASE_LIQUIDITY` arm reads the token and the amount, reads
the lock's transient word (the request's sender) and the token's owner, and checks the sender's
approval in one of three ways (`IsHolder`, `IsApproved`, `IsOperator`); then it reads the
token's record and its pool key, negates the amount, and builds the call data of
`modifyLiquidity` at `0x240` (`modifyCalldata`).

The gas, by stretch (a storage read counted `2100`, cold):

* pc `0` to the owner comparison at `0x32d6`: `4538`, one `SLOAD`;
* the approval check, to pc `0x4a44`: `66` for the owner, `2276` for the approved address (one
  `SLOAD`), `6818` for an operator (three `SLOAD`s);
* pc `0x4a44` to the `CALL`: `10015`, four `SLOAD`s.

So `14619`, `16829` or `21371` to the `CALL`; the bound is the operator's. What a warm read
charges less (`2000` each) is not counted: the gas left at the `CALL` is between `G − 21371` and
`G`. `Sh` carries no accessed set.

What the walk assumes is `Req` (the frame), `Reads` (the lock's word and the storage words, named
by `Vals`), `Facts` and one of the three approval cases. No step on this path reads return data,
an account's balance or outside code: the storage read is the position manager's own.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie lockKey managerWord)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-! ### The stretches composed -/

/-- From the dispatcher's hit to the owner comparison (pc `0x150` to `0x32d6`, steps 149 to 637):
  the head of `unlockCallback`, the sender check, the two actions' decode, the decrease's
  parameters, the lock read and the owner read (one `SLOAD`, priced cold). -/
theorem head_walk {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (F : Facts v)
    (h : Sh W s [0x91dd7346]
      hm1 G 648)
    (hg : 4538 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(U256.and v.lockW
      0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff), v.t,
      v.lockW, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x,
      v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G' 4538 → Reach ⟨0x32d6, ctx, s'⟩ P) :
    Reach ⟨0x150, ctx, s⟩ P := by
  refine hd0 R h (by omega) fun s1 h1 => ?_
  refine hd1 R h1 (by omega) fun s2 h2 => ?_
  refine hd2 R h2 (by omega) fun s3 h3 => ?_
  refine hd3 R h3 (by omega) fun s4 h4 => ?_
  refine hd4 R h4 (by omega) fun s5 h5 => ?_
  refine hd5 R h5 (by omega) fun s6 h6 => ?_
  refine hd6 R h6 (by omega) fun s7 h7 => ?_
  refine hd7 R h7 (by omega) fun s8 h8 => ?_
  refine hd8 R h8 (by omega) fun s9 h9 => ?_
  refine hd9 R h9 (by omega) fun s10 h10 => ?_
  refine hd10 R h10 (by omega) fun s11 h11 => ?_
  refine hd11 R h11 (by omega) fun s12 h12 => ?_
  refine hd12 R h12 (by omega) fun s13 h13 => ?_
  refine hd13 R h13 (by omega) fun s14 h14 => ?_
  refine hd14 R h14 (by omega) fun s15 h15 => ?_
  refine hd15 R h15 (by omega) fun s16 h16 => ?_
  refine hd16 R h16 (by omega) fun s17 h17 => ?_
  refine hd17 R Rd h17 (by omega) fun s18 h18 => ?_
  refine hd18 R h18 (by omega) fun s19 h19 => ?_
  refine hd19 R Rd F h19 (by omega) fun s20 G20 hG20 hG20' h20 => ?_
  refine hd20 R h20 (by omega) fun s21 h21 => ?_
  exact k _ _ (by omega) (by omega) h21

/-- The approval check when the sender is the owner (pc `0x32d6` to `0x4a44`). -/
theorem holder_walk {s : Frame.State} {G : Nat} (R : Req ctx v) (B : IsHolder v)
    (h : Sh W s [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.lockW, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW,
      v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (hm3 v) G 4538)
    (hg : 4604 ≤ G)
    (k : ∀ s', Sh W s' [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1,
      0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4604 → Reach ⟨0x4a44, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  refine bh0 R B h (by omega) fun s1 h1 => ?_
  exact k _ h1

/-- The approval check when the sender is the approved address (pc `0x32d6` to `0x4a44`): one more
  `SLOAD`, priced cold. -/
theorem approved_walk {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (B :
  IsApproved v)
    (h : Sh W s [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.lockW, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW,
      v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (hm3 v) G 4538)
    (hg : 6814 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5,
      0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (am5 v) G' 6814 → Reach ⟨0x4a44, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  refine ba0 R B h (by omega) fun s1 h1 => ?_
  refine ba1 R Rd B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
  exact k _ _ (by omega) (by omega) h2

/-- The approval check when the sender is an operator of the owner (pc `0x32d6` to `0x4a44`): the
  approved address, the owner again and the operator flag, three more `SLOAD`s, each priced cold. -/
theorem operator_walk {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (F : Facts
  v) (B : IsOperator v)
    (h : Sh W s [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.lockW, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW,
      v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (hm3 v) G 4538)
    (hg : 11356 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 6000 → Sh W s' [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5,
      0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om11 v) G' 11356 → Reach ⟨0x4a44, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  refine bo0 R B h (by omega) fun s1 h1 => ?_
  refine bo1 R Rd B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
  refine bo2 R Rd F h2 (by omega) fun s3 G3 hG3 hG3' h3 => ?_
  refine bo3 R h3 (by omega) fun s4 h4 => ?_
  refine bo4 R Rd B h4 (by omega) fun s5 G5 hG5 hG5' h5 => ?_
  exact k _ _ (by omega) (by omega) h5

/-- From the approval check to the `CALL` of the manager's `modifyLiquidity` (pc `0x4a44` to
  `0x5791`): the token's record and its pool key (four `SLOAD`s, each priced cold), the amount's
  sign change, and the call data built at `0x240`. The count starts at the approval check's end. -/
theorem tail_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (F
  : Facts v) (h0 : m0.size = 96) (hfp : m0.wordAt (U256.toNat 0x40) = 0x80)
    (h : Sh W s [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      m0 G 0)
    (hg : 10015 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 8000 → Sh W s' [(G' - 10015).toU256, managerWord, 0x0, 0x240,
      0x164, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5,
      0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm34 m0 v) G' 10015 → Reach ⟨0x5791, ctx, s'⟩ P) :
    Reach ⟨0x4a44, ctx, s⟩ P := by
  refine tl0 R h0 hfp h (by omega) fun s1 h1 => ?_
  refine tl1 R h0 h1 (by omega) fun s2 h2 => ?_
  refine tl2 R Rd h0 h2 (by omega) fun s3 G3 hG3 hG3' h3 => ?_
  refine tl3 R h0 h3 (by omega) fun s4 h4 => ?_
  refine tl4 R Rd h0 h4 (by omega) fun s5 G5 hG5 hG5' h5 => ?_
  refine tl5 R Rd h0 h5 (by omega) fun s6 G6 hG6 hG6' h6 => ?_
  refine tl6 R Rd h0 h6 (by omega) fun s7 G7 hG7 hG7' h7 => ?_
  refine tl7 R h0 h7 (by omega) fun s8 h8 => ?_
  refine tl8 R F h8 (by omega) fun s9 h9 => ?_
  refine tl9 R h0 h9 (by omega) fun s10 h10 => ?_
  refine tl10 R h0 h10 (by omega) fun s11 h11 => ?_
  refine tl11 R h0 h11 (by omega) fun s12 h12 => ?_
  refine tl12 R h0 h12 (by omega) fun s13 h13 => ?_
  refine tl13 R h0 h13 (by omega) fun s14 h14 => ?_
  refine tl14 R h0 h14 (by omega) fun s15 h15 => ?_
  refine tl15 R h0 h15 (by omega) fun s16 h16 => ?_
  refine tl16 R h0 h16 (by omega) fun s17 h17 => ?_
  refine tl17 R h0 h17 (by omega) fun s18 h18 => ?_
  refine tl18 R h18 (by omega) fun s19 h19 => ?_
  exact k _ _ (by omega) (by omega) h19

/-- **From pc `0` to the owner comparison** (pc `0x32d6`, `4538` gas): the prologue, the selector
read, the twenty-seven comparisons of the dispatcher that miss (`GasDispatch.chain_miss`), and the
head. -/
theorem to_owner_test {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (h : Sh W s [] Memory.empty G 0) (hg : 4538 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(U256.and v.lockW
      0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff), v.t,
      v.lockW, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x,
      v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G' 4538 → Reach ⟨0x32d6, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine pre0 R h (by omega) fun s1 h1 => ?_
  refine GasDispatch.chain_miss (S := []) R.code (by simp only [List.length_nil]; omega) missedCB
    0x28 54 s1 missedCB_ok h1 (by rw [missedCB_length]; omega) fun s2 h2 => ?_
  rw [missedCB_end]
  rw [missedCB_length] at h2
  exact head_walk R Rd F h2 hg k

/-! ### The call data of `modifyLiquidity` -/

/-- **The call data the path builds at `0x240`**, from the words of `v`: the selector of
`modifyLiquidity` (`0x5a6bcfda`); the pool key (`currency0`, `currency1`, `fee`, `tickSpacing`,
`hooks`: the three words of `poolKeys[poolId]`, masked and sign-extended as the bytecode does);
the parameters (`tickLower`, `tickUpper` from the token's record, the liquidity delta `−x`, the
token as salt); the offset `0x140` of the hook data; and its length, zero. -/
def modifyCalldata (v : Vals) : Bytes :=
  [0x5a, 0x6b, 0xcf, 0xda] ++
    U256.toBytes (U256.and (U256.and v.k0 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) ++
    U256.toBytes (U256.and (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) ++
    U256.toBytes (U256.and (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff) 0xffffff) ++
    U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>>
      U256.toNat 0xb8)))) ++
    U256.toBytes (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2)) 0xffffffffffffffffffffffffffffffffffffffff)
      ++
    U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>> U256.toNat 0x8))) ++
    U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>> U256.toNat 0x20))) ++
    U256.toBytes (0x0 - v.x) ++
    U256.toBytes v.t ++
    U256.toBytes 0x140 ++
    U256.toBytes 0x0

/-- The four bytes at `0x240` of the memory at the `CALL` are the selector: the selector word is
written there, and every later write is at `0x244` or above. -/
theorem callMem_sel (m0 : Memory) (v : Vals) :
    ((tm34 m0 v).read (U256.toNat 0x240) 4).1 = [0x5a, 0x6b, 0xcf, 0xda] :=
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x3a4) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x384) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x364) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x344) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x324) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x304) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x2e4) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x2c4) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x2a4) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x284) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x264) _ (Or.inr (by decide +kernel))).trans <|
  (read_write_ne _ (U256.toNat 0x240) 4 (U256.toNat 0x244) _ (Or.inr (by decide +kernel))).trans <|
  (read_prefix_of_wordAt _ (U256.toNat 0x240) 4 _ (by decide)
    (wordAt_mstore _ (U256.toNat 0x240) _)).trans (by decide +kernel)

/-- **The `CALL`'s input window is `modifyCalldata`**: the 356 bytes at `0x240` of the memory at
the `CALL`. -/
theorem callMem_calldata (m0 : Memory) (v : Vals) :
    Array.sliceD (tm34 m0 v).data (U256.toNat 0x240) (U256.toNat 0x164) 0 = modifyCalldata v := by
  have hs : ((tm34 m0 v).read 576 4).1 = [0x5a, 0x6b, 0xcf, 0xda] := by
    have h := callMem_sel m0 v
    rwa [show U256.toNat 0x240 = 576 from by decide +kernel] at h
  have h0 : (tm34 m0 v).wordAt 580 = (U256.and (U256.and v.k0
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) := by
    have h := tm34_w244 m0 v
    rwa [show U256.toNat 0x244 = 580 from by decide +kernel] at h
  have h1 : (tm34 m0 v).wordAt 612 = (U256.and (U256.and v.k1
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) := by
    have h := tm34_w264 m0 v
    rwa [show U256.toNat 0x264 = 612 from by decide +kernel] at h
  have h2 : (tm34 m0 v).wordAt 644 = (U256.and (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff)
    0xffffff) := by
    have h := tm34_w284 m0 v
    rwa [show U256.toNat 0x284 = 644 from by decide +kernel] at h
  have h3 : (tm34 m0 v).wordAt 676 = (U256.signextend 0x2 (U256.signextend 0x2 (U256.signextend 0x2
    (v.k1 >>> U256.toNat 0xb8)))) := by
    have h := tm34_w2a4 m0 v
    rwa [show U256.toNat 0x2a4 = 676 from by decide +kernel] at h
  have h4 : (tm34 m0 v).wordAt 708 = (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.k2))
    0xffffffffffffffffffffffffffffffffffffffff) := by
    have h := tm34_w2c4 m0 v
    rwa [show U256.toNat 0x2c4 = 708 from by decide +kernel] at h
  have h5 : (tm34 m0 v).wordAt 740 = (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>>
    U256.toNat 0x8))) := by
    have h := tm34_w2e4 m0 v
    rwa [show U256.toNat 0x2e4 = 740 from by decide +kernel] at h
  have h6 : (tm34 m0 v).wordAt 772 = (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>>
    U256.toNat 0x20))) := by
    have h := tm34_w304 m0 v
    rwa [show U256.toNat 0x304 = 772 from by decide +kernel] at h
  have h7 : (tm34 m0 v).wordAt 804 = (0x0 - v.x) := by
    have h := tm34_w324 m0 v
    rwa [show U256.toNat 0x324 = 804 from by decide +kernel] at h
  have h8 : (tm34 m0 v).wordAt 836 = v.t := by
    have h := tm34_w344 m0 v
    rwa [show U256.toNat 0x344 = 836 from by decide +kernel] at h
  have h9 : (tm34 m0 v).wordAt 868 = 0x140 := by
    have h := tm34_w364 m0 v
    rwa [show U256.toNat 0x364 = 868 from by decide +kernel] at h
  have h10 : (tm34 m0 v).wordAt 900 = 0x0 := by
    have h := tm34_w384 m0 v
    rwa [show U256.toNat 0x384 = 900 from by decide +kernel] at h
  rw [show U256.toNat 0x240 = 576 from by decide +kernel,
    show U256.toNat 0x164 = 4 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 from by
      decide +kernel, ← read_fst]
  rw [Memory.read_append, Memory.read_append, Memory.read_append, Memory.read_append,
    Memory.read_append, Memory.read_append, Memory.read_append, Memory.read_append,
    Memory.read_append, Memory.read_append, Memory.read_append]
  simp only [Nat.reduceAdd]
  rw [hs, Memory.read_wordAt_bytes _ 580, h0, Memory.read_wordAt_bytes _ 612, h1,
    Memory.read_wordAt_bytes _ 644, h2, Memory.read_wordAt_bytes _ 676, h3,
    Memory.read_wordAt_bytes _ 708, h4, Memory.read_wordAt_bytes _ 740, h5,
    Memory.read_wordAt_bytes _ 772, h6, Memory.read_wordAt_bytes _ 804, h7,
    Memory.read_wordAt_bytes _ 836, h8, Memory.read_wordAt_bytes _ 868, h9,
    Memory.read_wordAt_bytes _ 900, h10]
  rfl

/-! ### The `CALL` of the manager's `modifyLiquidity` -/

/-- The stack under the `CALL`'s seven operands. -/
def callRest (v : Vals) : List U256 :=
  [(0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1,
    0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]

/-- **The child the `CALL` at pc `0x5791` opens**, with `L` gas left at the `CALL` and an account
access priced `acc`: a call of the manager with no value, in a frame as static as its caller, on
`modifyCalldata v`, with all but one sixty-fourth of `L − acc`; and the caller's checkpoint
(`callCheckpoint`), which has paid the grant and the access. The output window is the 64 bytes
at `0x240`. -/
def modifyChild (ctx : CallContext) (W : World) (s : Frame.State) (v : Vals) (L acc : Nat) :
    Frame :=
  ⟨callMessage ctx (except64th (L - acc)) 0 ctx.recipient managerWord.toAddress
      managerWord.toAddress true false (modifyCalldata v)
      (W.state.get managerWord.toAddress).code false,
    callCheckpoint s managerWord.toAddress (callRest v) (except64th (L - acc) + acc)
      [(U256.toNat 0x240, U256.toNat 0x164), (U256.toNat 0x240, U256.toNat 0x40)]⟩

/-- **The `CALL` step.** At pc `0x5791` with the operands the walk leaves and exactly `L` gas,
the manager's code not a delegation designator, depth left and `2600 ≤ L < 2^256`: the step opens
`modifyChild` for an access price of at most `2600`. The requested gas is the `GAS` word, `L`;
the two windows are inside the 31 words of memory, so the extension is free; no value moves. -/
theorem call_step {s : Frame.State} {L : Nat} {m0 : Memory} (R : Req ctx v)
    (h0 : m0.size = 96)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hL : L < 2 ^ 256)
    (h : Sh W s (L.toU256 :: managerWord :: 0x0 :: 0x240 :: 0x164 :: 0x240 :: 0x40 :: callRest v)
      (tm34 m0 v) L 0)
    (hg : 2600 ≤ L) :
    ∃ acc, acc ≤ 2600 ∧ step ⟨0x5791, ctx, s⟩ = .ok (.spawn (modifyChild ctx W s v L acc)
      ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  obtain ⟨acc, hacc, hs⟩ := Sh.call_step (pc := 0x5791) (c := 0) h R.code
    (nextAt_trie (by decide +kernel)) R.fork hnd hdepth
    (by rw [tm34_size m0 v h0]; decide +kernel) (by omega) hL
  rw [callMem_calldata m0 v] at hs
  exact ⟨acc, hacc, hs⟩

/-! ### From pc `0` to the child -/

/-- **From the approval check's end to the `CALL`, and through it.** At pc `0x4a44` with the
stack the three approval cases leave, a memory of 96 bytes whose free-memory pointer is `0x80`,
and `c` of `G` spent with `c + 12615 ≤ G`: the frame reaches pc `0x5791` with `L` gas left,
`G ≤ L + c + 10015` and `L + c ≤ G`, and its next step opens `modifyChild` for an access price
`acc ≤ 2600`. -/
theorem from_check_paid {s : Frame.State} {G c : Nat} {m0 : Memory} (R : Req ctx v)
    (Rd : Reads W ctx v) (F : Facts v) (h0 : m0.size = 96)
    (hfp : m0.wordAt (U256.toNat 0x40) = 0x80)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hG : G - c < 2 ^ 256)
    (h : Sh W s [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      m0 G c)
    (hg : c + 12615 ≤ G) :
    Reach ⟨0x4a44, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.memory.size = 992 ∧ ∃ L acc, G ≤ L + c + 10015 ∧ L + c ≤ G ∧ r.state.machine.gasLeft = L ∧ acc ≤ 2600 ∧
        step r = .ok (.spawn (modifyChild ctx W r.state v L acc)
          ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  refine tail_walk R Rd F h0 hfp (h.regas (Nat.zero_le _) (Nat.sub_zero _).symm) (by omega)
    fun s' G' hG1 hG2 h' => ?_
  have hL := h'.regas (G' := G' - 10015) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  obtain ⟨acc, hacc, hstep⟩ := call_step R h0 hnd hdepth (by omega) hL (by omega)
  have hlo : G ≤ G' - 10015 + c + 10015 := by omega
  have hhi : G' - 10015 + c ≤ G := by omega
  exact Reach.here ⟨rfl, rfl, h'.world, (congrArg Memory.size h'.memory).trans (tm34_size m0 v h0), G' - 10015, acc, hlo, hhi, h'.gas, hacc, hstep⟩

theorem from_check {s : Frame.State} {G c : Nat} {m0 : Memory} (R : Req ctx v)
    (Rd : Reads W ctx v) (F : Facts v) (h0 : m0.size = 96)
    (hfp : m0.wordAt (U256.toNat 0x40) = 0x80)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hG : G - c < 2 ^ 256)
    (h : Sh W s [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      m0 G c)
    (hg : c + 12615 ≤ G) :
    Reach ⟨0x4a44, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧ r.state.world = W ∧
      ∃ L acc, G ≤ L + c + 10015 ∧ L + c ≤ G ∧ r.state.machine.gasLeft = L ∧ acc ≤ 2600 ∧
        step r = .ok (.spawn (modifyChild ctx W r.state v L acc)
          ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  refine (from_check_paid R Rd F h0 hfp hnd hdepth hG h hg).mono ?_
  rintro r ⟨atCall, actual, world, _, bounds⟩
  exact ⟨atCall, actual, world, bounds⟩

/-- **From pc `0` to the `CALL` of the manager's `modifyLiquidity`, and through it: at most
`21371` gas of own code, storage priced cold, and a grant of at least
`except64th (G − 23971)`.** A fresh frame of the deployed position manager (empty stack and
memory, `G` gas) in world `W`, whose frame reads as `Req` says and whose lock and storage words
are the fields of `v` (`Reads`), with the token owned and the amount in range (`Facts`), the
sender approved in one of the three ways, the manager's code not a delegation designator, depth
left and `23971 ≤ G < 2^256`: the frame reaches pc `0x5791` in the same world with `L` gas
left, `G ≤ L + 21371` and `L ≤ G`, and its next step opens `modifyChild` for an access price
`acc ≤ 2600`, whose grant is `except64th (L − acc)` on the call data `modifyCalldata v`. -/
theorem to_modify_call_paid {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (hside : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (h : Sh W s [] Memory.empty G 0) (hg : 23971 ≤ G)
    (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.memory.size = 992 ∧ ∃ L acc, G ≤ L + 21371 ∧ L ≤ G ∧ r.state.machine.gasLeft = L ∧ acc ≤ 2600 ∧
        step r = .ok (.spawn (modifyChild ctx W r.state v L acc)
          ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  refine to_owner_test R Rd F h (by omega) fun s1 G1 hG1 hG1' h1 => ?_
  rcases hside with B | B | B
  · refine holder_walk R B h1 (by omega) fun s2 h2 => ?_
    refine (from_check_paid R Rd F (hm3_size v) (hm3_w40 v) hnd hdepth (by omega) h2
      (by omega)).mono ?_
    rintro r ⟨hpc, hctx, hw, paid, L, acc, hlo, hhi, hgas, hacc, hstep⟩
    exact ⟨hpc, hctx, hw, paid, L, acc, by omega, by omega, hgas, hacc, hstep⟩
  · refine approved_walk R Rd B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
    refine (from_check_paid R Rd F (am5_size v) (am5_w40 v) hnd hdepth (by omega) h2
      (by omega)).mono ?_
    rintro r ⟨hpc, hctx, hw, paid, L, acc, hlo, hhi, hgas, hacc, hstep⟩
    exact ⟨hpc, hctx, hw, paid, L, acc, by omega, by omega, hgas, hacc, hstep⟩
  · refine operator_walk R Rd F B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
    refine (from_check_paid R Rd F (om11_size v) (om11_w40 v) hnd hdepth (by omega) h2
      (by omega)).mono ?_
    rintro r ⟨hpc, hctx, hw, paid, L, acc, hlo, hhi, hgas, hacc, hstep⟩
    exact ⟨hpc, hctx, hw, paid, L, acc, by omega, by omega, hgas, hacc, hstep⟩

theorem to_modify_call {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (hside : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (h : Sh W s [] Memory.empty G 0) (hg : 23971 ≤ G)
    (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧ r.state.world = W ∧
      ∃ L acc, G ≤ L + 21371 ∧ L ≤ G ∧ r.state.machine.gasLeft = L ∧ acc ≤ 2600 ∧
        step r = .ok (.spawn (modifyChild ctx W r.state v L acc)
          ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  refine (to_modify_call_paid R Rd F hside hnd hdepth h hg hG).mono ?_
  rintro r ⟨atCall, actual, world, _, bounds⟩
  exact ⟨atCall, actual, world, bounds⟩

/-- **The bounded grant**: whatever the storage reads and the account access cost, the child
gets at least `except64th (G − 23971)`: at most `21371` of own code to the `CALL` and at most
`2600` for the access. -/
theorem modifyChild_gas_ge {s : Frame.State} {G L acc : Nat} (hlo : G ≤ L + 21371)
    (hacc : acc ≤ 2600) :
    except64th (G - 23971) ≤ (modifyChild ctx W s v L acc).message.gas :=
  except64th_mono (by omega)

/-- The child's grant is at most what was left at the `CALL`. -/
theorem modifyChild_gas_le {s : Frame.State} {L acc : Nat} :
    (modifyChild ctx W s v L acc).message.gas ≤ L := by
  show except64th (L - acc) ≤ L
  unfold except64th
  omega

/-! ### The `CALL` of the manager's `modifyLiquidity`, on a warm manager

The manager is warm where the callback starts: the position manager's `CALL` of `unlock` warmed
it, and the callback is the manager's own child. Then the access costs `100`: the grant is
`except64th (L − 100)`, at least `except64th (G − 21471)`. -/

/-- **The `CALL` step on a warm manager.** As `call_step`, with the manager warm in the frame
state and `100 ≤ L`: the step opens `modifyChild` at the warm access price, `100`. -/
theorem call_step_warm {s : Frame.State} {L : Nat} {m0 : Memory} (R : Req ctx v)
    (h0 : m0.size = 96)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hL : L < 2 ^ 256)
    (h : Sh W s (L.toU256 :: managerWord :: 0x0 :: 0x240 :: 0x164 :: 0x240 :: 0x40 :: callRest v)
      (tm34 m0 v) L 0)
    (warm : managerWord.toAddress ∈ s.accessedAddresses) (hg : 100 ≤ L) :
    step ⟨0x5791, ctx, s⟩ = .ok (.spawn (modifyChild ctx W s v L 100)
      ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  have hs := Sh.call_step_warm (pc := 0x5791) (c := 0) h R.code
    (nextAt_trie (by decide +kernel)) R.fork hnd hdepth
    (by rw [tm34_size m0 v h0]; decide +kernel) warm (by omega) hL
  rw [callMem_calldata m0 v] at hs
  exact hs

/-- From the approval check's end to the `CALL`, with the walk's state there. -/
private theorem from_check_sh {s : Frame.State} {G c : Nat} {m0 : Memory} (R : Req ctx v)
    (Rd : Reads W ctx v) (F : Facts v) (h0 : m0.size = 96)
    (hfp : m0.wordAt (U256.toNat 0x40) = 0x80)
    (h : Sh W s [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      m0 G c)
    (hg : c + 10015 ≤ G) :
    Reach ⟨0x4a44, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧
      ∃ L, G ≤ L + c + 10015 ∧ L + c ≤ G ∧
        Sh W r.state (L.toU256 :: managerWord :: 0x0 :: 0x240 :: 0x164 :: 0x240 :: 0x40 ::
          callRest v) (tm34 m0 v) L 0 := by
  refine tail_walk R Rd F h0 hfp (h.regas (Nat.zero_le _) (Nat.sub_zero _).symm) (by omega)
    fun s' G' hG1 hG2 h' => ?_
  have hL := h'.regas (G' := G' - 10015) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  exact Reach.here ⟨rfl, rfl, G' - 10015, by omega, by omega, hL⟩

/-- From pc `0` to the `CALL`, with the walk's state there (any of the three approval cases). -/
private theorem to_call_sh {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (hside : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (h : Sh W s [] Memory.empty G 0) (hg : 21371 ≤ G) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧
      ∃ L m0, m0.size = 96 ∧ G ≤ L + 21371 ∧ L ≤ G ∧
        Sh W r.state (L.toU256 :: managerWord :: 0x0 :: 0x240 :: 0x164 :: 0x240 :: 0x40 ::
          callRest v) (tm34 m0 v) L 0 := by
  refine to_owner_test R Rd F h (by omega) fun s1 G1 hG1 hG1' h1 => ?_
  rcases hside with B | B | B
  · refine holder_walk R B h1 (by omega) fun s2 h2 => ?_
    refine (from_check_sh R Rd F (hm3_size v) (hm3_w40 v) h2 (by omega)).mono ?_
    rintro r ⟨hpc, hctx, L, hlo, hhi, hsh⟩
    exact ⟨hpc, hctx, L, _, hm3_size v, by omega, by omega, hsh⟩
  · refine approved_walk R Rd B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
    refine (from_check_sh R Rd F (am5_size v) (am5_w40 v) h2 (by omega)).mono ?_
    rintro r ⟨hpc, hctx, L, hlo, hhi, hsh⟩
    exact ⟨hpc, hctx, L, _, am5_size v, by omega, by omega, hsh⟩
  · refine operator_walk R Rd F B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
    refine (from_check_sh R Rd F (om11_size v) (om11_w40 v) h2 (by omega)).mono ?_
    rintro r ⟨hpc, hctx, L, hlo, hhi, hsh⟩
    exact ⟨hpc, hctx, L, _, om11_size v, by omega, by omega, hsh⟩

/-- **From pc `0` to the `CALL` of the manager's `modifyLiquidity`, on a warm manager: at most
`21371` gas of own code, storage priced cold, and a grant of at least `except64th (G − 21471)`.**
As `to_modify_call_paid`, with the manager warm where the frame starts and
`21471 ≤ G < 2^256`: the frame reaches pc `0x5791` as there, and its next step opens
`modifyChild` at the warm access price, `100`. The own steps make no call, so the manager is
still warm at the `CALL`. -/
theorem to_modify_call_paid_warm {s : Frame.State} {G : Nat} (R : Req ctx v)
    (Rd : Reads W ctx v) (F : Facts v) (hside : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (h : Sh W s [] Memory.empty G 0)
    (warm : managerWord.toAddress ∈ s.accessedAddresses) (hg : 21471 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x5791 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.memory.size = 992 ∧ ∃ L, G ≤ L + 21371 ∧ L ≤ G ∧
        r.state.machine.gasLeft = L ∧
        step r = .ok (.spawn (modifyChild ctx W r.state v L 100)
          ⟨.call (U256.toNat 0x240) (U256.toNat 0x40), false⟩ 0x5792) := by
  refine (Reach.warmAddr (to_call_sh R Rd F hside h (by omega)) warm).mono ?_
  rintro ⟨pc, c, st⟩ ⟨⟨hpc, hctx, L, m0, h0, hlo, hhi, hsh⟩, hot⟩
  dsimp only at hpc hctx hsh hot
  subst hpc hctx
  exact ⟨rfl, rfl, hsh.world, (congrArg Memory.size hsh.memory).trans (tm34_size m0 v h0), L,
    hlo, hhi, hsh.gas, call_step_warm R h0 hnd hdepth (by omega) hsh hot (by omega)⟩

/-- **The grant on a warm manager**: at least `except64th (G − 21471)`: at most `21371` of own
code to the `CALL` and `100` for the access. -/
theorem modifyChild_gas_ge_warm {s : Frame.State} {G L : Nat} (hlo : G ≤ L + 21371) :
    except64th (G - 21471) ≤ (modifyChild ctx W s v L 100).message.gas :=
  except64th_mono (by omega)

end Blanc.Lift.UniswapV4.PositionManager.GasCallback

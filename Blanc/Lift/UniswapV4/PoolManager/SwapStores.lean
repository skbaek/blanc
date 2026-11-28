import Blanc.Lift.UniswapV4.PoolManager.SwapKeyAnn
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-!
# Slice 3 (`swap`): every store of the swap entry, attributed by checked abstract interpretation

The run of `swap` (`c236`) from the pool id (`keccak256` of the decoded `PoolKey`) is checked by
`Keys.checkK` against the annotation `swapAnn` (one abstract state per entry it reaches,
117 of the certificate's 238, loop headers and the internal callees of `Pool.swap` included;
the run from the entry itself, `swapEntryAnn`, reaches 120),
decided by kernel evaluation. The checked statement (`swapTail_storeKeysOk`) covers every
`SSTORE` and `TSTORE` along the frame's spine, whether or not the store changes the word, on
every path: the outer loop's iterations, the tick crossings, the hook calls and the exits.

The accepted keys, read in `PoolManager/Layout.lean` words of the pool `pid` names
(`SwapWriteSlot`, `SwapTransientSlot`):

* `slot0`, `feeGrowthGlobal0X128`, `feeGrowthGlobal1X128`, `liquidity` (`poolSlot pid + 0..3`);
* words 1 and 2 (`feeGrowthOutside0/1X128`) of a tick record `ticks[tick]` of that pool;
* `protocolFeesAccrued[currency]` (`keccak(currency, 1)`) of some currency;
* the transient delta slot of some `(target, currency)` and `NonzeroDeltaCount`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys

/-- `SSTORE` keys `swap` may write. -/
def okS (v : SVal) : Bool := okSList.contains v

/-- `TSTORE` keys `swap` may write. -/
def okT (v : SVal) : Bool := okTList.contains v

theorem swapAnn_ok : entriesK cert.prog cert.entries swapAnn okS okT = true := by
  decide +kernel

theorem swapTail_ok : checkK cert.entries swapAnn okS okT swapStart swapTail = true := by
  decide +kernel

/-- `protocolFeesAccrued` mapping slot (`1`). -/
def protocolFeesSlot (currency : U256) : U256 := keccakTwoWords currency 1

/-- Every persistent store `swap` executes, read in the lift-side layout of the pool `pid`. -/
def SwapWriteSlot (pid slot : U256) : Prop :=
  slot = poolSlot pid ∨ slot = poolSlot pid + Nat.toU256 1 ∨ slot = poolSlot pid + Nat.toU256 2 ∨
    slot = poolSlot pid + Nat.toU256 3 ∨
    (∃ (tick : U256) (off : Fin 3), (off = 1 ∨ off = 2) ∧ slot = tickWord (poolSlot pid) tick off) ∨
    (∃ currency : U256, slot = protocolFeesSlot (currency &&& mask160'))
where
  /-- The 160-bit address mask. -/
  mask160' : U256 := Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff

/-- `NonzeroDeltaCount` slot. -/
def nonzeroDeltaCountSlot : U256 :=
  Nat.toU256 0x7d4b3164c6e45b97e7d87b7125a44c5828d005af88f9d751cfd78729c5d99a0b

/-- Every transient store `swap` executes: a currency-delta slot or the nonzero-delta count. -/
def SwapTransientSlot (slot : U256) : Prop :=
  slot = nonzeroDeltaCountSlot ∨
    ∃ target currency : U256,
      slot = keccakTwoWords (target &&& SwapWriteSlot.mask160')
        (currency &&& SwapWriteSlot.mask160')

private theorem and_mask_idem (x : U256) :
    x &&& SwapWriteSlot.mask160' &&& SwapWriteSlot.mask160' = x &&& SwapWriteSlot.mask160' := by
  rcases x with ⟨⟨a3, a2⟩, ⟨a1, a0⟩⟩
  change (⟨⟨a3 &&& 0 &&& 0, a2 &&& 0xffffffff &&& 0xffffffff⟩,
      ⟨a1 &&& 0xffffffffffffffff &&& 0xffffffffffffffff,
        a0 &&& 0xffffffffffffffff &&& 0xffffffffffffffff⟩⟩ : U256) =
    ⟨⟨a3 &&& 0, a2 &&& 0xffffffff⟩, ⟨a1 &&& 0xffffffffffffffff, a0 &&& 0xffffffffffffffff⟩⟩
  simp only [UInt64.and_assoc, UInt64.and_self]

private theorem add_toU256_zero (x : U256) : x + Nat.toU256 0 = x := U256.add_zero x

private theorem six_eq : (6 : U256) = Nat.toU256 6 := rfl
private theorem four_eq : (4 : U256) = Nat.toU256 4 := rfl
private theorem one_eq : (1 : U256) = Nat.toU256 1 := rfl

private theorem poolSlot_eq (pid : U256) : poolSlot pid = keccakTwoWords pid (Nat.toU256 6) := by
  rw [poolSlot, six_eq]

private theorem tickWord_eq (pid t : U256) (off : Fin 3) :
    tickWord (poolSlot pid) t off =
      keccakTwoWords (U256.signextend 2 t) (keccakTwoWords pid (Nat.toU256 6) + Nat.toU256 4) +
        Nat.toU256 off.val := by
  rw [tickWord, tickSlot, poolSlot_eq, four_eq]

private theorem sext2_eq (t : U256) : U256.signextend (Nat.toU256 2) t = U256.signextend 2 t := rfl

/-- The accepted `SSTORE` keys are the swap's write slots. -/
theorem okS_writeSlot {pid w : U256} {H : List Bytes} {v : SVal} (hv : okS v = true)
    (hm : v.Matches pid H w) :
    SwapWriteSlot pid w := by
  simp only [okS, okSList, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [SVal.Matches] at hm
  · obtain ⟨x, y, ⟨z, ⟨u, -, rfl⟩, rfl⟩, rfl, -, rfl⟩ := hm
    refine .inr (.inr (.inr (.inr (.inr ⟨u, ?_⟩))))
    have h := and_mask_idem u
    simp only [SwapWriteSlot.mask160'] at h ⊢
    rw [h, add_toU256_zero, protocolFeesSlot, one_eq]
  · obtain ⟨x, y, rfl, rfl, -, rfl⟩ := hm
    exact .inl (by rw [add_toU256_zero pid, add_toU256_zero, poolSlot_eq])
  · obtain ⟨x, y, rfl, rfl, -, rfl⟩ := hm
    exact .inr (.inl (by rw [add_toU256_zero pid, poolSlot_eq]))
  · obtain ⟨x, y, rfl, rfl, -, rfl⟩ := hm
    exact .inr (.inr (.inl (by rw [add_toU256_zero pid, poolSlot_eq])))
  · obtain ⟨x, y, rfl, rfl, -, rfl⟩ := hm
    exact .inr (.inr (.inr (.inl (by rw [add_toU256_zero pid, poolSlot_eq]))))
  · obtain ⟨x, y, ⟨z, ⟨t, -, rfl⟩, rfl⟩, ⟨p, q, rfl, rfl, -, rfl⟩, -, rfl⟩ := hm
    exact .inr (.inr (.inr (.inr (.inl ⟨U256.signextend 2 t, 1, .inl rfl, by
      rw [add_toU256_zero pid, tickWord_eq, sext2_eq, sext2_eq]; rfl⟩))))
  · obtain ⟨x, y, ⟨z, ⟨t, -, rfl⟩, rfl⟩, ⟨p, q, rfl, rfl, -, rfl⟩, -, rfl⟩ := hm
    exact .inr (.inr (.inr (.inr (.inl ⟨U256.signextend 2 t, 2, .inr rfl, by
      rw [add_toU256_zero pid, tickWord_eq, sext2_eq, sext2_eq]; rfl⟩))))

/-- **Every store the swap run makes from the pool id on is attributed** (`SSTORE` to the pool's
words, `TSTORE` to the delta slots), on the run's whole spine. -/
theorem swapTail_storeKeysOk {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {pid w1 w2 w3 w4 w5 w6 : U256} {rest : List U256} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd swapTail endN)
    (hst : nd.start.state.stack = pid :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: rest)
    (hend : ∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk pid (H ++ P.flatMap nodePre) okS okT mid) :
    StoreKeysOk pid H okS okT nd :=
  SFunc.RunSpine.keys_of_tree swapAnn_ok hs swapTail_ok
    ⟨⟨[pid, w1, w2, w3, w4, w5, w6], rest, hst,
      .cons (add_toU256_zero pid).symm (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial
        (.cons trivial .nil))))))⟩, trivial, trivial⟩ hend

/-- The accepted `TSTORE` keys are the swap's transient slots. -/
theorem okT_transientSlot {pid w : U256} {H : List Bytes} {v : SVal} (hv : okT v = true)
    (hm : v.Matches pid H w) :
    SwapTransientSlot w := by
  simp only [okT, okTList, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | rfl <;> simp only [SVal.Matches] at hm
  · exact .inl hm
  · obtain ⟨x, y, ⟨t, -, rfl⟩, ⟨z, ⟨u, -, rfl⟩, rfl⟩, -, rfl⟩ := hm
    refine .inr ⟨t, u, ?_⟩
    have h := and_mask_idem u
    simp only [SwapWriteSlot.mask160'] at h ⊢
    rw [h, add_toU256_zero]

/-- The hand-off in `SpineSeg` form: every `SSTORE` along the spine from the pool id is a write
slot of that pool. -/
theorem swapTail_spineSeg {nd : Frame.Run.Node} {Q : Frame.Run.Node → Prop}
    {pid w1 w2 w3 w4 w5 w6 : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd swapTail none)
    (hst : nd.start.state.stack = pid :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: rest) :
    SpineSeg (fun w => SwapWriteSlot pid (SStoreKey w)) Q nd none := by
  have hk := swapTail_storeKeysOk (H := []) hs hst (fun _ h => by cases h)
  refine ⟨fun _ w hw hss => ?_, fun _ h => by cases h⟩
  obtain ⟨_, _, _, hkw⟩ := hk.keyOk_of_mem hw
  obtain ⟨v, hv, hm⟩ := hkw.1 hss.1
  exact okS_writeSlot hv hm

/-- Every `SSTORE` key is accepted by the transient-store run. -/
def anyKey (_ : SVal) : Bool := true

theorem swapEntryAnn_ok : entriesK cert.prog cert.entries swapEntryAnn anyKey okT = true := by
  decide +kernel

theorem swapEntry_ok :
    checkK cert.entries swapEntryAnn anyKey okT ⟨[.top], .top, .top⟩ t_04ff_c236 = true := by
  decide +kernel

/-- **Every transient store along any run of the `swap` entry (`c236`) writes a currency-delta
slot or the nonzero-delta count**, on the run's whole spine (the hook calls, the loop and the
settlement of the deltas included), whether or not it changes the slot. -/
theorem swapEntry_transient_stores_attributed {nd : Frame.Run.Node}
    {sel : U256} {rest : List U256} (hs : SFunc.RunSpine cert nd t_04ff_c236 none)
    (hst : nd.start.state.stack = sel :: rest) :
    ∀ w ∈ Frame.Run.spine nd.run,
      w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
        SwapTransientSlot (w.start.state.stack.headD 0) := by
  have hk := SFunc.RunSpine.keys_of_tree (B := 0) (H := []) swapEntryAnn_ok hs swapEntry_ok
    ⟨⟨[sel], rest, hst, .cons trivial .nil⟩, trivial, trivial⟩ (fun _ h => by cases h)
  intro w hw hop
  obtain ⟨_, _, _, hkw⟩ := hk.keyOk_of_mem hw
  obtain ⟨v, hv, hm⟩ := hkw.2 hop
  exact okT_transientSlot hv hm

/-! ### The dispatcher with `swap`'s selector, for transient stores -/

theorem swapDispatchAnn_ok :
    entriesK cert.prog cert.entries swapDispatchAnn anyKey okT = true := by
  decide +kernel

theorem dispatchTail_ok :
    checkK cert.entries swapDispatchAnn anyKey okT dispatchStart dispatchTail = true := by
  decide +kernel

/-- Every transient store from the dispatcher's selector on, with `swap`'s selector, writes a
currency-delta slot or the nonzero-delta count. -/
theorem dispatchTail_transient {nd : Frame.Run.Node} {a : U256} {rest : List U256}
    {H : List Bytes} (hs : SFunc.RunSpine cert nd dispatchTail none)
    (hst : nd.start.state.stack = Nat.toU256 0xf3cd914c :: a :: rest) :
    StoreKeysOk 0 H anyKey okT nd :=
  SFunc.RunSpine.keys_of_tree swapDispatchAnn_ok hs dispatchTail_ok
    ⟨⟨[Nat.toU256 0xf3cd914c, a], rest, hst, .cons rfl (.cons trivial .nil)⟩, trivial, trivial⟩
    (fun _ h => by cases h)

/-! ### The outer swap loop: header `c190` (pc `0x4ad3`), back edge `c103` (pc `0x4dfc`)

The `while` of `Pool.swap` tests its condition at entry `c190` (pc `0x4ad3`): the remaining amount,
then (through `c89`) the price limit. The bitmap search `nextInitializedTickWithinOneWord` is
inlined in `c89`'s trees and ends by `JUMP`ing through `c113` (pc `0x53bb`) to `c91`
(pc `0x4bc9`), where the step continues (the tick clamp, then `getSqrtPriceAtTick`, `c164`). The
step ends by `c103`'s `JUMP` back to `c190`. That `c103`'s and `c113`'s are the only jumps to
`c190` and `c91` is the producer's inventory, not a theorem; the statements below do not depend
on it. The annotation of `c190` is the store-key loop invariant the checker proves repeatable:
at each arrival at the header the pool's base slot `keccak(pid, 6)` sits at word 10 of the
12-word frame (2026-11-28 review, MINOR-4: this is an invariant of store keys only, not the
G-slice iteration). -/

/-- The checked store-key invariant at the loop header `c190`. -/
def loopHeaderAnn : KState := (swapAnn.getD 190 none).getD ⟨[], .top, .top⟩

theorem loopHeaderAnn_entry : swapAnn[190]? = some (some loopHeaderAnn) := by decide +kernel

theorem loopHeaderAnn_pool_word :
    loopHeaderAnn.stk.length = 12 ∧
      loopHeaderAnn.stk[10]? = some (.hash (.base (Nat.toU256 0)) (.const (Nat.toU256 6)) 0) := by
  decide +kernel

theorem loopHeader_ok : checkK cert.entries swapAnn okS okT loopHeaderAnn t_4ad3_c190 = true := by
  decide +kernel

/-- **Every store made from the loop header on, through every further iteration and the exit,
is attributed**, for any state the header invariant describes. -/
theorem swapLoop_header_stores_attributed {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {pid : U256} {H : List Bytes} (hs : SFunc.RunSpine cert nd t_4ad3_c190 endN)
    (hm : loopHeaderAnn.Matches pid H nd.start.state)
    (hend : ∀ mid, endN = some mid → ∀ P, Frame.Run.spine nd.run = P ++ Frame.Run.spine mid.run →
      StoreKeysOk pid (H ++ P.flatMap nodePre) okS okT mid) :
    StoreKeysOk pid H okS okT nd :=
  SFunc.RunSpine.keys_of_tree swapAnn_ok hs loopHeader_ok hm hend

/-- The checked store-key state at `c91`, after the bitmap search: the pool base at word 21 of
23, and the scratch word `0x20` holding the bitmap mapping slot `keccak(pid, 6) + 5`. -/
def bitmapJoinAnn : KState := (swapAnn.getD 91 none).getD ⟨[], .top, .top⟩

theorem bitmapJoinAnn_words :
    bitmapJoinAnn.stk[21]? = some (.hash (.base (Nat.toU256 0)) (.const (Nat.toU256 6)) 0) ∧
      bitmapJoinAnn.m1 = .hash (.base (Nat.toU256 0)) (.const (Nat.toU256 6)) (Nat.toU256 5) := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager

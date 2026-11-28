import Blanc.Lift.UniswapV4.PoolManager.SwapPoolTrace

/-! # The outer swap prepares the five words passed to Pool.swap -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.CL

/-- The ABI struct written by the caller for Pool.swap. -/
def outerSwapMemory (M : Memory) (ptr amount spacing direction limit fee : U256) : Memory :=
  let m := M.write ptr.toNat amount.toBytes
  let m := m.write (ptr + Bytes.toU256 [32]).toNat spacing.toBytes
  let m := m.write (ptr + Bytes.toU256 [64]).toNat direction.toBytes
  let m := m.write (ptr + Bytes.toU256 [96]).toNat limit.toBytes
  m.write (ptr + Bytes.toU256 [128]).toNat ((Bytes.toU256 [255,255,255]).and fee).toBytes

/-- The input currency selected by the direction word in the original public swap parameters. -/
def outerInputCurrency (M : Memory) (keyPtr original : U256) : U256 :=
  (if M.wordAt original.toNat ≠ 0 then M.wordAt keyPtr.toNat
   else M.wordAt (keyPtr + Bytes.toU256 [32]).toNat).and mask160W

/-- The exact call to c154 after writing the effective amount, spacing, direction, price
limit and fee override. The selected input currency remains in the outer caller's stack. -/
theorem outerSwap_prepare [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World} {P Q : Frame.Run.Node → Prop}
    {amount spacing dir limit fee base w6 w7 w8 ptr keyPtr w11 w12 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_0685_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = amount :: spacing :: dir :: limit :: fee :: base :: w6 :: w7 ::
      w8 :: ptr :: keyPtr :: w11 :: w12 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let N := outerSwapMemory M ptr amount spacing dir limit fee
      ∀ nx, SFunc.RunSpine cert nx (.callNext 154 t_06db_c236) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x49,0x59] :: base :: ptr :: Bytes.toU256 [0x06,0xdb] ::
        w11 :: Bytes.toU256 [255,255,255] :: original :: outerInputCurrency N keyPtr original :: w6 :: w7 :: w8 ::
        Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: w12 :: Bytes.toU256 [32] :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  let N := outerSwapMemory M ptr amount spacing dir limit fee
  dsimp only [t_0685_c236] at hs
  step_w_all
  norm_stack hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    dsimp only [t_06be_c236] at hs
    step_w_all
    norm_stack hst
    refine k nx hs hc ?_ hm hw
    have hd : N.wordAt original.toNat ≠ 0 := (flag_eq_zero _).mp hz
    rw [outerInputCurrency, ite_eq_left hd]
    exact hst
  · intro nx hn hs hc hst hm hw
    dsimp only [t_0800_c236] at hs
    step_w_all
    norm_stack hst
    refine k nx hs hc ?_ hm hw
    have hd : N.wordAt original.toNat = 0 := (flag_ne_zero _).mp hn
    rw [outerInputCurrency, ite_eq_right (not_not_intro hd)]
    exact hst

/-- Reading the populated struct recovers the effective model parameters and tick spacing.
All words already allocated below the struct retain their values, including the free pointer. -/
theorem outerSwapMemory_reads {M : Memory} {ptr amount spacing dir limit fee : U256}
    (fit : ptr.toNat + 160 < 2^64) :
    let N := outerSwapMemory M ptr amount spacing dir limit fee
    swapEntryParams N ptr = ⟨amount.toInt, decide (dir ≠ 0), limit.toNat % 2^160, fee.toNat % 2^24⟩ ∧
      N.wordAt (ptr.toNat + 32) = spacing ∧ ∀ j, j + 32 ≤ ptr.toNat → N.wordAt j = M.wordAt j := by
  have a32 := addrB (p := ptr) (bs := [32]) (n := 32) (by decide) (by omega)
  have a64 := addrB (p := ptr) (bs := [64]) (n := 64) (by decide) (by omega)
  have a96 := addrB (p := ptr) (bs := [96]) (n := 96) (by decide) (by omega)
  have a128 := addrB (p := ptr) (bs := [128]) (n := 128) (by decide) (by omega)
  have feeWord : ((Bytes.toU256 [255,255,255]).and fee).toNat = fee.toNat % 2^24 := by
    rw [U256.toNat_and, Nat.and_comm, show (Bytes.toU256 [255,255,255]).toNat = 2^24 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  dsimp only [outerSwapMemory, swapEntryParams]
  rw [a32, a64, a96, a128]
  refine ⟨?_, ?_, fun j hj => ?_⟩ <;>
    simp (disch := omega) only [Memory.wordAt_write_self, wordAt_write_ne, feeWord]


/-- On return from beforeSwap, the manager reads the caller's key and price limit, allocates
the internal parameter struct, and reaches the code that populates it. -/
theorem outerSwap_afterHook [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World} {P Q : Frame.Run.Node → Prop}
    {fee w1 amount w3 w4 base limitPtr keyPtr w8 w9 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_064e_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      fee :: w1 :: amount :: w3 :: w4 :: base :: limitPtr :: keyPtr :: w8 :: w9 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let ptr := M.wordAt 64
      let spacing := U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)
      let dir := ((M.wordAt original.toNat).eqCheck 0).eqCheck 0
      let limit := mask160W.and (M.wordAt limitPtr.toNat)
      ∀ nx, SFunc.RunSpine cert nx t_0685_c236 endN → nx.start.context = ctx →
      nx.start.state.stack = amount :: spacing :: dir :: limit :: fee :: base :: w3 :: w4 ::
        w1 :: ptr :: keyPtr :: w8 :: w9 :: original :: rest →
      nx.start.state.memory.ByteEq (M.write 64 (ptr + Nat.toU256 160).toBytes) →
      nx.start.state.world = W → ptr.toNat + 160 < 2^64 → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  let ptr := M.wordAt 64
  dsimp only [t_064e_c236] at hs
  step_w_all
  norm_stack hst
  refine cpsW_callNext nw_ok hs hc hst hm hw
    (fun nx g ek hg hs hc hst hm => by
      rw [show cert.prog[153]? = some t_2e12_c153 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c153_spec hs hc hst hm)
    (fun _ mid _ _ _ _ _ _ hc hpost hw hs => ?_)
  obtain ⟨hst, hm, hlo, hhi⟩ := hpost
  refine k mid hs hc hst hm hw ?_
  change ptr.toNat ≤ (ptr + Nat.toU256 160).toNat at hlo
  change (ptr + Nat.toU256 160).toNat < 2^64 at hhi
  rw [toNat_add_toU256 _ (by decide)] at hlo hhi
  have := U256.toNat_lt ptr
  change ptr.toNat + 160 < 2^64
  omega


end Blanc.Lift.UniswapV4.PoolManager

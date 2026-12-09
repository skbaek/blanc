import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge
import Blanc.Lift.UniswapV4.PoolManager.SwapEntrySlice
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Jaune.KeccakSpec

/-!
# The slice store attributions, over the statement's slots

Corollaries of slice 3's `swap_spine_stores_attributed` / `swap_kept_store_attributed`
(`SwapWriteSlot`) and slice 1's `modifyLiquidity_spine_stores_attributed`
(`ModifyLiquidityWriteSlot`), each store key read as a `Blanc.V4` slot
(`LayoutBridge.lean`): words of `poolBase`, of a `tickPre` record, of a `positionPre` record, a
`bitmapPre` word, or a `feesPre` word. The slice theorems are unchanged.

The calldata key is read at the contract's widths (`PoolKey.toV4`, which is the statement's
`calldataKey`); the restatement needs the key **in width** (`PoolKey.InWidth`: a `uint24` fee
word and a sign-extended `int24` spacing word), since the lift's `poolId` hashes the raw words.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-! ### Calldata -/

private theorem takeD_eq_take_append (n : Nat) (xs : Bytes) (d : UInt8) :
    List.takeD n xs d = (xs ++ List.replicate n d).take n := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.takeD_length, List.length_take, List.length_append, List.length_replicate]
    omega
  intro i h1 h2
  rw [Jaune.Keccak.FIPS.takeD_getElem', List.getElem_take, List.getElem_append]
  rw [List.takeD_length] at h1
  split
  · rename_i h; rw [List.getD_eq_getElem _ _ h]
  · rename_i h; rw [List.getElem_replicate, List.getD_eq_default _ _ (by omega)]

private theorem ofInt_val (t : Int) : (V4.TickIndex.ofInt t).val = Blanc.CL.wrapI 24 t := rfl

private theorem tickOf_val (x : U256) : (tickOf x).val = (U256.signextend 2 x).toInt := rfl

private theorem v4Key_ext {a b : V4.PoolKey} (h0 : a.currency0 = b.currency0)
    (h1 : a.currency1 = b.currency1) (h2 : a.fee.val = b.fee.val)
    (h3 : a.tickSpacing = b.tickSpacing) (h4 : a.hooks = b.hooks) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  simp only at h0 h1 h2 h3 h4
  subst h0 h1 h3 h4
  rw [Fin.ext h2]

/-- The lift's calldata word at `4 + 32 j` is the statement's `j`-th ABI word. -/
theorem calldataWord_eq (cd : Bytes) (j : Nat) :
    (calldataWord cd (4 + 32 * j)).toNat = Blanc.Chain.calldataWord cd j := by
  rw [calldataWord, Blanc.Chain.calldataWord, List.sliceD, takeD_eq_take_append]

/-- **The calldata key**: the key of a `swap` call, read at the contract's widths, is the
statement's `calldataKey` (no width premise: both truncate). -/
theorem calldataKey_eq_toV4 {cd : Bytes} {key : PoolKey} (h : SwapCall cd key) :
    V4.calldataKey cd 0 = key.toV4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have e0 : (calldataWord cd 0x04).toNat = Blanc.Chain.calldataWord cd 0 := calldataWord_eq cd 0
  have e1 : (calldataWord cd 0x24).toNat = Blanc.Chain.calldataWord cd 1 := calldataWord_eq cd 1
  have e2 : (calldataWord cd 0x44).toNat = Blanc.Chain.calldataWord cd 2 := calldataWord_eq cd 2
  have e3 : (calldataWord cd 0x64).toNat = Blanc.Chain.calldataWord cd 3 := calldataWord_eq cd 3
  have e4 : (calldataWord cd 0x84).toNat = Blanc.Chain.calldataWord cd 4 := calldataWord_eq cd 4
  rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3; rw [h4] at e4
  apply v4Key_ext
  · simp only [V4.calldataKey, PoolKey.toV4]
    rw [← e0, wordAddr_eq_toAddress, toAddress_toU256]
  · simp only [V4.calldataKey, PoolKey.toV4]
    rw [Nat.zero_add, ← e1, wordAddr_eq_toAddress, toAddress_toU256]
  · simp only [V4.calldataKey, PoolKey.toV4]
    rw [Nat.zero_add, ← e2, bits, Nat.pow_zero, Nat.div_one]
  · simp only [V4.calldataKey, PoolKey.toV4]
    apply Subtype.ext
    rw [ofInt_val, tickOf_val, Nat.zero_add, ← e3, toInt_signextend_two, bits, Nat.pow_zero,
      Nat.div_one, Int.natCast_emod, Int.natCast_pow]
    exact wrapI24_emod _
  · simp only [V4.calldataKey, PoolKey.toV4]
    rw [Nat.zero_add, ← e4, wordAddr_eq_toAddress, toAddress_toU256]

/-! ### `swap` (slice 3) -/

/-- The persistent slots `swap` may write, as the statement names them: `slot0`, the two global
fee growths and the liquidity of pool `k`, an outside growth of one of its tick records, or a
protocol-fees word. -/
def V4SwapWriteSlot (k : V4.PoolKey) (s : Nat) : Prop :=
  s = V4.poolBase k ∨ s = (V4.poolBase k + 1) % 2 ^ 256 ∨ s = (V4.poolBase k + 2) % 2 ^ 256 ∨
    s = (V4.poolBase k + 3) % 2 ^ 256 ∨
    (∃ (t : V4.TickIndex) (j : Nat), (j = 1 ∨ j = 2) ∧ s = hashSlot (V4.tickPre k t) j) ∨
    (∃ c : Address, s = hashSlot (V4.feesPre c) 0)

theorem mask160'_eq : SwapWriteSlot.mask160' = mask160 := by decide

/-- The protocol-fees slot of a masked word is the statement's slot of its address. -/
theorem protocolFeesSlot_eq (currency : U256) :
    (protocolFeesSlot (currency &&& SwapWriteSlot.mask160')).toNat =
      hashSlot (V4.feesPre currency.toAddress) 0 := by
  rw [protocolFeesSlot, mask160'_eq, mask160_and_toAddress_toU256, feesSlot_eq]

/-- A lift `swap` write slot of an in-width key is a statement `swap` slot of its reading. -/
theorem SwapWriteSlot.toV4 {key : PoolKey} (hw : key.InWidth) {slot : U256}
    (h : SwapWriteSlot (poolId key) slot) : V4SwapWriteSlot key.toV4 slot.toNat := by
  have hb : poolSlot (poolId key) = liftBase key.toV4 := by rw [liftBase, ofV4_toV4 hw]
  unfold SwapWriteSlot at h
  rw [hb] at h
  rcases h with rfl | rfl | rfl | rfl | ⟨tick, off, hoff, rfl⟩ | ⟨c, rfl⟩
  · exact .inl (poolBase_eq _).symm
  · exact .inr (.inl (poolBase_add _ (by decide)).symm)
  · exact .inr (.inr (.inl (poolBase_add _ (by decide)).symm))
  · exact .inr (.inr (.inr (.inl (poolBase_add _ (by decide)).symm)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨tickOf tick, off.val,
      hoff.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl), tickWord_eq _ _ _⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨c.toAddress, protocolFeesSlot_eq c⟩))))

/-- **Slice 3 over the statement's slots**: every in-frame persistent `SSTORE` along a stopping
`swap` frame whose calldata key is in width writes a `V4SwapWriteSlot` of the key's reading. -/
theorem swap_spine_stores_attributed_v4 {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) {key : PoolKey}
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall r.context.calldata key) (hw : key.InWidth)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      V4SwapWriteSlot (V4.calldataKey r.context.calldata 0) (SStoreKey w).toNat := by
  intro w hw' hs
  rw [calldataKey_eq_toV4 hcall]
  exact (swap_spine_stores_attributed hcode hpc hstops hst0 hsel hcall t w hw' hs).toV4 hw

/-- Slice 3's kept stores over the statement's slots. -/
theorem swap_kept_store_attributed_v4 (root : TopLevel.Execution)
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits root.run) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    (hst0 : v₀.node.start.state.stack = []) {key : PoolKey}
    (hsel : calldataWord v₀.node.start.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall v₀.node.start.context.calldata key) (hw : key.InWidth)
    {target : Address} (s : FrameStore root.run target) (hkept : s.Kept root)
    (hpath : s.path = v₀.path) :
    V4SwapWriteSlot (V4.calldataKey v₀.node.start.context.calldata 0) s.key.toNat := by
  rw [calldataKey_eq_toV4 hcall]
  exact (swap_kept_store_attributed root hv₀ hfs₀ hcode hpc hst0 hsel hcall s hkept hpath).toV4 hw

/-! ### `modifyLiquidity` (slice 1) -/

/-- The persistent slots `modifyLiquidity` may write, as the statement names them: a word of
position `p`'s record, of its lower or upper tick's record, a bitmap word of its pool, or the
pool's liquidity. -/
def V4ModifyLiquidityWriteSlot (p : V4.Pos) (s : Nat) : Prop :=
  (∃ j < 3, s = hashSlot (V4.positionPre p) j) ∨
    (∃ j < 3, s = hashSlot (V4.tickPre p.key p.lo) j) ∨
    (∃ j < 3, s = hashSlot (V4.tickPre p.key p.hi) j) ∨
    (∃ pos : Int, s = hashSlot (V4.bitmapPre p.key pos) 0) ∨
    s = (V4.poolBase p.key + 3) % 2 ^ 256

/-- A lift `modifyLiquidity` write slot of an in-width key is a statement slot of the position's
reading. -/
theorem ModifyLiquidityWriteSlot.toV4 {key : PoolKey} (hw : key.InWidth) {owner : Address}
    {tickLower tickUpper salt slot : U256}
    (h : ModifyLiquidityWriteSlot (poolSlot (poolId key)) owner tickLower tickUpper salt slot) :
    V4ModifyLiquidityWriteSlot (toPos key.toV4 owner tickLower tickUpper salt) slot.toNat := by
  have hb : poolSlot (poolId key) = liftBase key.toV4 := by rw [liftBase, ofV4_toV4 hw]
  unfold ModifyLiquidityWriteSlot at h
  rw [hb] at h
  rcases h with ⟨off, rfl⟩ | ⟨off, rfl⟩ | ⟨off, rfl⟩ | ⟨wp, rfl⟩ | rfl
  · exact .inl ⟨off.val, off.isLt, positionWord_eq _ _ _ _ _ _⟩
  · exact .inr (.inl ⟨off.val, off.isLt, tickWord_eq _ _ _⟩)
  · exact .inr (.inr (.inl ⟨off.val, off.isLt, tickWord_eq _ _ _⟩))
  · exact .inr (.inr (.inr (.inl ⟨wp.toInt, tickBitmapSlot_eq _ _⟩)))
  · exact .inr (.inr (.inr (.inr (poolLiquiditySlot_eq _))))

/-- **Slice 1 over the statement's slots**: every in-frame persistent `SSTORE` along a stopping
`modifyLiquidity` frame whose key is in width writes a `V4ModifyLiquidityWriteSlot` of the
caller's position, read at the contract's widths. -/
theorem modifyLiquidity_spine_stores_attributed_v4 {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params) (hw : key.InWidth)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      V4ModifyLiquidityWriteSlot
        (toPos key.toV4 r.context.caller params.tickLower params.tickUpper params.salt)
        (SStoreKey w).toNat :=
  fun w hw' hs =>
    (modifyLiquidity_spine_stores_attributed hcode hpc hstops hn hst0 hcall t w hw' hs).toV4 hw

end Blanc.Lift.UniswapV4.PoolManager

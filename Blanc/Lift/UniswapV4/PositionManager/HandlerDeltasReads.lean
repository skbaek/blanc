import Blanc.Lift.UniswapV4.PositionManager.HandlerMemKeep
import Blanc.Lift.UniswapV4.PositionManager.HandlerFmp

/-! # The two manager reads of `increaseLiquidityFromDeltas` keep the free-memory pointer

Row B2f of goal `blanc-uniswap-line-v1`, family (C). Before it computes its liquidity,
`increaseLiquidityFromDeltas` reads the pool's `slot0` (`0x5264`, entry 297: the pool id's hash
through `0x4bbf`, then a `STATICCALL` of the manager's `extsload`) and each currency's delta
(`0x4ddd`, entry 299, through `0x4e49`: a `STATICCALL` of `exttload`). `slot0S` and `deltaS` walk
them from the check's node, as `HandlerFmp.liquidityS` walks the liquidity read: they store nothing,
their one message is a static call whose data begins with the selector's first byte (`0x1e`,
`0xf1`; `SendsSafe`), and they keep `FmpOk`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp

/-- The two scratch words below `0x40` keep the word at `0x40`. -/
theorem scratch_wordAt (M : Memory) (a b : U256) :
    ((M.write 0 a.toBytes).write 32 b.toBytes).wordAt 0x40 = M.wordAt 0x40 := by
  rw [Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 32 _ _ b.toBytes
    (Or.inl (by rw [U256.length_toBytes]))),
    Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 0 _ _ a.toBytes
    (Or.inl (by rw [U256.length_toBytes]; decide)))]

/-- A read preserves the allocated region above the allocator's scratch and the free-memory
pointer can only grow. -/
structure AllocatedMemoryKept (before after : Memory) : Prop where
  grew : (before.wordAt 0x40).toNat ≤ (after.wordAt 0x40).toNat
  bytes : after.AgreeOn 0x60 (before.wordAt 0x40).toNat before

theorem AllocatedMemoryKept.trans {a b c : Memory}
    (ab : AllocatedMemoryKept a b) (bc : AllocatedMemoryKept b c) :
    AllocatedMemoryKept a c :=
  ⟨ab.grew.trans bc.grew, (bc.bytes.mono (Nat.le_refl _) ab.grew).trans ab.bytes⟩

theorem AllocatedMemoryKept.allocate {M : Memory} {n : U256}
    (grew : (M.wordAt 0x40).toNat ≤ n.toNat) :
    AllocatedMemoryKept M (M.write 0x40 n.toBytes) :=
  ⟨by rw [Memory.wordAt_write_self]; exact grew,
    Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]))⟩

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- The returning read also preserves previously allocated bytes. -/
theorem slot0Keeping {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a1 a2 ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_5264_c297 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a1 :: a2 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v0 v1 v2 v3 : U256) (M' : Memory), ek = some mid →
      mid.start.context = F.start.context → mid.start.state.stack = v0 :: v1 :: v2 :: v3 :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → AllocatedMemoryKept M M' →
      SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_5264_c297] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[228]? = some t_4bbf_c228 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4bbf_c228] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  clear * - rules safe k hs hc hst hm hw lo hi hx cont M
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hx] at hst hm
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound _
  have hx32 := (fmp_add_ge lo hi (show (Bytes.toU256 [32]).toNat < 2 ^ 64 by decide)).2
  have hx64 := (fmp_add_ge lo hi (show (Bytes.toU256 [64]).toNat < 2 ^ 64 by decide)).2
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_2563_c228] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  obtain ⟨M2, hm, e2, b2⟩ : ∃ M2, mid.start.state.memory.ByteEq M2 ∧ M2.wordAt 0x40 = n ∧
      AllocatedMemoryKept M M2 := by
    refine ⟨_, hm, by fmp_simp, ?_⟩
    constructor
    · rw [hx]
      fmp_simp
      exact above
    · intro j low high
      rw [hx] at high
      rw [hx32, hx64]
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_lt high, Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le high (Nat.le_add_right ..)),
        Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le high (Nat.le_add_right ..))]
  have lo2 : 0x80 ≤ n.toNat := by omega
  clear * - rules safe k hs hc hst hm hw lo2 bound e2 b2 M
  show SAhead F g S C mid ek
  dsimp only [t_527b_c297] at hs
  step_spine_all
  simp only [List.set] at hst
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, e2] at hst hm
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  refine SAhead.staticcallSafe rules safe hs hc hst hm
    (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst _ hm
  have hw : nx.start.state.world = nx.start.state.world := rfl
  obtain ⟨M4, hm, e4, b4⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ M4.wordAt 0x40 = n ∧
      AllocatedMemoryKept M2 M4 := by
    refine ⟨_, hm, by fmp_simp; exact e2, ?_⟩
    constructor
    · fmp_simp
      exact Nat.le_refl _
    · intro j low high
      rw [e2] at high
      have hn4 := (fmp_add_ge lo2 bound (show (Bytes.toU256 [4]).toNat < 2 ^ 64 by decide)).2
      rw [hn4]
      rw [Memory.byteAt_write_of_lt high,
        Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le high (Nat.le_add_right ..)),
        Memory.byteAt_write_of_lt high]
  have f4 : FmpOk M4 := by rw [FmpOk, e4]; exact ⟨lo2, bound⟩
  clear * - k hs hc hst hm hw f4 lo2 e4 b2 b4 M M2
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13c9_c297] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[314]? = some t_23fe_c314 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_52b6_c297] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_52bc_c48] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ _ _ _ same hc hst hm f4 (b2.trans b4)
  intro nx _ hs hc hst hm hw
  dsimp only [t_52e2_c297] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_52f3_c297] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine allocS hs hc hst hm hw ?_
    intro mid n5 same hc hst hm hw above5 bound5 _
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_2f7a_c297] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine decodeWordS hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_52fc_c297] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[48]? = some t_52bc_c48 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_52bc_c48] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ _ _ _ same hc hst hm (FmpOk.set (by omega) bound5)
      (b2.trans (b4.trans (AllocatedMemoryKept.allocate (e4.symm ▸ above5))))
  intro nx _ hs hc hst hm hw
  dsimp only [t_2f86_c297] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_2f70_c143] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n5 same hc hst hm hw above5 bound5 _
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_2f7a_c143] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine decodeWordS hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_52fc_c297] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[48]? = some t_52bc_c48 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_52bc_c48] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  simp only [List.set] at hst
  exact k mid _ _ _ _ _ same hc hst hm (FmpOk.set (by omega) bound5)
    (b2.trans (b4.trans (AllocatedMemoryKept.allocate (e4 ▸ above5))))

/-- **The `slot0` read at `0x5264`, from the check's node**: it keeps `FmpOk`; its one message is a
static call of the manager's `extsload` (`0x1e2eaeaf`), whose data begins with `0x1e`. -/
theorem slot0S {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a1 a2 ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_5264_c297 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a1 :: a2 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v0 v1 v2 v3 : U256) (M' : Memory), ek = some mid →
      mid.start.context = F.start.context → mid.start.state.stack = v0 :: v1 :: v2 :: v3 :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → SAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  slot0Keeping rules safe fmp hs hc hst hm hw
    (fun mid v0 v1 v2 v3 M' same hc hst hm fmp _ => k mid v0 v1 v2 v3 M' same hc hst hm fmp)

/-- The returning read also preserves previously allocated bytes. -/
theorem deltaKeeping {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4ddd_c299 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid →
      mid.start.context = F.start.context → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → AllocatedMemoryKept M M' →
      SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_4ddd_c299] at hs
  step_spine_all
  apply cpsPre_contextWord (by decide) (word := fun cx => cx.recipient.toU256) step_address hs hc hst hm hw
  intro nx hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[307]? = some t_4e49_c307 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4e49_c307] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  clear * - rules safe k hs hc hst hm hw lo hi hx cont M
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, show (Bytes.toU256 []).toNat = 0 from rfl,
    show (Bytes.toU256 [32]).toNat = 32 from rfl, scratch_wordAt, hx] at hst
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, show (Bytes.toU256 []).toNat = 0 from rfl,
    show (Bytes.toU256 [32]).toNat = 32 from rfl, scratch_wordAt, hx] at hm
  obtain ⟨M1, hm, e1, h1, b1⟩ : ∃ M1, nx.start.state.memory.ByteEq M1 ∧ M1.wordAt 0x40 = x ∧
      SafeHead (M1.byteAt x.toNat) ∧ AllocatedMemoryKept M M1 := by
    refine ⟨_, hm, by fmp_simp; exact hx, by unfold SafeHead; head_simp; decide +kernel, ?_⟩
    constructor
    · rw [hx]
      fmp_simp
      rw [hx]
    · intro j low high
      rw [hx] at high
      have hx4 := (fmp_add_ge lo hi (show (Bytes.toU256 [4]).toNat < 2 ^ 64 by decide)).2
      rw [hx4]
      rw [Memory.byteAt_write_of_lt (Nat.lt_of_lt_of_le high (Nat.le_add_right ..)),
        Memory.byteAt_write_of_lt high, Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
  clear * - rules safe k hs hc hst hm hw lo hi e1 h1 cont b1 M
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek'
  refine SAhead.staticcallSafe rules safe hs hc hst hm (Or.inr h1) ?_
  intro nx flag bytes hs hc hst _ hm
  have hw : nx.start.state.world = nx.start.state.world := rfl
  obtain ⟨M4, hm, e4, b4⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ M4.wordAt 0x40 = x ∧
      AllocatedMemoryKept M1 M4 := by
    refine ⟨_, hm, by fmp_simp; exact e1, ?_⟩
    constructor
    · fmp_simp
      exact Nat.le_refl _
    · intro j low high
      rw [e1] at high
      exact Memory.byteAt_write_of_lt high
  have f4 : FmpOk M4 := by rw [FmpOk, e4]; exact ⟨lo, hi⟩
  clear * - k hs hc hst hm hw f4 lo cont b1 b4 M M1 e4
  show SAhead F g S C nx ek'
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13c9_c307] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[231]? = some t_23fe_c231 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4e9e_c307] at hs
  step_spine_all
  -- after 307 returns: the sign check of `0x4e08`
  have tail : ∀ mid (v : U256) (M' : Memory), ek' = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v :: a :: ret :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → AllocatedMemoryKept M M' →
      SAhead F g S C mid ek := by
    intro mid v M' same hc hst hm f' kept
    have hs := cont mid same
    have hw : mid.start.state.world = mid.start.state.world := rfl
    clear cont same
    dsimp only [t_4e08_c299] at hs
    show SAhead F g S C mid ek
    step_spine_all
    refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_4e11_c299] at hs
      show SAhead F g S C nx ek
      step_spine_all
      refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
      intro mid same hc hst hm _
      simp only [List.set] at hst
      exact k mid _ _ same hc hst hm f' kept
    · intro nx _ hs _ _ _ _
      exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  clear * - tail hs hc hst hm hw f4 lo b1 b4 M M1 e4
  refine cpsPre_branchTo (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4ea4_c307] at hs
    show SAhead F g S C nx ek'
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact tail mid _ _ same hc hst hm f4 (b1.trans b4)
  intro nx g' _ hg hs hc hst hm hw
  cases Option.some.inj (hg.symm.trans (show cert.prog[47]? = some t_4c46_c47 from rfl))
  dsimp only [t_4c46_c47] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek'
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4c56_c47] at hs
    show SAhead F g S C nx ek'
    step_spine_all
    refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx e2 _ _ hs hc hst hm hw cont
    refine allocS hs hc hst hm hw ?_
    intro mid n5 same hc hst hm hw above5 bound5 _
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek'
    dsimp only [t_2f7a_c47] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
    intro nx e2 _ _ hs hc hst hm hw cont
    refine decodeWordS hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek'
    dsimp only [t_0339_c2] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact tail mid _ _ same hc hst hm (FmpOk.set (by omega) bound5)
      (b1.trans (b4.trans (AllocatedMemoryKept.allocate (e4.symm ▸ above5))))
  intro nx _ hs hc hst hm hw
  dsimp only [t_2f86_c47] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek'
  step_spine_all
  refine SAhead.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw ?_
  intro nx e2 _ _ hs hc hst hm hw cont
  dsimp only [t_2f70_c143] at hs
  show SAhead F g S C nx e2
  step_spine_all
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx e3 _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n5 same hc hst hm hw above5 bound5 _
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid e2
  dsimp only [t_2f7a_c143] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine decodeWordS hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek'
  dsimp only [t_0339_c2] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  simp only [List.set] at hst
  exact tail mid _ _ same hc hst hm (FmpOk.set (by omega) bound5)
    (b1.trans (b4.trans (AllocatedMemoryKept.allocate (e4.symm ▸ above5))))

/-- **The currency-delta read at `0x4ddd`, from the check's node**: it keeps `FmpOk`; its one
message is a static call of the manager's `exttload` (`0xf135baaa`), whose data begins with
`0xf1`. -/
theorem deltaS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4ddd_c299 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid →
      mid.start.context = F.start.context → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → SAhead F g S C mid none) :
    SAhead F g S C nd ek :=
  deltaKeeping rules safe fmp hs hc hst hm hw
    (fun mid v M' same hc hst hm fmp _ => k mid v M' same hc hst hm fmp)

end Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads

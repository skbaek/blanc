import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices

/-!
# In-width keys: a `swap` or `modifyLiquidity` frame that stores decoded a clean key

The entries of `swap` (`c236`) and `modifyLiquidity` (`c222`) decode the `PoolKey` through
`c133`, which reverts unless the fee word is a `uint24` (`w &&& 0xffffff = w`) and the spacing
word a sign-extended `int24` (`signextend(2, w) = w`), before any `SSTORE` (`c133_spec`). So
every `SSTORE` on the spine of a stopping `swap` or `modifyLiquidity` frame comes after a clean
decode: the calldata key is `PoolKey.InWidth` (`swap_spine_inWidth`,
`modifyLiquidity_spine_inWidth`, `swap_kept_inWidth`). The walk is the slices' prefix up to
`c133`'s return, under the constant store predicate `fun _ => key.InWidth`; the dispatcher
(`c0`) is walked once per selector, generically in the store predicate (`c0_swap_dispatch`,
`c0_modifyLiquidity_dispatch`).

The `_v4` attributions of `LayoutBridgeSlices.lean` then hold without their `hw : key.InWidth`
premise (`swap_spine_stores_attributed_v4'`, `swap_kept_store_attributed_v4'`,
`modifyLiquidity_spine_stores_attributed_v4'`). A reverting frame with a dirty key stores nothing
on its spine, so the premise-free forms are not vacuous for clean keys and trivial for dirty ones.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The two width checks of `c133` make the key in width. -/
theorem inWidth_of_words {key : PoolKey} (hf : key.fee &&& Nat.toU256 0xffffff = key.fee)
    (ht : U256.signextend 2 key.tickSpacing = key.tickSpacing) : key.InWidth := by
  refine ⟨?_, ht⟩
  have h := toNat_and_lowMask key.fee (n := 24) (by decide)
  rw [show lowMask 24 = Nat.toU256 0xffffff from rfl, hf] at h
  rw [h]
  exact Nat.mod_lt _ (by decide)

/-- A store predicate that holds outright holds on every segment. -/
private theorem spineSeg_const {A : Prop} (h : A) {nd : Frame.Run.Node} :
    SpineSeg (fun _ => A) (fun _ => False) nd none :=
  ⟨fun _ _ _ _ => h, fun _ h => by cases h⟩

/-- The dispatcher sends a call with `swap`'s selector to `c236`, storing nothing on the way, for
any store predicate the entry meets. -/
theorem c0_swap_dispatch {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {P : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hsel : calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hk : ∀ (nd' : Frame.Run.Node) (sel : U256) (rest : List U256) (m : Memory),
      SFunc.RunSpine cert nd' t_04ff_c236 none → nd'.start.context = ctx →
      nd'.start.state.stack = sel :: rest → nd'.start.state.memory.ByteEq m →
      m.wordAt 0x40 = Nat.toU256 0xa0 → SpineSeg P (fun _ => False) nd' none) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_0000_c0] at hs
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m0 hs hc hst hm hm0 => ?_
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hm0
  have hm0_40 : m0.wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [Memory.wordAt_eq_of_byteEq hm0, Memory.wordAt_write_self]; decide
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
      (fun _ h => by cases h)) (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0012_c0] at hs
  step_slice_all
  rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl]
    at hst
  rw [hsel] at hst
  norm_stack hst
  refine cps_branch hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ hw _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0023_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_002f_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_003a_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0045_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0050_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_005b_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0066_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0071_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_007c_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0087_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0092_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_009d_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00a8_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00b3_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00be_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00c9_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00d4_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00df_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00ea_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00f5_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0100_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_010b_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0116_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0121_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_012c_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0137_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0142_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_014d_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0158_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0163_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun _ hw _ _ _ _ => absurd hw (by decide)) ?_
  intro nx g _ hg hs hc hst hm
  rw [show cert.prog[236]? = some t_04ff_c236 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact hk _ _ _ _ hs hc hst hm hm0_40

/-- The dispatcher sends a call with `modifyLiquidity`'s selector to `c222`, storing nothing on
the way, for any store predicate the entry meets. -/
theorem c0_modifyLiquidity_dispatch {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {P : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hsel : calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0x5a6bcfda)
    (hk : ∀ (nd' : Frame.Run.Node) (sel : U256) (rest : List U256) (m : Memory),
      SFunc.RunSpine cert nd' t_144f_c222 none → nd'.start.context = ctx →
      nd'.start.state.stack = sel :: rest → nd'.start.state.memory.ByteEq m →
      m.wordAt 0x40 = Nat.toU256 0xa0 → SpineSeg P (fun _ => False) nd' none) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_0000_c0] at hs
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m0 hs hc hst hm hm0 => ?_
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hm0
  have hm0_40 : m0.wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [Memory.wordAt_eq_of_byteEq hm0, Memory.wordAt_write_self]; decide
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
      (fun _ h => by cases h)) (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0012_c0] at hs
  step_slice_all
  rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl]
    at hst
  rw [hsel] at hst
  norm_stack hst
  refine cps_branch hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ hw _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0023_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_002f_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_003a_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0045_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0050_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_005b_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0066_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0071_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_007c_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0087_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0092_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_009d_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00a8_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00b3_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00be_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00c9_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun _ hw _ _ _ _ => absurd hw (by decide)) ?_
  intro nx g _ hg hs hc hst hm
  rw [show cert.prog[222]? = some t_144f_c222 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact hk _ _ _ _ hs hc hst hm hm0_40

/-- `c236` stores only after `c133` decoded an in-width key. -/
private theorem c236_inWidth {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {key : PoolKey}
    (hs : SFunc.RunSpine cert nd t_04ff_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hfee : calldataWord ctx.calldata 0x44 = key.fee)
    (hts : calldataWord ctx.calldata 0x64 = key.tickSpacing) :
    SpineSeg (fun _ => key.InWidth) (fun _ => False) nd none := by
  dsimp only [t_04ff_c236] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_0505_c236] at hs
    step_slice_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_0530_c236] at hs
      step_slice_all
      refine cps_callNext hs hc hst hm
        (fun nx' g' endK hg' hs' hc' hst' hm' => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
          obtain ⟨rfl⟩ := Option.some.inj hg'
          exact c133_spec hs' hc' hst' hm' (by rw [hfmp]; decide))
        fun nx' mid _ _ _ _ _ _ _ hq _ => ?_
      obtain ⟨_, _, _, _, _, _, hw44, hw64, _⟩ := hq
      exact spineSeg_const (inWidth_of_words (hfee ▸ hw44) (hts ▸ hw64))
    · intro nx _ hs _ _ _
      exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
        (fun _ h => by cases h)) (fun _ h => by cases h)
  · intro nx _ hs _ _ _
    exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
      (fun _ h => by cases h)) (fun _ h => by cases h)

/-- `c222` stores only after `c133` decoded an in-width key. -/
private theorem c222_inWidth {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {key : PoolKey}
    (hs : SFunc.RunSpine cert nd t_144f_c222 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hfee : calldataWord ctx.calldata 0x44 = key.fee)
    (hts : calldataWord ctx.calldata 0x64 = key.tickSpacing) :
    SpineSeg (fun _ => key.InWidth) (fun _ => False) nd none := by
  dsimp only [t_144f_c222] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1455_c222] at hs
    step_slice_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_1480_c222] at hs
      step_slice_all
      refine cps_callNext hs hc hst hm
        (fun nx' g' endK hg' hs' hc' hst' hm' => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
          obtain ⟨rfl⟩ := Option.some.inj hg'
          exact c133_spec hs' hc' hst' hm' (by rw [hfmp]; decide))
        fun nx' mid _ _ _ _ _ _ _ hq _ => ?_
      obtain ⟨_, _, _, _, _, _, hw44, hw64, _⟩ := hq
      exact spineSeg_const (inWidth_of_words (hfee ▸ hw44) (hts ▸ hw64))
    · intro nx _ hs _ _ _
      exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
        (fun _ h => by cases h)) (fun _ h => by cases h)
  · intro nx _ hs _ _ _
    exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
      (fun _ h => by cases h)) (fun _ h => by cases h)

/-! ### Exported: the key of a storing frame is in width -/

/-- **A stopping PoolManager `swap` frame that executes an `SSTORE` decoded an in-width key.** -/
theorem swap_spine_inWidth {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) {key : PoolKey}
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall r.context.calldata key)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → key.InWidth := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact (c0_swap_dispatch hsp rfl hst0 (Memory.byteEq_refl _) hsel
    (fun _ _ _ _ hs hc hst hm hfmp =>
      c236_inWidth hs hc hst hm hfmp hcall.2.2.1 hcall.2.2.2.1)).spineSStore

/-- **A stopping PoolManager `modifyLiquidity` frame that executes an `SSTORE` decoded an
in-width key.** -/
theorem modifyLiquidity_spine_inWidth {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → key.InWidth := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact (c0_modifyLiquidity_dispatch hsp rfl hst0 (Memory.byteEq_refl _) hcall.2.1
    (fun _ _ _ _ hs hc hst hm hfmp =>
      c222_inWidth hs hc hst hm hfmp hcall.2.2.2.2.1 hcall.2.2.2.2.2.1)).spineSStore

/-- The `swap` frame of a kept store decoded an in-width key. -/
theorem swap_kept_inWidth (root : TopLevel.Execution)
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits root.run) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    (hst0 : v₀.node.start.state.stack = []) {key : PoolKey}
    (hsel : calldataWord v₀.node.start.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall v₀.node.start.context.calldata key)
    {target : Address} (s : FrameStore root.run target) (hkept : s.Kept root)
    (hpath : s.path = v₀.path) :
    key.InWidth := by
  obtain ⟨ex, hexit, hstops⟩ := FrameStore.kept_frame_stops root hv₀ s hkept hpath
  have hv : s.visit ∈ Frame.Run.visits root.run := List.getElem_mem s.idx.isLt
  have hmem := mem_spine_of_visit_same_path hv₀ hfs₀ hv hpath
  rcases v₀ with ⟨⟨r₀, out₀, run₀⟩, path₀, kept₀, fs₀⟩
  simp only at hexit hcode hpc hst0 hsel hcall hmem
  subst hexit
  exact swap_spine_inWidth hcode hpc hstops hst0 hsel hcall run₀ s.node hmem s.isSStore

/-! ### The `_v4` attributions without the width premise -/

/-- **Slice 3 over the statement's slots, premise-free**: every in-frame persistent `SSTORE`
along a stopping `swap` frame writes a `V4SwapWriteSlot` of the calldata key's reading. -/
theorem swap_spine_stores_attributed_v4' {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) {key : PoolKey}
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall r.context.calldata key)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      V4SwapWriteSlot (V4.calldataKey r.context.calldata 0) (SStoreKey w).toNat :=
  fun w hw hs => swap_spine_stores_attributed_v4 hcode hpc hstops hst0 hsel hcall
    (swap_spine_inWidth hcode hpc hstops hst0 hsel hcall t w hw hs) t w hw hs

/-- Slice 3's kept stores over the statement's slots, premise-free. -/
theorem swap_kept_store_attributed_v4' (root : TopLevel.Execution)
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits root.run) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    (hst0 : v₀.node.start.state.stack = []) {key : PoolKey}
    (hsel : calldataWord v₀.node.start.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall v₀.node.start.context.calldata key)
    {target : Address} (s : FrameStore root.run target) (hkept : s.Kept root)
    (hpath : s.path = v₀.path) :
    V4SwapWriteSlot (V4.calldataKey v₀.node.start.context.calldata 0) s.key.toNat :=
  swap_kept_store_attributed_v4 root hv₀ hfs₀ hcode hpc hst0 hsel hcall
    (swap_kept_inWidth root hv₀ hfs₀ hcode hpc hst0 hsel hcall s hkept hpath) s hkept hpath

/-- **Slice 1 over the statement's slots, premise-free**: every in-frame persistent `SSTORE` along
a stopping `modifyLiquidity` frame writes a `V4ModifyLiquidityWriteSlot` of the caller's
position, read at the contract's widths. -/
theorem modifyLiquidity_spine_stores_attributed_v4' {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      V4ModifyLiquidityWriteSlot
        (toPos key.toV4 r.context.caller params.tickLower params.tickUpper params.salt)
        (SStoreKey w).toNat :=
  fun w hw hs => modifyLiquidity_spine_stores_attributed_v4 hcode hpc hstops hn hst0 hcall
    (modifyLiquidity_spine_inWidth hcode hpc hstops hst0 hcall t w hw hs) t w hw hs

end Blanc.Lift.UniswapV4.PoolManager

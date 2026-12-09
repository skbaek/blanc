import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-!
# Slice 1 (`modifyLiquidity`): position storage writes and attribution

Bottom-up CPS attribution walk over the PoolManager bytecode certificate `cert` from `modifyLiquidity`
selector dispatch (`c0` -> `c222`) through tick and position updates down to pool liquidity (`c20`),
exporting the root, nested, kept, and full-spine attribution theorems.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Blanc.Lift Jaune

/-- Steps straight-line instructions plus `SLOAD` and `TLOAD` in `PositionWriteSlice`. -/
syntax "step_slice" : tactic

open Lean in
macro_rules
  | `(tactic| step_slice) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_cps
      | (apply cps_sload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cps_tload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm))

/-- Repeats `step_slice` until a branch, call, jump, `SSTORE`/`LOG`, or exit. -/
macro "step_slice_all" : tactic => `(tactic| repeat step_slice)

/-- Steps straight-line ops, `KECCAK256`, `SLOAD`, and `TLOAD`, stopping at `MSTORE`. -/
syntax "step_slice_nom" : tactic

open Lean in
macro_rules
  | `(tactic| step_slice_nom) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_cps_nom
      | (apply cps_keccak256 $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cps_sload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cps_tload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm))

/-- Repeats `step_slice_nom` until `MSTORE`, branch, call, jump, `SSTORE`/`LOG`, or exit. -/
macro "step_slice_nom_all" : tactic => `(tactic| repeat step_slice_nom)

private theorem toNat_add_byte_of_lt (a : U256) (bs : Bytes) (n : Nat)
    (hbs : Bytes.toU256 bs = Nat.toU256 n) (h : a.toNat + n < 2 ^ 256) :
    (a + Bytes.toU256 bs).toNat = a.toNat + n := by
  rw [hbs, U256.toNat_add_toU256_of_lt h]

private theorem toNat_byte_add_of_lt (bs : Bytes) (n : Nat) (a : U256)
    (hbs : Bytes.toU256 bs = Nat.toU256 n) (h : a.toNat + n < 2 ^ 256) :
    (Bytes.toU256 bs + a).toNat = a.toNat + n := by
  rw [U256.add_comm, hbs, U256.toNat_add_toU256_of_lt h]

private theorem toNat_add_const_of_le {a : U256} {bs : Bytes} {n : Nat}
    (hbs : Bytes.toU256 bs = Nat.toU256 n) (hn : n < 2 ^ 256)
    (hle : a.toNat ≤ (Bytes.toU256 bs + a).toNat) :
    (Bytes.toU256 bs + a).toNat = a.toNat + n := by
  rw [U256.add_comm, hbs, U256.toNat_add, U256.toNat_toU256_of_lt hn, Nat.lowBits] at hle ⊢
  have ha := @U256.toNat_lt a
  by_cases hsum : a.toNat + n < 2 ^ 256
  · exact Nat.mod_eq_of_lt hsum
  · have hmod : (a.toNat + n) % 2 ^ 256 = a.toNat + n - 2 ^ 256 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hle
    omega

private theorem toNat_sub_sub_20 {endPtr fmp : U256}
    (hlo : fmp.toNat + 0x24 ≤ endPtr.toNat) (hhi : endPtr.toNat < 2 ^ 256) :
    ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat =
      endPtr.toNat - fmp.toNat - 0x20 := by
  have hff : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] =
      Nat.toU256 (2 ^ 256 - 32) := by decide
  rw [hff, U256.toNat_add, U256.toNat_sub, U256.toNat_toU256_of_lt (by omega),
    Nat.lowBits, Nat.lowBits]
  have hf := @U256.toNat_lt fmp
  have h1 : (2 ^ 256 + endPtr.toNat - fmp.toNat) % 2 ^ 256 = endPtr.toNat - fmp.toNat := by
    rw [show 2 ^ 256 + endPtr.toNat - fmp.toNat = 2 ^ 256 + (endPtr.toNat - fmp.toNat) by omega,
      Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  rw [show endPtr.toNat - fmp.toNat + (2 ^ 256 - 32) =
      2 ^ 256 + (endPtr.toNat - fmp.toNat - 32) by omega, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private theorem wordAt_eq_of_ge40 {m₁ m₂ : Memory}
    (h : ∀ j, 0x40 ≤ j → m₁.byteAt j = m₂.byteAt j)
    {i : Nat} (hi : 0x40 ≤ i) : m₁.wordAt i = m₂.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (fun j hj _ => h j (Nat.le_trans hi hj))

private theorem wordAt_of_mstore_disjoint {ma mb : Memory} {addr target : Nat} {val : U256}
    (hmb : mb.ByteEq (ma.write addr val.toBytes))
    (hdisj : addr + 32 ≤ target ∨ target + 32 ≤ addr) :
    mb.wordAt target = ma.wordAt target := by
  rw [Memory.wordAt_eq_of_byteEq hmb, Memory.wordAt_write_disjoint _ _ addr _
    (by rw [U256.length_toBytes]; exact hdisj)]

private theorem wordAt_of_mstore_self {ma mb : Memory} {addr : Nat} {val : U256}
    (hmb : mb.ByteEq (ma.write addr val.toBytes)) :
    mb.wordAt addr = val := by
  rw [Memory.wordAt_eq_of_byteEq hmb, Memory.wordAt_write_self]

/-- The next instruction at a recorded node, when it is of the `next` kind. -/
def spineNextOp (w : Frame.Run.Node) : Option NextOp :=
  match w.start.context.code.getOp w.start.pc with
  | some (.next op) => some op
  | _ => none

/-- A store and the first two instructions that execute after it on the same spine. -/
def tickStoreFollows (w : Frame.Run.Node) (first second : NextOp) : Bool :=
  decide (spineNextOp w = some (.plain .sstore)) &&
    decide (w.parentNext.bind spineNextOp = some first) &&
    decide ((w.parentNext.bind Frame.Run.Node.parentNext).bind spineNextOp = some second)

def tickPackedLower (w : Frame.Run.Node) : Bool :=
  tickStoreFollows w (.push [0x20] (by decide)) (.plain (.dup 7))

def tickPackedUpper (w : Frame.Run.Node) : Bool :=
  tickStoreFollows w (.plain .and) (.push [0x60] (by decide))

theorem tickStoreFollows_of_run {c : Cert} {w : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {first second : NextOp} {tail : SFunc}
    (run : SFunc.RunSpine c w (.next (.plain .sstore) (.next first (.next second tail))) endN) :
    tickStoreFollows w first second = true := by
  cases run with
  | next op0 _ next0 _ run =>
    cases run with
    | next op1 _ next1 _ run =>
      cases run with
      | next op2 _ _ _ _ =>
        simp only [NextOp.At] at op0 op1 op2
        simp only [tickStoreFollows, spineNextOp, next0, next1, Option.bind_some, op0, op1, op2,
          decide_true, Bool.and_self]

/-- The three clearing stores followed by the jump that returns to the clearing sequence. -/
def clearTickStoreTree (target : Nat) : SFunc :=
  .next (.plain .sstore) <| .next (.plain (.dup 2)) <| .next (.push [0x01] (by decide)) <|
  .next (.plain (.dup 2)) <| .next (.plain .add) <| .next (.plain .sstore) <|
  .next (.plain .add) <| .next (.plain .sstore) <| .jump target

/-- A store attributed to a tick either writes outside growth, packs the updated tick, or
begins the corresponding clear with a zero store. -/
def tickStoreKind (lower : Bool) (off : Fin 3) (w : Frame.Run.Node) : Prop :=
  off.val ≠ 0 ∨ (if lower then tickPackedLower w else tickPackedUpper w) = true ∨
    (SStoreVal w = 0 ∧ SFunc.RunSpine cert w (clearTickStoreTree (if lower then 163 else 168)) none)

theorem tickStoreKind.packedLower {w : Frame.Run.Node} {tail : SFunc}
    (run : SFunc.RunSpine cert w
      (.next (.plain .sstore) (.next (.push [0x20] (by decide)) (.next (.plain (.dup 7)) tail))) none) :
    tickStoreKind true 0 w :=
  .inr (.inl (tickStoreFollows_of_run run))

theorem tickStoreKind.packedUpper {w : Frame.Run.Node} {tail : SFunc}
    (run : SFunc.RunSpine cert w
      (.next (.plain .sstore) (.next (.plain .and) (.next (.push [0x60] (by decide)) tail))) none) :
    tickStoreKind false 0 w :=
  .inr (.inl (tickStoreFollows_of_run run))

private theorem cps_sstore_at {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {slot val : U256} {rest : List U256}
    {mem : Memory} (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = slot :: val :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hp : IsSStoreNode nd → SStoreKey nd = slot → SStoreVal nd = val → P nd)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn hstep tail =>
    have store := (isSStore_of_runSpine_sstore hop hrun hpn hstep).1
    obtain ⟨stack, memory⟩ := step_sstore hst hrun
    have hnext := k _ tail ((parentNext_context hpn).trans hctx) stack
      (fun j => (congrArg (fun m => m.byteAt j) memory).trans (hmem j))
    refine ⟨fun hend w hw hwst => ?_, hnext.2⟩
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hp store (by simp only [SStoreKey, hst, List.headD_cons])
        (by simp only [SStoreVal, hst, List.tail_cons, List.headD_cons])
    · exact (hnext.1 hend) w hw hwst

private theorem tickWord_0 (pSlot tick : U256) : tickSlot pSlot tick = tickWord pSlot tick 0 := by
  rw [tickWord, show Nat.toU256 (0 : Fin 3).val = 0 from rfl, U256.add_zero]

private theorem tickWord_1 (pSlot tick : U256) :
    tickSlot pSlot tick + Bytes.toU256 [0x01] = tickWord pSlot tick 1 := rfl

private theorem tickWord_1' (pSlot tick : U256) :
    Bytes.toU256 [0x01] + tickSlot pSlot tick = tickWord pSlot tick 1 := by
  rw [U256.add_comm]; rfl

private theorem tickWord_2 (pSlot tick : U256) :
    tickSlot pSlot tick + Bytes.toU256 [0x02] = tickWord pSlot tick 2 := rfl

private theorem tickWord_2' (pSlot tick : U256) :
    Bytes.toU256 [0x02] + tickSlot pSlot tick = tickWord pSlot tick 2 := by
  rw [U256.add_comm]; rfl

private theorem positionWord_0 (pSlot : U256) (owner : Address) (tL tU salt : U256) :
    positionSlot pSlot owner tL tU salt = positionWord pSlot owner tL tU salt 0 := by
  rw [positionWord, show Nat.toU256 (0 : Fin 3).val = 0 from rfl, U256.add_zero]

private theorem positionWord_1 (pSlot : U256) (owner : Address) (tL tU salt : U256) :
    positionSlot pSlot owner tL tU salt + Bytes.toU256 [0x01] =
      positionWord pSlot owner tL tU salt 1 := rfl

private theorem positionWord_2 (pSlot : U256) (owner : Address) (tL tU salt : U256) :
    positionSlot pSlot owner tL tU salt + Bytes.toU256 [0x02] =
      positionWord pSlot owner tL tU salt 2 := rfl

private theorem positionWord_2' (pSlot : U256) (owner : Address) (tL tU salt : U256) :
    Bytes.toU256 [0x02] + positionSlot pSlot owner tL tU salt =
      positionWord pSlot owner tL tU salt 2 := by
  rw [U256.add_comm]; rfl

private theorem spineSeg_of_noSStore {nd : Frame.Run.Node} {f : SFunc}
    {P Q : Frame.Run.Node → Prop}
    (hf : SFunc.noSStore noSStoreMask f = true) (hs : SFunc.RunSpine cert nd f none) :
    SpineSeg P Q nd none :=
  ⟨fun _ => hs.noSStore_of_tree entriesNoSStore_ok hf (fun _ h => by cases h), fun _ h => by cases h⟩

private theorem spineSeg_of_noSStoreEntry_none {nd : Frame.Run.Node} {k : Nat} {g : SFunc}
    {P Q : Frame.Run.Node → Prop}
    (hmk : noSStoreMask.getD k false = true) (hg : cert.prog[k]? = some g)
    (hs : SFunc.RunSpine cert nd g none) :
    SpineSeg P Q nd none :=
  ⟨fun _ => hs.noSStore_of_entry entriesNoSStore_ok hmk hg (fun _ h => by cases h), fun _ h => by cases h⟩

/-! ### Bottom entries: pool liquidity (`c20`), tick clearing (`c25`, `c168`, `c24`, `c163`), and position tail (`c19`) -/

private theorem c20_t197c_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {rv u1 : U256} {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_197c_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = rv :: u1 :: (poolLiquiditySlot pSlot) :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_197c_c20] at hs
  step_cps_all
  apply cps_sload hs hc hst hm; intro nx _ hs hc hst hm
  step_cps_all
  norm_stack hst
  apply cps_sstore hs hc hst hm (fun w hw hkey => hpool w hw hkey)
  intro nx hs hc hst hm
  step_cps_all
  refine cps_jump hs hc hst hm fun nx' g' hg' hs' _ _ _ => ?_
  rw [show cert.prog[23]? = some t_18f6_c23 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  exact spineSeg_of_noSStoreEntry_none (k := 23) (by decide +kernel) rfl hs'

private theorem c20_inrange_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_190a_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 ::
        s12 :: s13 :: s14 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_190a_c20] at hs
  step_cps_all
  norm_stack hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 164) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv1 hs hc hst hm => ?_
  dsimp only [t_1924_c20] at hs
  step_cps_all
  refine cps_callNext_noSStore_noMem_1 (kIdx := 165) (frameLen := 4) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv2 hs hc hst hm => ?_
  dsimp only [t_18ed_c20_1] at hs
  step_cps_all
  refine cps_callNext_noSStore_noMem_1 (kIdx := 160) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv3 hs hc hst hm => ?_
  dsimp only [t_192a_c20] at hs
  step_cps_all
  norm_stack hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 164) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv4 hs hc hst hm => ?_
  dsimp only [t_1938_c20] at hs
  step_cps_all
  refine cps_callNext_noSStore_noMem_1 (kIdx := 166) (frameLen := 4) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv5 hs hc hst hm => ?_
  dsimp only [t_18ed_c20_2] at hs
  step_cps_all
  refine cps_callNext_noSStore_noMem_1 (kIdx := 160) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv6 hs hc hst hm => ?_
  dsimp only [t_193d_c20] at hs
  step_cps_all
  rw [show (Bytes.toU256 [0x80]).toNat = 0x80 from rfl, hpSlot] at hst
  apply cps_sload hs hc hst hm; intro nx _ hs hc hst hm
  step_cps_all
  norm_stack hst
  have hadd : pSlot + Bytes.toU256 [0x03] = poolLiquiditySlot pSlot := rfl
  rw [hadd] at hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 161) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv7 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  exact c20_t197c_spec hs hc hst hm hpool

theorem c20_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 tickLower tickUpper liq160 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_1794_c20 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: tickLower :: tickUpper :: liq160 :: u4 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
        u11 :: u12 :: u13 :: u14 :: u15 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1794_c20] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact spineSeg_of_noSStoreEntry_none (k := 21) (by decide +kernel) rfl hs
  · intro nx _ hs hc hst hm
    dsimp only [t_1898_c20] at hs
    step_cps_all
    rw [show (Bytes.toU256 [0x80]).toNat = 0x80 from rfl] at hst
    apply cps_sload hs hc hst hm; intro nx _ hs hc hst hm
    step_cps_all
    norm_stack hst
    apply cps_branch hs hc hst hm
    · intro nx _ hs _ _ _
      exact spineSeg_of_noSStore (by decide +kernel) hs
    · intro nx _ hs hc hst hm
      dsimp only [t_18fe_c20] at hs
      step_cps_all
      norm_stack hst
      apply cps_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        exact c20_inrange_spec hs hc hst hm hpSlot hpool
      · intro nx _ hs _ _ _
        exact spineSeg_of_noSStore (by decide +kernel) hs

private theorem c25_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {tickLower tickUpper liq160 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_19ec_c25 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      tickLower :: tickUpper :: liq160 :: u3 :: u4 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
        u11 :: u12 :: u13 :: u14 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_19ec_c25] at hs
  step_cps_all
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[20]? = some t_1794_c20 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  exact c20_spec hs' hc' hst' hm' hpSlot hpool

private theorem c168_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {tickLower tickUpper liq160 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_1a19_c168 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      tickLower :: tickUpper :: liq160 :: u3 :: u4 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
        u11 :: u12 :: u13 :: u14 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1a19_c168] at hs
  step_cps_all
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[25]? = some t_19ec_c25 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  exact c25_spec hs' hc' hst' hm' hpSlot hpool

private theorem c24_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 u1 tickLower tickUpper liq160 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_19e5_c24 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: u1 :: tickLower :: tickUpper :: liq160 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
        u11 :: u12 :: u13 :: u14 :: u15 :: u16 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_19e5_c24] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c25_spec hs hc hst hm hpSlot hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_19f2_c24] at hs
    iterate 19 step_cps
    step_cps_all
    have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
    have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
    have h0n : (Bytes.toU256 []).toNat = 0 := rfl
    have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
    have hts : keccakBytes
        (((mem.write 0 ((Bytes.toU256 [0x02]).signextend tickUpper).toBytes).write 0x20
          (mem.wordAt 0x80 + Bytes.toU256 [0x04]).toBytes).read 0 0x40).1 =
        tickSlot pSlot tickUpper := by
      rw [hpSlot, tickSlot]
      refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
      · rw [Memory.wordAt_write_disjoint _ 0 0x20 _ (Or.inr (by omega)),
          Memory.wordAt_write_self]
        rfl
      · rw [show (0x20 : Nat) = 0 + 32 from rfl, Memory.wordAt_write_self]
        rfl
    rw [h40n, h0n, h20n, h80n, hts] at hst
    rw [h0n, h20n] at hm
    apply cps_sstore_at hs hc hst hm (fun hw hkey hval =>
      htickU 0 _ hw (hkey.trans (tickWord_0 pSlot tickUpper))
        (.inr (.inr ⟨hval.trans (by decide), hs⟩)))
    intro nx hs hc hst hm
    step_cps_all
    apply cps_sstore hs hc hst hm (fun w hw hkey =>
      htickU 1 w hw (hkey.trans (tickWord_1 pSlot tickUpper)) (.inl (by decide)))
    intro nx hs hc hst hm
    step_cps_all
    apply cps_sstore hs hc hst hm (fun w hw hkey =>
      htickU 2 w hw (hkey.trans (tickWord_2 pSlot tickUpper)) (.inl (by decide)))
    intro nx hs hc hst hm
    refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
    rw [show cert.prog[168]? = some t_1a19_c168 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    have hpSlot' : ((mem.write 0 ((Bytes.toU256 [0x02]).signextend tickUpper).toBytes).write 0x20
        (mem.wordAt 0x80 + Bytes.toU256 [0x04]).toBytes).wordAt 0x80 = pSlot := by
      rw [Memory.wordAt_write_disjoint _ 0x80 0x20 _ (Or.inl (by rw [U256.length_toBytes]; omega)),
        Memory.wordAt_write_disjoint _ 0x80 0 _ (Or.inl (by rw [U256.length_toBytes]; omega))]
      exact hpSlot
    exact c168_spec hs' hc' hst' hm' hpSlot' hpool

private theorem c163_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 u1 tickLower tickUpper liq160 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_1a45_c163 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: u1 :: tickLower :: tickUpper :: liq160 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
        u11 :: u12 :: u13 :: u14 :: u15 :: u16 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1a45_c163] at hs
  step_cps_all
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[24]? = some t_19e5_c24 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  exact c24_spec hs' hc' hst' hm' hpSlot htickU hpool

private theorem c19_t1a1e_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 u1 tickLower tickUpper liq160 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_1a1e_c19 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: u1 :: tickLower :: tickUpper :: liq160 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
        u11 :: u12 :: u13 :: u14 :: u15 :: u16 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1a1e_c19] at hs
  iterate 20 step_slice
  step_slice_all
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  have hts : keccakBytes
      (((mem.write 0 ((Bytes.toU256 [0x02]).signextend tickLower).toBytes).write 0x20
        (mem.wordAt 0x80 + Bytes.toU256 [0x04]).toBytes).read 0 0x40).1 =
      tickSlot pSlot tickLower := by
    rw [hpSlot, tickSlot]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [Memory.wordAt_write_disjoint _ 0 0x20 _ (Or.inr (by omega)),
        Memory.wordAt_write_self]
      rfl
    · rw [show (0x20 : Nat) = 0 + 32 from rfl, Memory.wordAt_write_self]
      rfl
  rw [h40n, h0n, h20n, h80n, hts] at hst
  rw [h0n, h20n] at hm
  apply cps_sstore_at hs hc hst hm (fun hw hkey hval =>
    htickL 0 _ hw (hkey.trans (tickWord_0 pSlot tickLower))
      (.inr (.inr ⟨hval.trans (by decide), hs⟩)))
  intro nx hs hc hst hm
  step_cps_all
  apply cps_sstore hs hc hst hm (fun w hw hkey =>
    htickL 1 w hw (hkey.trans (tickWord_1 pSlot tickLower)) (.inl (by decide)))
  intro nx hs hc hst hm
  step_cps_all
  apply cps_sstore hs hc hst hm (fun w hw hkey =>
    htickL 2 w hw (hkey.trans (tickWord_2 pSlot tickLower)) (.inl (by decide)))
  intro nx hs hc hst hm
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[163]? = some t_1a45_c163 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  have hpSlot' : ((mem.write 0 ((Bytes.toU256 [0x02]).signextend tickLower).toBytes).write 0x20
      (mem.wordAt 0x80 + Bytes.toU256 [0x04]).toBytes).wordAt 0x80 = pSlot := by
    rw [Memory.wordAt_write_disjoint _ 0x80 0x20 _ (Or.inl (by rw [U256.length_toBytes]; omega)),
      Memory.wordAt_write_disjoint _ 0x80 0 _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    exact hpSlot
  exact c163_spec hs' hc' hst' hm' hpSlot' htickU hpool

private theorem c19_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 d2 tickLower tickUpper liq160 u3 u4 u5 u8 u9 u10 u11 u12 u13 u14 u15 u17 u18 u19 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_173e_c19 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: d2 :: (positionSlot pSlot owner tickLower tickUpper salt) :: u3 :: u4 :: u5 ::
        tickUpper :: liq160 :: u8 :: u9 :: u10 :: u11 :: u12 :: u13 :: u14 :: u15 ::
        tickLower :: u17 :: u18 :: u19 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_173e_c19] at hs
  step_slice_all
  norm_stack hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 162) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv1 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1755_c19] at hs
  step_slice_all
  norm_stack hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 162) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv2 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1761_c19] at hs
  step_slice_all
  norm_stack hst
  apply cps_sstore hs hc hst hm (fun w hw hkey =>
    hposW 1 w hw (hkey.trans (positionWord_1 pSlot owner tickLower tickUpper salt)))
  intro nx hs hc hst hm
  apply cps_sstore hs hc hst hm (fun w hw hkey =>
    hposW 2 w hw (hkey.trans (positionWord_2 pSlot owner tickLower tickUpper salt)))
  intro nx hs hc hst hm
  step_slice_all
  refine cps_callNext_noSStore_noMem_1 (kIdx := 128) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv3 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1769_c19] at hs
  step_slice_all
  norm_stack hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 128) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv4 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_176f_c19] at hs
  step_slice_all
  norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c20_spec hs hc hst hm hpSlot hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_19dc_c19] at hs
    step_slice_all
    norm_stack hst
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c24_spec hs hc hst hm hpSlot htickU hpool
    · intro nx _ hs hc hst hm
      exact c19_t1a1e_spec hs hc hst hm hpSlot htickL htickU hpool

private theorem c18_branch_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {d1 tickUpper liq160 z0 paramsPtr poolId p40 hdOff hdLen posSlot oldWord0 tickLower keyPtr d2
      u13 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd (t_1726_c18.branch t_1a72_c18) none)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      Bytes.toU256 [0x1a, 0x72] ::
        (Bytes.toU256 []).eqCheck (((Bytes.toU256 [0x0f]).signextend liq160).eqCheck 0) ::
          d1 :: tickUpper :: liq160 :: z0 :: paramsPtr :: poolId :: p40 :: hdOff :: hdLen ::
            posSlot :: oldWord0 :: tickLower :: keyPtr :: d2 :: u13 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hposSlot : posSlot = positionSlot pSlot owner tickLower tickUpper salt)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  subst hposSlot
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1726_c18] at hs
    step_slice_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_172c_c18] at hs
      iterate 9 step_slice
      norm_stack hst
      exact c19_spec hs hc hst hm hpSlot hposW htickL htickU hpool
    · intro nx _ hs _ _ _
      exact spineSeg_of_noSStore (by decide +kernel) hs
  · intro nx _ hs hc hst hm
    dsimp only [t_1a72_c18] at hs
    step_slice_all
    norm_stack hst
    refine cps_callNext_noSStore_noMem_1 (kIdx := 161) (frameLen := 3) (by rfl) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv hs hc hst hm => ?_
    dsimp only [List.drop] at hst
    dsimp only [t_1aa2_c18] at hs
    step_slice_all
    apply cps_sstore hs hc hst hm (fun w hw hkey =>
      hposW 0 w hw (hkey.trans (positionWord_0 pSlot owner tickLower tickUpper salt)))
    intro nx hs hc hst hm
    step_slice
    refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
    rw [show cert.prog[19]? = some t_173e_c19 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact c19_spec hs' hc' hst' hm' hpSlot hposW htickL htickU hpool

private theorem c18_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {posParamsPtr liq160 z0 paramsPtr poolId p40 hdOff hdLen tickUpper d1 tickLower keyPtr d2 u13 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_16aa_c18 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      posParamsPtr :: liq160 :: z0 :: paramsPtr :: poolId :: p40 :: hdOff :: hdLen ::
        tickUpper :: d1 :: tickLower :: keyPtr :: d2 :: u13 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h3an : (Bytes.toU256 [0x3a]).toNat = 0x3a := rfl
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have ha0_eq : (posParamsPtr + Bytes.toU256 [0xa0]).toNat = posParamsPtr.toNat + 0xa0 :=
    toNat_add_byte_of_lt posParamsPtr [0xa0] 0xa0 rfl (Nat.lt_trans (by omega) hpow)
  have hpf26 : (pFmp + Bytes.toU256 [0x26]).toNat = pFmp.toNat + 0x26 :=
    toNat_add_byte_of_lt pFmp [0x26] 0x26 rfl (Nat.lt_trans (by omega) hpow)
  have hpf06 : (pFmp + Bytes.toU256 [0x06]).toNat = pFmp.toNat + 0x06 :=
    toNat_add_byte_of_lt pFmp [0x06] 0x06 rfl (Nat.lt_trans (by omega) hpow)
  have hpf03 : (pFmp + Bytes.toU256 [0x03]).toNat = pFmp.toNat + 0x03 :=
    toNat_add_byte_of_lt pFmp [0x03] 0x03 rfl (Nat.lt_trans (by omega) hpow)
  have hpf0c : (pFmp + Bytes.toU256 [0x0c]).toNat = pFmp.toNat + 0x0c :=
    toNat_add_byte_of_lt pFmp [0x0c] 0x0c rfl (Nat.lt_trans (by omega) hpow)
  have hpf20 : (pFmp + Bytes.toU256 [0x20]).toNat = pFmp.toNat + 0x20 :=
    toNat_add_byte_of_lt pFmp [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have hpf40 : (pFmp + Bytes.toU256 [0x40]).toNat = pFmp.toNat + 0x40 :=
    toNat_add_byte_of_lt pFmp [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  have hdisj_fmp : ∀ (w : U256) (d : Nat), d ≤ 0x40 →
      pFmp.toNat + d + w.toBytes.length ≤ 0x80 ∨ 0x80 + 32 ≤ pFmp.toNat + d :=
    fun w d hd => Or.inr (by omega)
  have hdisj_0 : ∀ (w : U256), 0 + w.toBytes.length ≤ 0x80 ∨ 0x80 + 32 ≤ 0 :=
    fun w => Or.inl (by rw [U256.length_toBytes]; omega)
  have hdisj_20 : ∀ (w : U256), 0x20 + w.toBytes.length ≤ 0x80 ∨ 0x80 + 32 ≤ 0x20 :=
    fun w => Or.inl (by rw [U256.length_toBytes]; omega)
  have hdisj_0_20 : ∀ (w : U256), 0x20 + w.toBytes.length ≤ 0 ∨ 0 + 32 ≤ 0x20 :=
    fun _ => Or.inr (by omega)
  have hmask160 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
      Nat.toU256 (2 ^ 160 - 1) := by decide
  have hand_mask160 : ∀ a : U256,
      a.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) =
      a &&& Nat.toU256 (2 ^ 160 - 1) := by
    intro a
    rw [← hmask160]
    rfl
  dsimp only [t_16aa_c18] at hs
  step_slice_nom_all
  norm_stack hst
  rw [h40n, hpfmp, ha0_eq, hsalt, hown, hand_mask160] at hst
  refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m5 hs hc hst hm hm5 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m6 hs hc hst hm hm6 => ?_
  refine cps_mstore_opaque hs hc hst hm fun nx m7 hs hc hst hm hm7 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m8 hs hc hst hm hm8 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m9 hs hc hst hm hm9 => ?_
  step_slice_nom_all
  norm_stack hst
  rw [hpf26] at hm1
  rw [hpf06] at hm2
  rw [hpf03] at hm3
  rw [hpf40] at hm5
  rw [hpf20] at hm6
  rw [h0n] at hm8
  rw [hpf0c, h3an] at hm8
  rw [h20n, h80n] at hm9
  rw [h0n, h40n] at hst
  have hm4_eq : m4.ByteEq
      ((((mem.write (pFmp.toNat + 0x26) salt.toBytes).write
        (pFmp.toNat + 0x06) tickUpper.toBytes).write
        (pFmp.toNat + 0x03) tickLower.toBytes).write
        pFmp.toNat (owner.toU256 &&& Nat.toU256 (2 ^ 160 - 1)).toBytes) := by
    intro j
    rw [hm4 j]
    refine Memory.byteEq_write_congr (fun j' => ?_) pFmp.toNat _ j
    rw [hm3 j']
    refine Memory.byteEq_write_congr (fun j'' => ?_) (pFmp.toNat + 0x03) _ j'
    rw [hm2 j'']
    exact Memory.byteEq_write_congr hm1 (pFmp.toNat + 0x06) _ j''
  have hpk : keccakBytes (m4.read (pFmp.toNat + 0x0c) 0x3a).1 =
      positionKey owner tickLower tickUpper salt := by
    rw [Memory.read_eq_of_byteEq hm4_eq, Memory.read_positionKeyBytes_eq, positionKey]
  have hm4_80 : m4.wordAt 0x80 = pSlot := by
    rw [Memory.wordAt_eq_of_byteEq hm4_eq,
      Memory.wordAt_write_disjoint _ 0x80 pFmp.toNat _ (hdisj_fmp _ 0 (by decide)),
      Memory.wordAt_write_disjoint _ 0x80 (pFmp.toNat + 0x03) _ (hdisj_fmp _ 0x03 (by decide)),
      Memory.wordAt_write_disjoint _ 0x80 (pFmp.toNat + 0x06) _ (hdisj_fmp _ 0x06 (by decide)),
      Memory.wordAt_write_disjoint _ 0x80 (pFmp.toNat + 0x26) _ (hdisj_fmp _ 0x26 (by decide))]
    exact hpSlot
  have hm8_80 : m8.wordAt 0x80 = pSlot := by
    rw [Memory.wordAt_eq_of_byteEq hm8,
      Memory.wordAt_write_disjoint _ 0x80 0 _ (hdisj_0 _),
      Memory.wordAt_eq_of_byteEq hm7,
      Memory.wordAt_write_disjoint _ 0x80 pFmp.toNat _ (hdisj_fmp _ 0 (by decide)),
      Memory.wordAt_eq_of_byteEq hm6,
      Memory.wordAt_write_disjoint _ 0x80 (pFmp.toNat + 0x20) _ (hdisj_fmp _ 0x20 (by decide)),
      Memory.wordAt_eq_of_byteEq hm5,
      Memory.wordAt_write_disjoint _ 0x80 (pFmp.toNat + 0x40) _ (hdisj_fmp _ 0x40 (by decide))]
    exact hm4_80
  have hm9_80 : m9.wordAt 0x80 = pSlot := by
    rw [Memory.wordAt_eq_of_byteEq hm9,
      Memory.wordAt_write_disjoint _ 0x80 0x20 _ (hdisj_20 _)]
    exact hm8_80
  have hpslot : keccakBytes (m9.read 0 0x40).1 =
      positionSlot pSlot owner tickLower tickUpper salt := by
    rw [positionSlot]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [Memory.wordAt_eq_of_byteEq hm9,
        Memory.wordAt_write_disjoint _ 0 0x20 _ (hdisj_0_20 _),
        Memory.wordAt_eq_of_byteEq hm8, hpk, Memory.wordAt_write_self]
    · rw [Memory.wordAt_eq_of_byteEq hm9, hm8_80, show (0x20 : Nat) = 0 + 32 from rfl,
        Memory.wordAt_write_self]
      rfl
  rw [hpslot] at hst
  exact c18_branch_spec hs hc hst hm rfl hm9_80 hposW htickL htickU hpool

private theorem c17_t1691_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {tickCurrent tickUpperSlot liq160 u0 paramsPtr poolId p40 hdOff hdLen tickUpper
      tickLowerSlot tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1691_c17 none)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      tickCurrent :: tickUpperSlot :: liq160 :: u0 :: paramsPtr :: poolId :: p40 :: hdOff ::
        hdLen :: tickUpper :: tickLowerSlot :: tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1691_c17] at hs
  iterate 22 step_slice
  norm_stack hst
  exact c18_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lt
    hposW htickL htickU hpool

private theorem c17_t1acf_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {tickCurrent tickUpperSlot liq160 u0 paramsPtr poolId p40 hdOff hdLen tickUpper
      tickLowerSlot tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1acf_c17 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      tickCurrent :: tickUpperSlot :: liq160 :: u0 :: paramsPtr :: poolId :: p40 :: hdOff ::
        hdLen :: tickUpper :: tickLowerSlot :: tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1acf_c17] at hs
  step_slice_all
  norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1ad9_c17] at hs
    step_slice_all
    norm_stack hst
    refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
    rw [show cert.prog[18]? = some t_16aa_c18 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact c18_spec hs' hc' hst' hm' hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lt
      hposW htickL htickU hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1af5_c17] at hs
    step_slice_all
    norm_stack hst
    refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
    rw [show cert.prog[18]? = some t_16aa_c18 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact c18_spec hs' hc' hst' hm' hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lt
      hposW htickL htickU hpool

private theorem c17_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 paramsPtr poolId p40 hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_165a_c17 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: p40 :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_165a_c17] at hs
  step_slice_all
  norm_stack hst
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  simp only [h0n, h20n, h80n] at hst hm
  have hmem_ge : ∀ {v0 v1 v2 v3 : U256} {j : Nat}, 0x40 ≤ j →
      ((((mem.write 0 v0.toBytes).write 0x20 v1.toBytes).write 0 v2.toBytes).write 0x20
        v3.toBytes).wordAt j = mem.wordAt j := by
    intro v0 v1 v2 v3 j hj
    rw [Memory.wordAt_write_disjoint _ j 0x20 _ (Or.inl (by rw [U256.length_toBytes]; omega)),
      Memory.wordAt_write_disjoint _ j 0 _ (Or.inl (by rw [U256.length_toBytes]; omega)),
      Memory.wordAt_write_disjoint _ j 0x20 _ (Or.inl (by rw [U256.length_toBytes]; omega)),
      Memory.wordAt_write_disjoint _ j 0 _ (Or.inl (by rw [U256.length_toBytes]; omega))]
  rw [hpSlot] at hst hm
  have hpSlot' :
      ((((mem.write 0 ((Bytes.toU256 [2]).signextend tickLower).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).write
        0 ((Bytes.toU256 [2]).signextend tickUpper).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).wordAt 0x80 = pSlot :=
    (hmem_ge (by omega)).trans hpSlot
  have hpfmp' :
      ((((mem.write 0 ((Bytes.toU256 [2]).signextend tickLower).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).write
        0 ((Bytes.toU256 [2]).signextend tickUpper).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).wordAt 0x40 = pFmp :=
    (hmem_ge (by omega)).trans hpfmp
  have hown' :
      ((((mem.write 0 ((Bytes.toU256 [2]).signextend tickLower).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).write
        0 ((Bytes.toU256 [2]).signextend tickUpper).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).wordAt posParamsPtr.toNat = owner.toU256 :=
    (hmem_ge (by omega)).trans hown
  have hsalt' :
      ((((mem.write 0 ((Bytes.toU256 [2]).signextend tickLower).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).write
        0 ((Bytes.toU256 [2]).signextend tickUpper).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).wordAt (posParamsPtr.toNat + 0xa0) = salt :=
    (hmem_ge (by omega)).trans hsalt
  generalize hm1_eq :
      ((((mem.write 0 ((Bytes.toU256 [2]).signextend tickLower).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).write
        0 ((Bytes.toU256 [2]).signextend tickUpper).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes) = mem1 at hm hpSlot' hpfmp' hown' hsalt' hst
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  rw [h40n] at hst
  generalize htl_eq : keccakBytes
      (((mem.write 0 ((Bytes.toU256 [2]).signextend tickLower).toBytes).write
        0x20 (pSlot + Bytes.toU256 [4]).toBytes).read 0 0x40).1 = tLSlot at hst
  generalize htu_eq : keccakBytes (mem1.read 0 0x40).1 = tUSlot at hst
  clear hm1_eq hmem_ge htl_eq htu_eq
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c17_t1691_spec hs hc hst hm hpSlot' hpfmp' hpfmp_lo hpfmp_hi hown' hsalt' hpos_lt
      hposW htickL htickU hpool
  · intro nx _ hs hc hst hm
    exact c17_t1acf_spec hs hc hst hm hpSlot' hpfmp' hpfmp_lo hpfmp_hi hown' hsalt' hpos_lt
      hposW htickL htickU hpool

/-! ### Middle entries: bitmap flips and tick updates (`c29`, `c28`, `c27`, `c26`, `c30`) -/

private theorem c29_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1c5f_c29 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lt : deltaPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have hd40 : (deltaPtr + Bytes.toU256 [0x40]).toNat = deltaPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt deltaPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  dsimp only [t_1c5f_c29] at hs
  step_slice_all
  rw [hd40] at hst
  apply cps_branchTo hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1c6a_c29] at hs
    step_slice_all
    have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
    have h5n : Bytes.toU256 [0x05] = (5 : U256) := rfl
    rw [h80n, hpSlot, h5n] at hst
    refine cps_callNext
      (Qk := fun _ mid =>
        mid.start.state.stack =
          (u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
            tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest) ∧
        ∀ j, 0x40 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[170]? = some t_410c_c170 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c170_spec hs' hc' hst' hm' hbitmap)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨hst', hmem'⟩ := hq
    have hpSlot' : mid.start.state.memory.wordAt 0x80 = pSlot :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpSlot
    have hpfmp' : mid.start.state.memory.wordAt 0x40 = pFmp :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpfmp
    have hown' : mid.start.state.memory.wordAt posParamsPtr.toNat = owner.toU256 :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hown
    have hsalt' : mid.start.state.memory.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hsalt
    have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
    have hc := hmctx
    have hs := hs2
    have hst := hst'
    dsimp only [t_1c80_c29] at hs
    step_slice_all
    refine cps_jump hs hc hst hm fun nx'' g' hg' hs' hc' hst'' hm'' => ?_
    rw [show cert.prog[17]? = some t_165a_c17 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact c17_spec hs' hc' hst'' hm'' hpSlot' hpfmp' hpfmp_lo hpfmp_hi hown' hsalt' hpos_lo hpos_lt
      hposW htickL htickU hpool
  · intro nx g _ hg hs hc hst hm
    rw [show cert.prog[17]? = some t_165a_c17 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c17_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
      hposW htickL htickU hpool

private theorem c28_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1c58_c28 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lt : deltaPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1c58_c28] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c29_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt hdelta_lt
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1c85_c28] at hs
    step_slice_all
    have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
    have h5n : Bytes.toU256 [0x05] = (5 : U256) := rfl
    rw [h80n, hpSlot, h5n] at hst
    refine cps_callNext
      (Qk := fun _ mid =>
        mid.start.state.stack =
          (u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
            tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest) ∧
        ∀ j, 0x40 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[170]? = some t_410c_c170 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c170_spec hs' hc' hst' hm' hbitmap)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨hst', hmem'⟩ := hq
    have hpSlot' : mid.start.state.memory.wordAt 0x80 = pSlot :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpSlot
    have hpfmp' : mid.start.state.memory.wordAt 0x40 = pFmp :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpfmp
    have hown' : mid.start.state.memory.wordAt posParamsPtr.toNat = owner.toU256 :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hown
    have hsalt' : mid.start.state.memory.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hsalt
    have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
    have hc := hmctx
    have hs := hs2
    have hst := hst'
    dsimp only [t_1c9c_c28] at hs
    step_slice_all
    refine cps_jump hs hc hst hm fun nx'' g' hg' hs' hc' hst'' hm'' => ?_
    rw [show cert.prog[29]? = some t_1c5f_c29 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact c29_spec hs' hc' hst'' hm'' hpSlot' hpfmp' hpfmp_lo hpfmp_hi hown' hsalt' hpos_lo
      hpos_lt hdelta_lt hposW htickL htickU hbitmap hpool

private theorem c27_t1ca1_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1ca1_c27 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lt : deltaPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1ca1_c27] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1d20_c27] at hs
    step_slice_all
    apply cps_branchTo hs hc hst hm
    · intro nx _ hs _ _ _
      exact spineSeg_of_noSStore (by decide +kernel) hs
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[28]? = some t_1c58_c28 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c28_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
        hdelta_lt hposW htickL htickU hbitmap hpool
  · intro nx _ hs _ _ _
    exact spineSeg_of_noSStore (by decide +kernel) hs

private theorem c27_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {sval rv161U isFlipU u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower
      keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1bdc_c27 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      sval :: rv161U :: (tickSlot pSlot tickUpper) :: isFlipU :: u0 :: paramsPtr :: poolId ::
        deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 :: tickLower :: keyPtr ::
        posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have hd60 : (deltaPtr + Bytes.toU256 [0x60]).toNat = deltaPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt deltaPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have hd40 : (deltaPtr + Bytes.toU256 [0x40]).toNat = deltaPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt deltaPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  dsimp only [t_1bdc_c27] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1c25_c27] at hs
    step_slice_all
    apply cps_sstore_at hs hc hst hm (fun hw hkey _ =>
      htickU 0 _ hw (hkey.trans (tickWord_0 pSlot tickUpper)) (tickStoreKind.packedUpper hs))
    intro nx hs hc hst hm
    step_slice_nom_all
    refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    rw [hd60] at hm1
    step_slice_nom_all
    refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    rw [hd40] at hm2
    step_slice_nom_all
    have hm2_80 : m2.wordAt 0x80 = pSlot :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hpSlot)
    have hm2_40 : m2.wordAt 0x40 = pFmp :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hpfmp)
    have hm2_own : m2.wordAt posParamsPtr.toNat = owner.toU256 :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hown)
    have hm2_salt : m2.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hsalt)
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c28_spec hs hc hst hm hm2_80 hm2_40 hpfmp_lo hpfmp_hi hm2_own hm2_salt
        (by omega) hpos_lt (by omega) hposW htickL htickU hbitmap hpool
    · intro nx _ hs hc hst hm
      exact c27_t1ca1_spec hs hc hst hm hm2_80 hm2_40 hpfmp_lo hpfmp_hi hm2_own hm2_salt
        (by omega) hpos_lt (by omega) hposW htickL htickU hbitmap hpool
  · intro nx _ hs _ _ _
    exact spineSeg_of_noSStore (by decide +kernel) hs

private theorem c26_t1bbc_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {rv161U oldW0 tickUpperSlot sval u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160
      tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1bbc_c26 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      rv161U :: oldW0 :: tickUpperSlot :: sval :: u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff ::
        hdLen :: tickUpper :: liq160 :: tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (htickU_eq : tickUpperSlot = tickSlot pSlot tickUpper)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  subst htickU_eq
  dsimp only [t_1bbc_c26] at hs
  step_slice_all
  norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c27_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
      hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1dc1_c26] at hs
    step_slice_all
    apply cps_branchTo hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_1dd2_c26] at hs
      step_slice_all
      apply cps_sstore hs hc hst hm (fun w hw hkey =>
        htickU 1 w hw (hkey.trans (tickWord_1 pSlot tickUpper)) (.inl (by decide)))
      intro nx hs hc hst hm
      step_slice_all
      apply cps_sstore hs hc hst hm (fun w hw hkey =>
        htickU 2 w hw (hkey.trans (tickWord_2 pSlot tickUpper)) (.inl (by decide)))
      intro nx hs hc hst hm
      step_slice_all
      refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
      rw [show cert.prog[27]? = some t_1bdc_c27 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c27_spec hs' hc' hst' hm' hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
        hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[27]? = some t_1bdc_c27 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c27_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
        hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool

private theorem c26_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {liq160 sval u2 tickLowerSlot liqBeforeL isFlipL pSlot4 u6 paramsPtr poolId deltaPtr
      hdOff hdLen tickUpper liq160' tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1b70_c26 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      liq160 :: sval :: u2 :: tickLowerSlot :: liqBeforeL :: isFlipL :: pSlot4 :: u6 ::
        paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160' ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (htickL_eq : tickLowerSlot = tickSlot pSlot tickLower)
    (hp4_eq : pSlot4 = pSlot + Bytes.toU256 [0x04])
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  subst htickL_eq hp4_eq
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have hd20 : (deltaPtr + Bytes.toU256 [0x20]).toNat = deltaPtr.toNat + 0x20 :=
    toNat_add_byte_of_lt deltaPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1b70_c26] at hs
  step_slice_all
  norm_stack hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 169) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv169 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1b7e_c26] at hs
  step_slice_all
  norm_stack hst
  apply cps_sstore_at hs hc hst hm (fun hw hkey _ =>
    htickL 0 _ hw (hkey.trans (tickWord_0 pSlot tickLower)) (tickStoreKind.packedLower hs))
  intro nx hs hc hst hm
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  rw [hd20] at hm1
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  step_slice_nom_all
  rw [h0n] at hm3 hst
  rw [h20n] at hm4
  rw [h40n] at hst
  have htu : keccakBytes (m4.read 0 0x40).1 = tickSlot pSlot tickUpper := by
    rw [tickSlot]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)), wordAt_of_mstore_self hm3]
      rfl
    · rw [show (0 + 32 : Nat) = 0x20 from rfl, wordAt_of_mstore_self hm4]
      rfl
  have hm4_words : m4.wordAt 0x80 = pSlot ∧ m4.wordAt 0x40 = pFmp ∧
      m4.wordAt posParamsPtr.toNat = owner.toU256 ∧
      m4.wordAt (posParamsPtr.toNat + 0xa0) = salt := by
    have hpre : ∀ (ma mb : Memory) {addr : Nat} {val : U256},
        mb.ByteEq (ma.write addr val.toBytes) →
        (addr + 32 ≤ 0x80 ∨ 0x80 + 32 ≤ addr) →
        (addr + 32 ≤ 0x40 ∨ 0x40 + 32 ≤ addr) →
        (addr + 32 ≤ posParamsPtr.toNat ∨ posParamsPtr.toNat + 32 ≤ addr) →
        (addr + 32 ≤ posParamsPtr.toNat + 0xa0 ∨ posParamsPtr.toNat + 0xa0 + 32 ≤ addr) →
        (ma.wordAt 0x80 = pSlot ∧ ma.wordAt 0x40 = pFmp ∧
          ma.wordAt posParamsPtr.toNat = owner.toU256 ∧
          ma.wordAt (posParamsPtr.toNat + 0xa0) = salt) →
        (mb.wordAt 0x80 = pSlot ∧ mb.wordAt 0x40 = pFmp ∧
          mb.wordAt posParamsPtr.toNat = owner.toU256 ∧
          mb.wordAt (posParamsPtr.toNat + 0xa0) = salt) := by
      intro ma mb addr val hmb h1 h2 h3 h4 ⟨pa, pb, pc, pd⟩
      exact ⟨(wordAt_of_mstore_disjoint hmb h1).trans pa,
        (wordAt_of_mstore_disjoint hmb h2).trans pb,
        (wordAt_of_mstore_disjoint hmb h3).trans pc,
        (wordAt_of_mstore_disjoint hmb h4).trans pd⟩
    refine hpre m3 m4 hm4 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ?_
    refine hpre m2 m3 hm3 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ?_
    refine hpre m1 m2 hm2 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) ?_
    exact hpre mem m1 hm1 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) ⟨hpSlot, hpfmp, hown, hsalt⟩
  obtain ⟨hpSlot4, hpfmp4, hown4, hsalt4⟩ := hm4_words
  refine cps_callNext_noSStore_noMem_1 (kIdx := 161) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv161U hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  exact c26_t1bbc_spec hs hc hst htu hm hpSlot4 hpfmp4 hpfmp_lo hpfmp_hi hown4 hsalt4
    hpos_lo hpos_lt hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool

private theorem c30_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {sval u1 tickLowerSlot liqBeforeL isFlipL pSlot4 u6 paramsPtr poolId deltaPtr hdOff
      hdLen tickUpper liq160 tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1dff_c30 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      sval :: u1 :: tickLowerSlot :: liqBeforeL :: isFlipL :: pSlot4 :: u6 :: paramsPtr ::
        poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 :: tickLower :: keyPtr ::
        posParamsPtr :: ret0 :: rest)
    (htickL_eq : tickLowerSlot = tickSlot pSlot tickLower)
    (hp4_eq : pSlot4 = pSlot + Bytes.toU256 [0x04])
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1dff_c30] at hs
  step_slice_all
  refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[26]? = some t_1b70_c26 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  exact c26_spec hs' hc' hst' htickL_eq hp4_eq hm' hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt
    hpos_lo hpos_lt hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool

/-! ### Top-level position update (`c16`), hook dispatch (`c31`–`c34`), and entry (`c222`, `c0`) -/

private theorem c16_t1b25_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1b25_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1b25_c16] at hs
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_slice_nom_all
  rw [h0n] at hm1 hst
  rw [h20n] at hm2
  rw [h80n] at hm2 hst
  rw [hpSlot] at hm2 hst
  rw [h40n] at hst
  have htl : keccakBytes (m2.read 0 0x40).1 = tickSlot pSlot tickLower := by
    rw [tickSlot]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [wordAt_of_mstore_disjoint hm2 (Or.inr (by omega)), wordAt_of_mstore_self hm1]
      rfl
    · rw [show (0 + 32 : Nat) = 0x20 from rfl, wordAt_of_mstore_self hm2]
      rfl
  have hm2_words : m2.wordAt 0x80 = pSlot ∧ m2.wordAt 0x40 = pFmp ∧
      m2.wordAt posParamsPtr.toNat = owner.toU256 ∧
      m2.wordAt (posParamsPtr.toNat + 0xa0) = salt := by
    have hpre : ∀ (ma mb : Memory) {addr : Nat} {val : U256},
        mb.ByteEq (ma.write addr val.toBytes) → addr + 32 ≤ 0x40 →
        (ma.wordAt 0x80 = pSlot ∧ ma.wordAt 0x40 = pFmp ∧
          ma.wordAt posParamsPtr.toNat = owner.toU256 ∧
          ma.wordAt (posParamsPtr.toNat + 0xa0) = salt) →
        (mb.wordAt 0x80 = pSlot ∧ mb.wordAt 0x40 = pFmp ∧
          mb.wordAt posParamsPtr.toNat = owner.toU256 ∧
          mb.wordAt (posParamsPtr.toNat + 0xa0) = salt) := by
      intro ma mb addr val hmb ha ⟨pa, pb, pc, pd⟩
      exact ⟨(wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pa,
        (wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pb,
        (wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pc,
        (wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pd⟩
    refine hpre m1 m2 hm2 (by omega) ?_
    exact hpre mem m1 hm1 (by omega) ⟨hpSlot, hpfmp, hown, hsalt⟩
  obtain ⟨hpSlot2, hpfmp2, hown2, hsalt2⟩ := hm2_words
  refine cps_callNext_noSStore_noMem_1 (kIdx := 161) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv161 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1b61_c16] at hs
  step_slice_all
  norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c26_spec hs hc hst htl rfl hm hpSlot2 hpfmp2
      hpfmp_lo hpfmp_hi hown2 hsalt2 hpos_lo hpos_lt hdelta_lo hdelta_hi
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1dee_c16] at hs
    step_slice_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c30_spec hs hc hst htl rfl hm hpSlot2 hpfmp2
        hpfmp_lo hpfmp_hi hown2 hsalt2 hpos_lo hpos_lt hdelta_lo hdelta_hi
        hposW htickL htickU hbitmap hpool
    · intro nx _ hs hc hst hm
      dsimp only [t_1e05_c16] at hs
      step_slice_all
      have hskey1 : keccakBytes (m2.read 0 0x40).1 + Bytes.toU256 [0x01] =
          tickWord pSlot tickLower 1 := by
        rw [htl]; exact tickWord_1 pSlot tickLower
      have hskey2 : keccakBytes (m2.read 0 0x40).1 + Bytes.toU256 [0x02] =
          tickWord pSlot tickLower 2 := by
        rw [htl]; exact tickWord_2 pSlot tickLower
      apply cps_sstore hs hc hst hm (fun w hw hkey => htickL 1 w hw (hkey.trans hskey1) (.inl (by decide)))
      intro nx hs hc hst hm
      step_slice_all
      apply cps_sstore hs hc hst hm (fun w hw hkey => htickL 2 w hw (hkey.trans hskey2) (.inl (by decide)))
      intro nx hs hc hst hm
      step_slice_all
      refine cps_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
      rw [show cert.prog[30]? = some t_1dff_c30 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c30_spec hs' hc' hst' htl rfl hm' hpSlot2
        hpfmp2 hpfmp_lo hpfmp_hi hown2 hsalt2 hpos_lo hpos_lt hdelta_lo hdelta_hi
        hposW htickL htickU hbitmap hpool

private theorem c16_t15d0_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {paramsPtr tickSpacing salt poolId hdLen hdOff tickUpper liq160 tickLower
      keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_15d0_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      (Bytes.toU256 [0xc0] + posParamsPtr) :: tickSpacing :: salt :: poolId :: paramsPtr ::
        hdLen :: hdOff :: tickUpper :: liq160 :: tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hc0 : (Bytes.toU256 [0xc0] + posParamsPtr).toNat = posParamsPtr.toNat + 0xc0 :=
    toNat_byte_add_of_lt [0xc0] 0xc0 posParamsPtr rfl (Nat.lt_trans (by omega) hpow)
  have h20 : (posParamsPtr + Bytes.toU256 [0x20]).toNat = posParamsPtr.toNat + 0x20 :=
    toNat_add_byte_of_lt posParamsPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have h40 : (posParamsPtr + Bytes.toU256 [0x40]).toNat = posParamsPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt posParamsPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  have h60 : (posParamsPtr + Bytes.toU256 [0x60]).toNat = posParamsPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt posParamsPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have h80 : (posParamsPtr + Bytes.toU256 [0x80]).toNat = posParamsPtr.toNat + 0x80 :=
    toNat_add_byte_of_lt posParamsPtr [0x80] 0x80 rfl (Nat.lt_trans (by omega) hpow)
  have ha0 : (posParamsPtr + Bytes.toU256 [0xa0]).toNat = posParamsPtr.toNat + 0xa0 :=
    toNat_add_byte_of_lt posParamsPtr [0xa0] 0xa0 rfl (Nat.lt_trans (by omega) hpow)
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_15d0_c16] at hs
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  rw [h40n] at hm1
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  rw [h20] at hm3
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  rw [h40] at hm4
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m5 hs hc hst hm hm5 => ?_
  rw [h60] at hm5
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m6 hs hc hst hm hm6 => ?_
  rw [h80] at hm6
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m7 hs hc hst hm hm7 => ?_
  rw [ha0] at hm7
  step_slice_nom_all
  norm_stack hst
  let deltaPtr := Bytes.toU256 [0xc0] + posParamsPtr
  have hm7_80 : m7.wordAt 0x80 = pSlot := by
    rw [wordAt_of_mstore_disjoint hm7 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm3 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm2 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm1 (Or.inl (by omega))]
    exact hpSlot
  have hm7_40 : m7.wordAt 0x40 = deltaPtr := by
    rw [wordAt_of_mstore_disjoint hm7 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm3 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm2 (Or.inr (by omega)),
      wordAt_of_mstore_self hm1]
  have hm7_own : m7.wordAt posParamsPtr.toNat = ctx.caller.toU256 := by
    rw [wordAt_of_mstore_disjoint hm7 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm3 (Or.inr (by omega)),
      wordAt_of_mstore_self hm2]
  have hm7_salt : m7.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
    wordAt_of_mstore_self hm7
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_15ff_c16] at hs
    step_slice_nom_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_1626_c16] at hs
      step_slice_nom_all
      apply cps_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_1630_c16] at hs
        step_slice_nom_all
        rw [h40n, hm7_40] at hst
        refine cps_callNext hs hc hst hm
          (fun nx' g' endK hg' hs' hc' hst' hm' => by
            rw [show cert.prog[143]? = some t_2dda_c143 from rfl] at hg'
            obtain ⟨rfl⟩ := Option.some.inj hg'
            exact c143_spec hs' hc' hst' hm')
          fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
        obtain ⟨hst', hm143, hd_le_pfmp, hpfmp_lt⟩ := hq
        let pFmp := deltaPtr + Nat.toU256 0x80
        have hm143_80 : mid.start.state.memory.wordAt 0x80 = pSlot :=
          (wordAt_of_mstore_disjoint hm143 (Or.inl (by omega))).trans hm7_80
        have hm143_40 : mid.start.state.memory.wordAt 0x40 = pFmp :=
          wordAt_of_mstore_self hm143
        have hm143_own : mid.start.state.memory.wordAt posParamsPtr.toNat = ctx.caller.toU256 :=
          (wordAt_of_mstore_disjoint hm143 (Or.inl (by omega))).trans hm7_own
        have hm143_salt : mid.start.state.memory.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
          (wordAt_of_mstore_disjoint hm143 (Or.inl (by omega))).trans hm7_salt
        have hm := Memory.byteEq_refl mid.start.state.memory
        have hc := hmctx
        have hs := hs2
        have hst := hst'
        have hdl : deltaPtr.toNat = posParamsPtr.toNat + 0xc0 := hc0
        have hdelta_lt : deltaPtr.toNat < 2 ^ 64 := by omega
        have hpFmp_eq : pFmp.toNat = deltaPtr.toNat + 0x80 :=
          U256.toNat_add_toU256_of_lt (Nat.lt_trans (by omega) hpow)
        have hd20 : (deltaPtr + Bytes.toU256 [0x20]).toNat = deltaPtr.toNat + 0x20 :=
          toNat_add_byte_of_lt deltaPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
        have hd40 : (deltaPtr + Bytes.toU256 [0x40]).toNat = deltaPtr.toNat + 0x40 :=
          toNat_add_byte_of_lt deltaPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
        have hd60 : (deltaPtr + Bytes.toU256 [0x60]).toNat = deltaPtr.toNat + 0x60 :=
          toNat_add_byte_of_lt deltaPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
        dsimp only [t_163c_c16] at hs
        step_slice_nom_all
        refine cps_mstore_opaque hs hc hst hm fun nx m8 hs hc hst hm hm8 => ?_
        step_slice_nom_all
        refine cps_mstore_opaque hs hc hst hm fun nx m9 hs hc hst hm hm9 => ?_
        rw [hd20] at hm9
        step_slice_nom_all
        refine cps_mstore_opaque hs hc hst hm fun nx m10 hs hc hst hm hm10 => ?_
        rw [hd40] at hm10
        step_slice_nom_all
        refine cps_mstore_opaque hs hc hst hm fun nx m11 hs hc hst hm hm11 => ?_
        rw [hd60] at hm11
        step_slice_nom_all
        have hpos_a0 : (posParamsPtr + Bytes.toU256 [0xa0]).toNat = posParamsPtr.toNat + 0xa0 := ha0
        have hpre_d : ∀ (ma mb : Memory) {addr : Nat} {val : U256},
            mb.ByteEq (ma.write addr val.toBytes) →
            posParamsPtr.toNat + 0xc0 ≤ addr → addr ≤ posParamsPtr.toNat + 0x120 →
            (ma.wordAt 0x80 = pSlot ∧ ma.wordAt 0x40 = pFmp ∧
              ma.wordAt posParamsPtr.toNat = ctx.caller.toU256 ∧
              ma.wordAt (posParamsPtr.toNat + 0xa0) = salt) →
            (mb.wordAt 0x80 = pSlot ∧ mb.wordAt 0x40 = pFmp ∧
              mb.wordAt posParamsPtr.toNat = ctx.caller.toU256 ∧
              mb.wordAt (posParamsPtr.toNat + 0xa0) = salt) := by
          intro ma mb addr val hmb ha1 ha2 ⟨pa, pb, pc, pd⟩
          exact ⟨(wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pa,
            (wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pb,
            (wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pc,
            (wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pd⟩
        have hm11_words : m11.wordAt 0x80 = pSlot ∧ m11.wordAt 0x40 = pFmp ∧
            m11.wordAt posParamsPtr.toNat = ctx.caller.toU256 ∧
            m11.wordAt (posParamsPtr.toNat + 0xa0) = salt := by
          refine hpre_d m10 m11 hm11 (by omega) (by omega) ?_
          refine hpre_d m9 m10 hm10 (by omega) (by omega) ?_
          refine hpre_d m8 m9 hm9 (by omega) (by omega) ?_
          exact hpre_d mid.start.state.memory m8 hm8 (by omega) (by omega)
            ⟨hm143_80, hm143_40, hm143_own, hm143_salt⟩
        obtain ⟨hpSlot11, hpfmp11, hown11, hsalt11⟩ := hm11_words
        apply cps_branch hs hc hst hm
        · intro nx _ hs hc hst hm
          exact c17_spec hs hc hst hm hpSlot11 hpfmp11 (by omega) hpfmp_lt hown11 hsalt11
            (by omega) hpos_lt hposW htickL htickU hpool
        · intro nx _ hs hc hst hm
          exact c16_t1b25_spec hs hc hst hm hpSlot11 hpfmp11 (by omega) hpfmp_lt hown11 hsalt11
            hpos_lo hpos_lt (by omega) (by omega) hposW htickL htickU hbitmap hpool
      · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
    · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
  · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs

private theorem c16_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {x0 x1 hdLen paramsPtr hdOff keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1587_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      x0 :: x1 :: hdLen :: paramsPtr :: hdOff :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (hp_lt : paramsPtr.toNat < 2 ^ 64) (hk_lt : keyPtr.toNat < 2 ^ 64)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hp20 : (paramsPtr + Bytes.toU256 [0x20]).toNat = paramsPtr.toNat + 0x20 :=
    toNat_add_byte_of_lt paramsPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have hp40 : (paramsPtr + Bytes.toU256 [0x40]).toNat = paramsPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt paramsPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  have hp60 : (paramsPtr + Bytes.toU256 [0x60]).toNat = paramsPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt paramsPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have hk60 : (keyPtr + Bytes.toU256 [0x60]).toNat = keyPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt keyPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1587_c16] at hs
  step_slice_all
  norm_stack hst
  rw [hp20, hp40, htL, htU, htL_se, htU_se] at hst
  refine cps_callNext_noSStore_noMem_1 (kIdx := 160) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx liq160 hs hc hst hm => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_15a5_c16] at hs
  step_slice_all
  norm_stack hst
  rw [hp60, hk60, h40n, hsalt] at hst
  apply cps_branch hs hc hst hm
  · intro nx hwz hs hc hst hm
    rcases u256_or_eq_zero_iff.mp hwz with ⟨hgt, hlt⟩
    have hmax64 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
        Nat.toU256 0xffffffffffffffff := by decide
    rw [hmax64] at hgt
    have hc0_lt : (Bytes.toU256 [0xc0] + mem.wordAt 0x40).toNat < 2 ^ 64 :=
      toNat_lt_64_of_gtCheck_max64_eq_zero (by rw [U256.add_comm]; exact hgt)
    have hc0_le : (mem.wordAt 0x40).toNat ≤ (Bytes.toU256 [0xc0] + mem.wordAt 0x40).toNat :=
      toNat_le_of_ltCheck_eq_zero (by rw [U256.add_comm]; exact hlt)
    have hc0_eq : (Bytes.toU256 [0xc0] + mem.wordAt 0x40).toNat = (mem.wordAt 0x40).toNat + 0xc0 :=
      toNat_add_const_of_le rfl (by decide) hc0_le
    rw [U256.add_comm] at hst
    exact c16_t15d0_spec hs hc hst hm hpSlot hfmp_lo (by omega)
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs _ _ _
    exact spineSeg_of_noSStore (by decide +kernel) hs

private theorem c32_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1f64_c32 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (hp_lt : paramsPtr.toNat < 2 ^ 64) (hk_lt : keyPtr.toNat < 2 ^ 64)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1f64_c32] at hs
  step_slice_all
  refine cps_jump hs hc hst hm fun nx g hg hs' hc' hst' hm' => ?_
  rw [show cert.prog[16]? = some t_1587_c16 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c16_spec hs' hc' hst' hm' hpSlot hfmp_lo htL htU hsalt hp_lt hk_lt htL_se htU_se
    hposW htickL htickU hbitmap hpool

private theorem c34_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1f79_c34 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (hp_lt : paramsPtr.toNat < 2 ^ 64) (hk_lt : keyPtr.toNat < 2 ^ 64)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_1f79_c34] at hs
  step_slice_all
  refine cps_jump hs hc hst hm fun nx g hg hs' hc' hst' hm' => ?_
  rw [show cert.prog[32]? = some t_1f64_c32 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c32_spec hs' hc' hst' hm' hpSlot hfmp_lo htL htU hsalt hp_lt hk_lt htL_se htU_se
    hposW htickL htickU hbitmap hpool

private theorem c33_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {u0 cond hooksMasked hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1f73_c33 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: cond :: hooksMasked :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hhd : hdLen.toNat < 2 ^ 64)
    (hpara_lo : 0x80 ≤ paramsPtr.toNat) (hpara_hi : paramsPtr.toNat + 0x80 ≤ 0x1c0)
    (hkey_lo : 0x40 ≤ keyPtr.toNat) (hkey_lt : keyPtr.toNat < 2 ^ 64)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hpow63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hpow160 : (2 : Nat) ^ 64 + 0x200 < 2 ^ 160 := by decide
  have hpow200 : (2 : Nat) ^ 64 < 2 ^ 200 := by decide
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1f73_c33] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c34_spec hs hc hst hm hpSlot hfmp_lo htL htU hsalt (by omega) hkey_lt htL_se htU_se
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1f7f_c33] at hs
    step_slice_nom_all
    refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    rw [h40n] at hm1
    step_slice_nom_all
    norm_stack hst
    rw [h40n] at hst
    generalize hfmp_eq : mem.wordAt 0x40 = fmp at hfmp_lo hfmp_hi hst hm1
    clear hfmp_eq
    have hf20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 :=
      toNat_add_byte_of_lt fmp [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
    have hf24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 :=
      toNat_add_byte_of_lt fmp [0x24] 0x24 rfl (Nat.lt_trans (by omega) hpow)
    rw [hf20] at hm1
    have hag1 : m1.AgreeOn 0x40 0x1c0 mem :=
      Memory.agreeOn_of_byteEq_left hm1 (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ (by omega))
    refine cps_callNext
      (Qk := fun _ mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: fmp :: Bytes.toU256 [0x12, 0xaa] :: hooksMasked ::
            fmp :: Bytes.toU256 [0x1f, 0xc1] :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId ::
            ret0 :: rest ∧
          fmp.toNat + 0x24 ≤ endPtr.toNat ∧
          endPtr.toNat ≤ fmp.toNat + 0x24 + 0x160 + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 m1)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[171]? = some t_36cb_c171 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        have hres := c171_spec (P := P) hs' hc' hst' hm' hkey_lo hkey_lt (by omega) (by omega)
          (by rw [hf24]; omega) (by rw [hf24]; omega) hhd
        rw [hf24] at hres
        exact hres)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨endPtr, hstk171, hend_lo, hend_hi, hag171⟩ := hq
    have hag_m171 : mid.start.state.memory.AgreeOn 0x40 0x1c0 mem := hag171.trans hag1
    have hs := hs2
    have hc := hmctx
    have hst := hstk171
    have hm := Memory.byteEq_refl mid.start.state.memory
    dsimp only [t_1f36_c33] at hs
    step_slice_nom_all
    refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    step_slice_nom_all
    have hag2 : m2.AgreeOn 0x40 0x1c0 mem :=
      (Memory.agreeOn_of_byteEq_left hm2
        (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ hfmp_lo)).trans hag_m171
    have hsz_eq : ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat =
        endPtr.toNat - fmp.toNat - 0x20 :=
      toNat_sub_sub_20 (by omega)
        (by have h100 : (2 : Nat) ^ 65 < 2 ^ 256 := by decide
            omega)
    refine cps_callNext
      (Qk := fun _ mid =>
        let newPtr := fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
        mid.start.state.stack =
          hooksMasked :: fmp :: Bytes.toU256 [0x1f, 0xc1] :: hdOff :: paramsPtr :: hdLen ::
            keyPtr :: poolId :: ret0 :: rest ∧
          mid.start.state.memory.ByteEq (m2.write 0x40 newPtr.toBytes) ∧
          fmp.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c138_spec hs' hc' hst' hm')
      fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' => ?_
    obtain ⟨hst138, hm138, hfmp_le_new, hnew_lt64⟩ := hq2
    have hfmp_new_self : mid2.start.state.memory.wordAt fmp.toNat =
        ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]) := by
      rw [wordAt_of_mstore_disjoint hm138 (Or.inl (by omega)), wordAt_of_mstore_self hm2]
    have hsz160 : (mid2.start.state.memory.wordAt fmp.toNat).toNat < 2 ^ 160 := by
      rw [hfmp_new_self, hsz_eq]
      omega
    have hnew_40 : mid2.start.state.memory.wordAt 0x40 =
        fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) :=
      wordAt_of_mstore_self hm138
    have hag138 : mid2.start.state.memory.AgreeOn 0x80 0x1c0 mem :=
      ((Memory.agreeOn_of_byteEq_left hm138
        (Memory.agreeOn_write_of_lt _ 0x80 0x1c0 _ _ (by rw [U256.length_toBytes]; omega)))).trans
        (Memory.agreeOn_mono hag2 (by omega) (le_refl _))
    have hs := hs2'
    have hc := hmctx2
    have hst := hst138
    have hm := Memory.byteEq_refl mid2.start.state.memory
    dsimp only [t_12aa_c33] at hs
    step_slice_all
    refine cps_callNext
      (Qk := fun _ mid =>
        (∃ rv : U256, mid.start.state.stack =
          rv :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest) ∧
        mid.start.state.memory.AgreeOn 0x80 0x1c0 mid2.start.state.memory ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c139_spec hs' hc' hst' hm' hn hsz160
          (by rw [hnew_40]; omega) (by rw [hnew_40]; omega))
      fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 => ?_
    obtain ⟨⟨rv139, hstk139⟩, hag139, hfmp3_lo⟩ := hq3
    have hag_fin : mid3.start.state.memory.AgreeOn 0x80 0x1c0 mem := hag139.trans hag138
    have hpSlot3 : mid3.start.state.memory.wordAt 0x80 = pSlot :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hpSlot
    have htL3 : mid3.start.state.memory.wordAt paramsPtr.toNat = tickLower :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htL
    have htU3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x20) = tickUpper :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htU
    have hsalt3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x60) = salt :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hsalt
    have hs := hs3
    have hc := hmctx3
    have hst := hstk139
    have hm := Memory.byteEq_refl mid3.start.state.memory
    dsimp only [t_1fc1_c33] at hs
    step_slice_all
    refine cps_jump hs hc hst hm fun nx'' g hg hs' hc' hst' hm' => ?_
    rw [show cert.prog[34]? = some t_1f79_c34 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c34_spec hs' hc' hst' hm' hpSlot3 hfmp3_lo htL3 htU3 hsalt3 (by omega) hkey_lt
      htL_se htU_se hposW htickL htickU hbitmap hpool

private theorem c31_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {b0 b1 hooks hooksMasked hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1eed_c31 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      b0 :: b1 :: hooks :: hooksMasked :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId ::
        ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hhd : hdLen.toNat < 2 ^ 64)
    (hpara_lo : 0x80 ≤ paramsPtr.toNat) (hpara_hi : paramsPtr.toNat + 0x80 ≤ 0x1c0)
    (hkey_lo : 0x40 ≤ keyPtr.toNat) (hkey_lt : keyPtr.toNat < 2 ^ 64)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hpow63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hpow160 : (2 : Nat) ^ 64 + 0x200 < 2 ^ 160 := by decide
  have hpow200 : (2 : Nat) ^ 64 < 2 ^ 200 := by decide
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1eed_c31] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1ef3_c31] at hs
    step_slice_nom_all
    refine cps_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    rw [h40n] at hm1
    step_slice_nom_all
    norm_stack hst
    rw [h40n] at hst
    generalize hfmp_eq : mem.wordAt 0x40 = fmp at hfmp_lo hfmp_hi hst hm1
    clear hfmp_eq
    have hf20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 :=
      toNat_add_byte_of_lt fmp [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
    have hf24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 :=
      toNat_add_byte_of_lt fmp [0x24] 0x24 rfl (Nat.lt_trans (by omega) hpow)
    rw [hf20] at hm1
    have hag1 : m1.AgreeOn 0x40 0x1c0 mem :=
      Memory.agreeOn_of_byteEq_left hm1 (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ (by omega))
    refine cps_callNext
      (Qk := fun _ mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: fmp :: Bytes.toU256 [0x12, 0xaa] :: hooksMasked ::
            fmp :: Bytes.toU256 [0x1f, 0x62] :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId ::
            ret0 :: rest ∧
          fmp.toNat + 0x24 ≤ endPtr.toNat ∧
          endPtr.toNat ≤ fmp.toNat + 0x24 + 0x160 + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 m1)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[171]? = some t_36cb_c171 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        have hres := c171_spec (P := P) hs' hc' hst' hm' hkey_lo hkey_lt (by omega) (by omega)
          (by rw [hf24]; omega) (by rw [hf24]; omega) hhd
        rw [hf24] at hres
        exact hres)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨endPtr, hstk171, hend_lo, hend_hi, hag171⟩ := hq
    have hag_m171 : mid.start.state.memory.AgreeOn 0x40 0x1c0 mem := hag171.trans hag1
    have hs := hs2
    have hc := hmctx
    have hst := hstk171
    have hm := Memory.byteEq_refl mid.start.state.memory
    dsimp only [t_1f36_c31] at hs
    step_slice_nom_all
    refine cps_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    step_slice_nom_all
    have hag2 : m2.AgreeOn 0x40 0x1c0 mem :=
      (Memory.agreeOn_of_byteEq_left hm2
        (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ hfmp_lo)).trans hag_m171
    have hsz_eq : ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat =
        endPtr.toNat - fmp.toNat - 0x20 :=
      toNat_sub_sub_20 (by omega)
        (by have h100 : (2 : Nat) ^ 65 < 2 ^ 256 := by decide
            omega)
    refine cps_callNext
      (Qk := fun _ mid =>
        let newPtr := fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
        mid.start.state.stack =
          hooksMasked :: fmp :: Bytes.toU256 [0x1f, 0x62] :: hdOff :: paramsPtr :: hdLen ::
            keyPtr :: poolId :: ret0 :: rest ∧
          mid.start.state.memory.ByteEq (m2.write 0x40 newPtr.toBytes) ∧
          fmp.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c138_spec hs' hc' hst' hm')
      fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' => ?_
    obtain ⟨hst138, hm138, hfmp_le_new, hnew_lt64⟩ := hq2
    have hfmp_new_self : mid2.start.state.memory.wordAt fmp.toNat =
        ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]) := by
      rw [wordAt_of_mstore_disjoint hm138 (Or.inl (by omega)), wordAt_of_mstore_self hm2]
    have hsz160 : (mid2.start.state.memory.wordAt fmp.toNat).toNat < 2 ^ 160 := by
      rw [hfmp_new_self, hsz_eq]
      omega
    have hnew_40 : mid2.start.state.memory.wordAt 0x40 =
        fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) :=
      wordAt_of_mstore_self hm138
    have hag138 : mid2.start.state.memory.AgreeOn 0x80 0x1c0 mem :=
      ((Memory.agreeOn_of_byteEq_left hm138
        (Memory.agreeOn_write_of_lt _ 0x80 0x1c0 _ _ (by rw [U256.length_toBytes]; omega)))).trans
        (Memory.agreeOn_mono hag2 (by omega) (le_refl _))
    have hs := hs2'
    have hc := hmctx2
    have hst := hst138
    have hm := Memory.byteEq_refl mid2.start.state.memory
    dsimp only [t_12aa_c31] at hs
    step_slice_all
    refine cps_callNext
      (Qk := fun _ mid =>
        (∃ rv : U256, mid.start.state.stack =
          rv :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest) ∧
        mid.start.state.memory.AgreeOn 0x80 0x1c0 mid2.start.state.memory ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c139_spec hs' hc' hst' hm' hn hsz160
          (by rw [hnew_40]; omega) (by rw [hnew_40]; omega))
      fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 => ?_
    obtain ⟨⟨rv139, hstk139⟩, hag139, hfmp3_lo⟩ := hq3
    have hag_fin : mid3.start.state.memory.AgreeOn 0x80 0x1c0 mem := hag139.trans hag138
    have hpSlot3 : mid3.start.state.memory.wordAt 0x80 = pSlot :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hpSlot
    have htL3 : mid3.start.state.memory.wordAt paramsPtr.toNat = tickLower :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htL
    have htU3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x20) = tickUpper :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htU
    have hsalt3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x60) = salt :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hsalt
    have hs := hs3
    have hc := hmctx3
    have hst := hstk139
    have hm := Memory.byteEq_refl mid3.start.state.memory
    dsimp only [t_1f62_c31] at hs
    iterate 2 step_slice
    exact c32_spec hs hc hst hm hpSlot3 hfmp3_lo htL3 htU3 hsalt3 (by omega) hkey_lt
      htL_se htU_se hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1f6b_c31] at hs
    step_slice_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c33_spec hs hc hst hm hn hpSlot hfmp_lo hfmp_hi hhd hpara_lo hpara_hi hkey_lo hkey_lt
        htL htU hsalt htL_se htU_se hposW htickL htickU hbitmap hpool
    · intro nx _ hs hc hst hm
      dsimp only [t_1fc8_c31] at hs
      step_slice_all
      refine cps_jump hs hc hst hm fun nx' g hg hs' hc' hst' hm' => ?_
      rw [show cert.prog[33]? = some t_1f73_c33 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c33_spec hs' hc' hst' hm' hn hpSlot hfmp_lo hfmp_hi hhd hpara_lo hpara_hi hkey_lo
        hkey_lt htL htU hsalt htL_se htU_se hposW htickL htickU hbitmap hpool

private theorem c222_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {key : PoolKey} {params : ModifyLiquidityParams}
    (hs : SFunc.RunSpine cert nd t_144f_c222 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hn : ctx.block.rules.stateGas = none)
    (hcall : ModifyLiquidityCall ctx.calldata key params)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w =
        positionWord (poolSlot (poolId key)) ctx.caller
          params.tickLower params.tickUpper params.salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node), IsSStoreNode w →
      SStoreKey w = tickBitmapSlot (poolSlot (poolId key)) wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot (poolSlot (poolId key)) → P w) :
    SpineSeg P (fun _ => False) nd none := by
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  have ha0n : (Bytes.toU256 [0xa0]).toNat = 0xa0 := rfl
  have ha4n : (Bytes.toU256 [0xa4]).toNat = 0xa4 := rfl
  have hc4n : (Bytes.toU256 [0xc4]).toNat = 0xc4 := rfl
  have he4n : (Bytes.toU256 [0xe4]).toNat = 0xe4 := rfl
  have h104n : (Bytes.toU256 [0x01, 0x04]).toNat = 0x104 := by decide
  have h124n : (Bytes.toU256 [0x01, 0x24]).toNat = 0x124 := by decide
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
        fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
      obtain ⟨hst133, hm133, _, _, hw04, hw24, hw44, hw64, hw84⟩ := hq
      rw [hfmp] at hst133 hm133
      have ha0_eq : (Nat.toU256 0xa0).toNat = 0xa0 := by decide
      have hk04_eq : calldataWord ctx.calldata 0x04 = key.currency0.toU256 := hcall.2.2.1
      have hk24_eq : calldataWord ctx.calldata 0x24 = key.currency1.toU256 := hcall.2.2.2.1
      have hk44_eq : calldataWord ctx.calldata 0x44 = key.fee := hcall.2.2.2.2.1
      have hk64_eq : calldataWord ctx.calldata 0x64 = key.tickSpacing := hcall.2.2.2.2.2.1
      have hk84_eq : calldataWord ctx.calldata 0x84 = key.hooks.toU256 := hcall.2.2.2.2.2.2.1
      rw [ha0_eq, hk04_eq, hk24_eq, hk44_eq, hk64_eq, hk84_eq] at hm133
      have hkey_words :
          mid.start.state.memory.wordAt 0xa0 = key.currency0.toU256 ∧
          mid.start.state.memory.wordAt 0xc0 = key.currency1.toU256 ∧
          mid.start.state.memory.wordAt 0xe0 = key.fee ∧
          mid.start.state.memory.wordAt 0x100 = key.tickSpacing ∧
          mid.start.state.memory.wordAt 0x120 = key.hooks.toU256 ∧
          mid.start.state.memory.wordAt 0x40 = Nat.toU256 0x140 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xa0 (0xa0 + 0x60) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xa0 (0xa0 + 0x40) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xa0 (0xa0 + 0x20) _ (Or.inr (by omega)),
            Memory.wordAt_write_self]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xc0 (0xa0 + 0x60) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xc0 (0xa0 + 0x40) _ (Or.inr (by omega)),
            show (0xc0 : Nat) = 0xa0 + 0x20 from rfl, Memory.wordAt_write_self]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xe0 (0xa0 + 0x60) _ (Or.inr (by omega)),
            show (0xe0 : Nat) = 0xa0 + 0x40 from rfl, Memory.wordAt_write_self]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            show (0x100 : Nat) = 0xa0 + 0x60 from rfl, Memory.wordAt_write_self]
        · rw [show (0x120 : Nat) = 0xa0 + 0x80 from rfl, wordAt_of_mstore_self hm133]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 (0xa0 + 0x60) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 (0xa0 + 0x40) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 (0xa0 + 0x20) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 0xa0 _ (Or.inr (by omega)),
            Memory.wordAt_write_self]
          decide
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hfmp1⟩ := hkey_words
      have hs := hs2
      have hc := hmctx
      have hst := hst133
      have hm := Memory.byteEq_refl mid.start.state.memory
      dsimp only [t_1488_c222] at hs
      step_slice_all
      apply cps_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_14b3_c222] at hs
        step_slice_all
        rw [h40n, hfmp1] at hst
        norm_stack hst
        refine cps_callNext hs hc hst hm
          (fun nx' g' endK hg' hs' hc' hst' hm' => by
            rw [show cert.prog[143]? = some t_2dda_c143 from rfl] at hg'
            obtain ⟨rfl⟩ := Option.some.inj hg'
            exact c143_spec hs' hc' hst' hm')
          fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' => ?_
        obtain ⟨hst143, hm143, _, _⟩ := hq2
        rw [show Nat.toU256 0x140 + Nat.toU256 0x80 = Nat.toU256 0x1c0 from by decide] at hm143
        have hfmp2 : mid2.start.state.memory.wordAt 0x40 = Nat.toU256 0x1c0 :=
          wordAt_of_mstore_self hm143
        have hag_k2 : mid2.start.state.memory.AgreeOn 0xa0 0x140 mid.start.state.memory :=
          Memory.agreeOn_of_byteEq_left hm143
            (Memory.agreeOn_write_of_lt _ 0xa0 0x140 _ _ (by rw [U256.length_toBytes]; omega))
        have hk0' : mid2.start.state.memory.wordAt 0xa0 = key.currency0.toU256 :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk0
        have hk1' : mid2.start.state.memory.wordAt 0xc0 = key.currency1.toU256 :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk1
        have hk2' : mid2.start.state.memory.wordAt 0xe0 = key.fee :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk2
        have hk3' : mid2.start.state.memory.wordAt 0x100 = key.tickSpacing :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk3
        have hk4' : mid2.start.state.memory.wordAt 0x120 = key.hooks.toU256 :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk4
        have hs := hs2'
        have hc := hmctx2
        have hst := hst143
        have hm := Memory.byteEq_refl mid2.start.state.memory
        dsimp only [t_14bf_c222] at hs
        step_slice_all
        rw [ha4n, hcall.2.2.2.2.2.2.2.1] at hst
        apply cps_branch hs hc hst hm
        · intro nx htl_sub hs hc hst hm
          have htl_se : (Bytes.toU256 [0x02]).signextend params.tickLower = params.tickLower :=
            (c133_spec_u256_sub_eq_zero htl_sub).symm
          dsimp only [t_14cd_c222] at hs
          step_slice_nom_all
          refine cps_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
          rw [show (Nat.toU256 0x140).toNat = 0x140 from by decide] at hm3
          step_slice_nom_all
          rw [hc4n, hcall.2.2.2.2.2.2.2.2.1] at hst
          apply cps_branch hs hc hst hm
          · intro nx htu_sub hs hc hst hm
            have htu_se : (Bytes.toU256 [0x02]).signextend params.tickUpper = params.tickUpper :=
              (c133_spec_u256_sub_eq_zero htu_sub).symm
            dsimp only [t_14dc_c222] at hs
            step_slice_nom_all
            refine cps_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
            rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat = 0x160 from by decide] at hm4
            step_slice_nom_all
            refine cps_mstore_opaque hs hc hst hm fun nx m5 hs hc hst hm hm5 => ?_
            rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x40]).toNat = 0x180 from by decide] at hm5
            step_slice_nom_all
            refine cps_mstore_opaque hs hc hst hm fun nx m6 hs hc hst hm hm6 => ?_
            rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x60]).toNat = 0x1a0 from by decide] at hm6
            step_slice_nom_all
            rw [he4n] at hm5
            rw [h104n] at hm6
            rw [h124n] at hst
            rw [hcall.2.2.2.2.2.2.2.2.2.1] at hm5
            rw [hcall.2.2.2.2.2.2.2.2.2.2] at hm6
            have hm6_agree_k : m6.AgreeOn 0x40 0x140 mid2.start.state.memory := by
              refine Memory.AgreeOn.trans
                (Memory.agreeOn_of_byteEq_left hm6
                  (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))) ?_
              refine Memory.AgreeOn.trans
                (Memory.agreeOn_of_byteEq_left hm5
                  (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))) ?_
              refine Memory.AgreeOn.trans
                (Memory.agreeOn_of_byteEq_left hm4
                  (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))) ?_
              exact Memory.agreeOn_of_byteEq_left hm3
                (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))
            have hk0_6 : m6.wordAt 0xa0 = key.currency0.toU256 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk0'
            have hk1_6 : m6.wordAt 0xc0 = key.currency1.toU256 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk1'
            have hk2_6 : m6.wordAt 0xe0 = key.fee :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk2'
            have hk3_6 : m6.wordAt 0x100 = key.tickSpacing :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk3'
            have hk4_6 : m6.wordAt 0x120 = key.hooks.toU256 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk4'
            have hfmp_6 : m6.wordAt 0x40 = Nat.toU256 0x1c0 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hfmp2
            have hp0_6 : m6.wordAt 0x140 = params.tickLower := by
              rw [wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
                wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
                wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
                wordAt_of_mstore_self hm3]
            have hp1_6 : m6.wordAt 0x160 = params.tickUpper := by
              rw [wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
                wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
                wordAt_of_mstore_self hm4]
            have hp3_6 : m6.wordAt 0x1a0 = params.salt :=
              wordAt_of_mstore_self hm6
            apply cps_branch hs hc hst hm
            · intro nx _ hs hc hst hm
              dsimp only [t_1505_c222] at hs
              step_slice_all
              refine cps_callNext hs hc hst hm
                (fun nx' g' endK hg' hs' hc' hst' hm' => by
                  rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg'
                  obtain ⟨rfl⟩ := Option.some.inj hg'
                  exact c134_spec hs' hc' hst' hm')
                fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 => ?_
              obtain ⟨hst134, hm134, hhd_lt⟩ := hq3
              have hs := hs3
              have hc := hmctx3
              have hst := hst134
              have hm := hm134
              dsimp only [t_1512_c222] at hs
              step_slice_all
              apply cps_branch hs hc hst hm
              · intro nx _ hs hc hst hm
                dsimp only [t_153c_c222] at hs
                step_slice_all
                refine cps_callNext_noSStore_noMem_0 (kIdx := 135) (frameLen := 1) (by rfl)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
                  hs hc hst hm fun nx hs hc hst hm => ?_
                dsimp only [List.drop] at hst
                dsimp only [t_1543_c222] at hs
                step_slice_nom_all
                have hid : keccakBytes (m6.read (Nat.toU256 0xa0).toNat
                    (Bytes.toU256 [0xa0]).toNat).1 = poolId key := by
                  rw [show (Nat.toU256 0xa0).toNat = 0xa0 from by decide,
                    show (Bytes.toU256 [0xa0]).toNat = 160 from rfl, poolId, PoolKey.encode160]
                  exact congrArg keccakBytes
                    (Memory.read_five_words_eq m6 0xa0 hk0_6 hk1_6 hk2_6 hk3_6 hk4_6)
                rw [hid] at hst
                refine cps_mstore_opaque hs hc hst hm fun nx m7 hs hc hst hm hm7 => ?_
                step_slice_nom_all
                refine cps_mstore_opaque hs hc hst hm fun nx m8 hs hc hst hm hm8 => ?_
                step_slice_nom_all
                rw [show (Bytes.toU256 []).toNat = 0 from rfl] at hm7 hst
                rw [show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl] at hm8
                rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hst
                have hpslot : keccakBytes (m8.read 0 0x40).1 = poolSlot (poolId key) := by
                  rw [poolSlot, keccakTwoWords]
                  refine congrArg keccakBytes (Memory.read_two_words_eq m8 0 ?_ ?_)
                  · rw [wordAt_of_mstore_disjoint hm8 (Or.inr (by omega)), wordAt_of_mstore_self hm7]
                  · rw [show (0 + 32 : Nat) = 0x20 from rfl, wordAt_of_mstore_self hm8]
                    rfl
                rw [hpslot] at hst
                refine cps_mstore_opaque hs hc hst hm fun nx m9 hs hc hst hm hm9 => ?_
                step_slice_nom_all
                rw [h80n] at hm9 hst
                have hm9_80 : m9.wordAt 0x80 = poolSlot (poolId key) :=
                  wordAt_of_mstore_self hm9
                rw [hm9_80] at hst
                have hm9_agree : m9.AgreeOn 0xa0 0x1c0 m6 := by
                  refine Memory.AgreeOn.trans
                    (Memory.agreeOn_of_byteEq_left hm9
                      (Memory.agreeOn_write_of_lt _ 0xa0 0x1c0 _ _
                        (by rw [U256.length_toBytes]))) ?_
                  refine Memory.AgreeOn.trans
                    (Memory.agreeOn_of_byteEq_left hm8
                      (Memory.agreeOn_write_of_lt _ 0xa0 0x1c0 _ _
                        (by rw [U256.length_toBytes]; omega))) ?_
                  exact Memory.agreeOn_of_byteEq_left hm7
                    (Memory.agreeOn_write_of_lt _ 0xa0 0x1c0 _ _
                      (by rw [U256.length_toBytes]; omega))
                have hfmp9 : m9.wordAt 0x40 = Nat.toU256 0x1c0 := by
                  rw [wordAt_of_mstore_disjoint hm9 (Or.inr (by omega)),
                    wordAt_of_mstore_disjoint hm8 (Or.inl (by omega)),
                    wordAt_of_mstore_disjoint hm7 (Or.inl (by omega))]
                  exact hfmp_6
                have hp0_9 : m9.wordAt (Nat.toU256 0x140).toNat = params.tickLower := by
                  rw [show (Nat.toU256 0x140).toNat = 0x140 from by decide]
                  exact (Memory.wordAt_eq_of_agreeOn_off hm9_agree (by omega) (by omega)).trans hp0_6
                have hp1_9 : m9.wordAt ((Nat.toU256 0x140).toNat + 0x20) = params.tickUpper := by
                  rw [show (Nat.toU256 0x140).toNat + 0x20 = 0x160 from by decide]
                  exact (Memory.wordAt_eq_of_agreeOn_off hm9_agree (by omega) (by omega)).trans hp1_6
                have hp3_9 : m9.wordAt ((Nat.toU256 0x140).toNat + 0x60) = params.salt := by
                  rw [show (Nat.toU256 0x140).toNat + 0x60 = 0x1a0 from by decide]
                  exact (Memory.wordAt_eq_of_agreeOn_off hm9_agree (by omega) (by omega)).trans hp3_6
                refine cps_callNext_noSStore_noMem_0 (kIdx := 136) (frameLen := 2) (by rfl)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
                  hs hc hst hm fun nx hs hc hst hm => ?_
                dsimp only [List.drop] at hst
                dsimp only [t_1562_c222] at hs
                step_slice_all
                have hfmp9_nat : (m9.wordAt 0x40).toNat = 0x1c0 := by
                  rw [hfmp9]; exact U256.toNat_toU256_of_lt (by decide)
                have h63 : (0x1c0 : Nat) < 2 ^ 63 := by decide
                apply cps_branch hs hc hst hm
                · intro nx _ hs hc hst hm
                  exact c16_spec hs hc hst hm hm9_80 (by rw [hfmp9_nat])
                    hp0_9 hp1_9 hp3_9 (by decide) (by decide) htl_se htu_se hposW htickL htickU
                    hbitmap hpool
                · intro nx _ hs hc hst hm
                  dsimp only [t_1ede_c222] at hs
                  step_slice_all
                  apply cps_branch hs hc hst hm
                  · intro nx _ hs hc hst hm
                    exact c31_spec hs hc hst hm hn hm9_80
                      (by rw [hfmp9_nat]) (by rw [hfmp9_nat]; exact h63) hhd_lt
                      (by decide) (by decide) (by decide) (by decide)
                      hp0_9 hp1_9 hp3_9 htl_se htu_se hposW htickL htickU hbitmap hpool
                  · intro nx _ hs hc hst hm
                    dsimp only [t_1fd6_c222] at hs
                    step_slice_all
                    refine cps_jump hs hc hst hm fun nx' g hg hs' hc' hst' hm' => ?_
                    rw [show cert.prog[31]? = some t_1eed_c31 from rfl] at hg
                    obtain ⟨rfl⟩ := Option.some.inj hg
                    exact c31_spec hs' hc' hst' hm' hn hm9_80
                      (by rw [hfmp9_nat]) (by rw [hfmp9_nat]; exact h63) hhd_lt
                      (by decide) (by decide) (by decide) (by decide)
                      hp0_9 hp1_9 hp3_9 htl_se htu_se hposW htickL htickU hbitmap hpool
              · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
            · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
          · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
        · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
      · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
    · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs
  · intro nx _ hs _ _ _; exact spineSeg_of_noSStore (by decide +kernel) hs

private theorem c0_spec {nd : Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext}
    {mem : Memory} {key : PoolKey} {params : ModifyLiquidityParams}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hcall : ModifyLiquidityCall ctx.calldata key params)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w =
        positionWord (poolSlot (poolId key)) ctx.caller
          params.tickLower params.tickUpper params.salt off → P w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickLower off → tickStoreKind true off w → P w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickUpper off → tickStoreKind false off w → P w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node), IsSStoreNode w →
      SStoreKey w = tickBitmapSlot (poolSlot (poolId key)) wordPos → P w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot (poolSlot (poolId key)) → P w) :
    SpineSeg P (fun _ => False) nd none := by
  dsimp only [t_0000_c0] at hs
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m0 hs hc hst hm hm0 => ?_
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hm0
  have hm0_40 : m0.wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [wordAt_of_mstore_self hm0]; decide
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact spineSeg_of_noSStore (by decide +kernel) hs
  · intro nx _ hs hc hst hm
    dsimp only [t_0012_c0] at hs
    step_slice_all
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl]
      at hst
    have hsel : calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0x5a6bcfda := hcall.2.1
    rw [hsel] at hst
    norm_stack hst
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_0023_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_002f_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
        · intro nx _ hs hc hst hm
          dsimp only [t_003a_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
          · intro nx _ hs hc hst hm
            dsimp only [t_0045_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
            · intro nx _ hs hc hst hm
              dsimp only [t_0050_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
              · intro nx _ hs hc hst hm
                dsimp only [t_005b_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                · intro nx _ hs hc hst hm
                  dsimp only [t_0066_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                  · intro nx _ hs hc hst hm
                    dsimp only [t_0071_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                    · intro nx _ hs hc hst hm
                      dsimp only [t_007c_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                      · intro nx _ hs hc hst hm
                        dsimp only [t_0087_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                        · intro nx _ hs hc hst hm
                          dsimp only [t_0092_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                          · intro nx _ hs hc hst hm
                            dsimp only [t_009d_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                            · intro nx _ hs hc hst hm
                              dsimp only [t_00a8_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                              · intro nx _ hs hc hst hm
                                dsimp only [t_00b3_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                                · intro nx _ hs hc hst hm
                                  dsimp only [t_00be_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                                  · intro nx _ hs hc hst hm
                                    dsimp only [t_00c9_c0] at hs; step_slice_all; apply cps_branchTo hs hc hst hm
                                    · intro _ hw _ _ _ _; exact absurd hw (by decide)
                                    · intro nx g _ hg hs hc hst hm
                                      rw [show cert.prog[222]? = some t_144f_c222 from rfl] at hg
                                      obtain ⟨rfl⟩ := Option.some.inj hg
                                      exact c222_spec hs hc hst hm hm0_40 hn hcall hposW htickL htickU
                                        hbitmap hpool
                                  · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                                · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                              · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                            · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                          · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                        · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                      · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                    · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                  · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
              · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
            · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
          · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
        · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
      · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
    · intro _ hw _ _ _ _; exact absurd (by decide) hw

/-! ### Exported Slice 1 theorems (*One position write*) -/

private theorem modifyLiquidity_spine_sstoreP {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineSStoreP ⟨r, .ok ex, t⟩ fun w =>
      ModifyLiquidityWriteSlot (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt (SStoreKey w) := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact (c0_spec hsp rfl hst0 (Memory.byteEq_refl _) hn hcall
    (fun off _ _ hk => .inl ⟨off, hk⟩)
    (fun off _ _ hk _ => .inr (.inl ⟨off, hk⟩))
    (fun off _ _ hk _ => .inr (.inr (.inl ⟨off, hk⟩)))
    (fun wp _ _ hk => .inr (.inr (.inr (.inl ⟨wp, hk⟩))))
    (fun _ _ hk => .inr (.inr (.inr (.inr hk))))).spineSStore

/-- Every in-frame persistent `SSTORE` along a stopping PoolManager `modifyLiquidity` spine
targets one of the pool's position words, lower-tick words, upper-tick words, bitmap words, or
pool liquidity word. -/
theorem modifyLiquidity_spine_stores_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      ModifyLiquidityWriteSlot (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt (SStoreKey w) :=
  modifyLiquidity_spine_sstoreP hcode hpc hstops hn hst0 hcall t

/-- Any root-frame store of a stopping PoolManager `modifyLiquidity` execution whose slot is apart
from ticks, bitmap, and pool liquidity writes one of the caller's 3 position words. -/
theorem modifyLiquidity_root_position_store_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    {t : Frame.Run r (.exit (.ok ex))} {target : Address}
    (s : FrameStore t target) (hpath : s.path = [])
    (hapart : PositionSlotApart (poolSlot (poolId key)) r.context.caller
      params.tickLower params.tickUpper params.salt s.key) :
    ∃ off : Fin 3,
      s.key = positionWord (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt off := by
  have hv : s.visit ∈ Frame.Run.visits t := List.getElem_mem s.idx.isLt
  have hmem := mem_spine_of_visit_nil hv hpath
  have hw := modifyLiquidity_spine_stores_attributed hcode hpc hstops hn hst0 hcall t
    s.node hmem s.isSStore
  exact ModifyLiquidityWriteSlot.eq_positionWord_of_apart hw hapart

/-- Any store executed directly inside a nested PoolManager `modifyLiquidity` frame (at any
call-tree path `v₀.path`) whose slot is apart from ticks, bitmap, and pool liquidity writes one
of that frame caller's 3 position words. -/
theorem modifyLiquidity_nested_position_store_attributed {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits t) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    {ex : Frame.Exit} (hexit : v₀.node.exit = .ok ex) (hstops : Stops ex)
    (hn : v₀.node.start.context.block.rules.stateGas = none)
    (hst0 : v₀.node.start.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall v₀.node.start.context.calldata key params)
    {target : Address} (s : FrameStore t target) (hpath : s.path = v₀.path)
    (hapart : PositionSlotApart (poolSlot (poolId key)) v₀.node.start.context.caller
      params.tickLower params.tickUpper params.salt s.key) :
    ∃ off : Fin 3,
      s.key = positionWord (poolSlot (poolId key)) v₀.node.start.context.caller
        params.tickLower params.tickUpper params.salt off := by
  rcases v₀ with ⟨nd₀, path₀, kept₀, fs₀⟩
  rcases nd₀ with ⟨r₀, out₀, run₀⟩
  simp only at hexit hcode hpc hn hst0 hcall hapart hpath ⊢
  subst hexit
  have hv : s.visit ∈ Frame.Run.visits t := List.getElem_mem s.idx.isLt
  have hmem := mem_spine_of_visit_same_path hv₀ hfs₀ hv hpath
  have hw := modifyLiquidity_spine_stores_attributed hcode hpc hstops hn hst0 hcall run₀
    s.node hmem s.isSStore
  exact ModifyLiquidityWriteSlot.eq_positionWord_of_apart hw hapart

/-- Any kept store (`s.Kept root`) executed directly inside a PoolManager `modifyLiquidity` frame
in a root execution writes one of that frame caller's 3 position words (when apart from ticks,
bitmap, and pool liquidity). -/
theorem modifyLiquidity_kept_position_store_attributed (root : TopLevel.Execution)
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits root.run) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    {ex : Frame.Exit} (hexit : v₀.node.exit = .ok ex) (hstops : Stops ex)
    (hn : v₀.node.start.context.block.rules.stateGas = none)
    (hst0 : v₀.node.start.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall v₀.node.start.context.calldata key params)
    {target : Address} (s : FrameStore root.run target) (_hkept : s.Kept root)
    (hpath : s.path = v₀.path)
    (hapart : PositionSlotApart (poolSlot (poolId key)) v₀.node.start.context.caller
      params.tickLower params.tickUpper params.salt s.key) :
    ∃ off : Fin 3,
      s.key = positionWord (poolSlot (poolId key)) v₀.node.start.context.caller
        params.tickLower params.tickUpper params.salt off :=
  modifyLiquidity_nested_position_store_attributed root.run hv₀ hfs₀ hcode hpc hexit hstops hn
    hst0 hcall s hpath hapart

end Blanc.Lift.UniswapV4.PoolManager

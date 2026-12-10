import Blanc.Lift.UniswapV4.PositionManager.ActionHelpers

/-! # The actions' calls: their data's first byte, and the free-memory pointer after them

Row B2f of goal `blanc-uniswap-line-v1`. The helpers through which the non-handler actions call
out: the manager's `take` (`281`, `0x0b0d9c09`), `WETH`'s `deposit` (`287`, `0xd0e30db0`) and
`withdraw` (`290`, `0x2e1a7d4d`). Each `CALL` is passed by `Ahead.callSafe`: its data begins with
the selector's first byte, neither `0x5a` (`modifyLiquidity`) nor `0x48` (`unlock`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ActionCalls

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerEntry ActionKit ActionHelpers

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- The shared return of three words (`40`, `0x3e01`). -/
theorem ret40 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {a b c ret : U256}
    {rest : List U256} (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_3e01_c40 ek)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = a :: b :: c :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory) (outs : List U256), ek = some mid → mid.start.context = F.start.context →
      outs.length = 0 → mid.start.state.stack = outs ++ rest → mid.start.state.memory.ByteEq M' →
      FmpOk M' → Ahead F S C mid none) : Ahead F S C nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3e01_c40] at hs
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M [] same hc rfl hst hm fmp

/-- **The manager's `take` `281`** (`0x3eca`): nothing for a zero amount, else one `CALL` whose
data begins with `0x0b`. -/
theorem spec281 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_3eca_c281 3 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3eca_c281] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[40]? = some t_3e01_c40 from rfl))
    exact ret40 fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3ed3_c281] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3f04_c281] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3f58_c281] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3f5c_c281] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M2 [] same hc rfl hst hm f2
  intro nx _ hs hc hst hm hw
  dsimp only [t_3f5e_c281] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine allocOk lo hs hc hst hm hw ?_
  intro mid M' same hc hst hm f
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f k
  show Ahead F S C mid ek
  dsimp only [t_3f6a_c281] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3f72_c281] at hs
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm f
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)

/-- **The empty reply's allocation `38`** (`0x3c2f`) at a valid pointer. -/
theorem spec38 : FnSpec F S C t_3c2f_c38 1 0 fun args => 0x80 ≤ (args.getD 0 0).toNat := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x], _, lo, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.getD_cons_zero, List.cons_append, List.nil_append] at lo hst
  dsimp only [t_3c2f_c38] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine allocOk lo hs hc hst hm hw ?_
  intro mid M' same hc hst hm f
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_02b5_c38] at hs
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M' [] same hc rfl hst hm f

/-- **`WETH`'s `deposit` `287`** (`0x3c39`): nothing for a zero amount, else one `CALL` whose data
begins with `0xd0`. -/
theorem spec287 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_3c39_c287 1 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3c39_c287] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3c3f_c287] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M [] same hc rfl hst hm fmp
  intro nx _ hs hc hst hm hw
  dsimp only [t_3c41_c287] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3c73_c287] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3ca9_c287] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3cad_c287] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M2 [] same hc rfl hst hm f2
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[38]? = some t_3c2f_c38 from rfl))
    exact spec38 nx ek M2 [_] _ _ rfl lo f2 hs hc hst hm k

/-- **`WETH`'s `withdraw` `290`** (`0x3bb0`): nothing for a zero amount, else one `CALL` whose
data begins with `0x2e`. -/
theorem spec290 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_3bb0_c290 1 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3bb0_c290] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3bb6_c290] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M [] same hc rfl hst hm fmp
  intro nx _ hs hc hst hm hw
  dsimp only [t_3bb8_c290] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3beb_c290] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3c29_c290] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3c2d_c290] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M2 [] same hc rfl hst hm f2
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[38]? = some t_3c2f_c38 from rfl))
    exact spec38 nx ek M2 [_] _ _ rfl lo f2 hs hc hst hm k

/-- **A currency's transfer `210`** (`0x4d37`): native value by a `CALL` with no data, or the token's
`transfer` (data beginning with `0xa9`). -/
theorem spec210 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_4d37_c210 3 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_4d37_c210] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4d49_c210] at hs
    act_walk
    refine Ahead.callSafe rules safe hs hc hst hm (Or.inl rfl) ?_
    intro nx flag bytes hs hc hst blen hm
    have f2 := fmpOk_reply (oi := Bytes.toU256 []) fmp (Or.inl (by decide)) blen
    obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
    clear * - hs hc hst hm hw f2 k
    show Ahead F S C nx ek
    act_walk
    refine cpsPre_jump (show cert.prog[252]? = some t_4d58_c252 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_4d58_c252] at hs
    act_walk
    refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_4d5d_c252] at hs
      act_walk
      refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
      intro mid same hc hst hm _
      exact k mid _ [] same hc rfl hst hm f2
    · intro nx _ hs _ _ _ _
      exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4d64_c210] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  obtain ⟨M1, hm, f1, h1⟩ : ∃ M1, nx.start.state.memory.ByteEq M1 ∧ FmpOk M1 ∧
      SafeHead (M1.byteAt Q.toNat) :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp, by unfold SafeHead; head_simp; decide +kernel⟩
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr h1) ?_
  intro nx flag bytes hs hc hst blen hm
  have f2 := fmpOk_reply (oi := Bytes.toU256 []) f1 (Or.inl (by decide)) blen
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo hi k
  show Ahead F S C nx ek
  act_walk
  obtain ⟨M3, hm, f3⟩ : ∃ M3, nx.start.state.memory.ByteEq M3 ∧ FmpOk M3 :=
    ⟨_, hm, fmpOk_of_wordAt (by fmp_simp) f2⟩
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4dcd_c210] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M3 [] same hc rfl hst hm f3
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)

/-- The ABI check `139` (`0x0656`) is quiet and keeps memory: crossed by `callKeepA`. -/
theorem entry139 : cert.entries[139]? = some ⟨0x656, [.unk, .unk, .ret], 0⟩ := rfl

/-- **The reply's allocation and check `39`** (`0x3dc7`) at a valid pointer. -/
theorem spec39 : FnSpec F S C t_3dc7_c39 1 0 fun args => 0x80 ≤ (args.getD 0 0).toNat := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x], _, lo, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.getD_cons_zero, List.cons_append, List.nil_append] at lo hst
  dsimp only [t_3dc7_c39] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine allocOk lo hs hc hst hm hw ?_
  intro mid M' same hc hst hm f
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_050e_c39] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[139]? = some t_0656_c139 from rfl) entry139
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_02b5_c39] at hs
  simp only [List.drop, List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M' [] same hc rfl hst hm f

/-- **The reply decoder `43`** (`0x40b3`): allocates the reply at its argument (a valid pointer)
and reads one word of it. -/
theorem spec43 : FnSpec F S C t_40b3_c43 1 0 fun args => 0x80 ≤ (args.getD 0 0).toNat := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x], _, lo, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.getD_cons_zero, List.cons_append, List.nil_append] at lo hst
  dsimp only [t_40b3_c43] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear fmp
    dsimp only [t_40c2_c43] at hs
    act_walk
    refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine allocOk lo hs hc hst hm hw ?_
    intro mid M' same hc hst hm f
    have hs := cont mid same
    clear * - hs hc hst hm f k
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    show Ahead F S C mid ek
    dsimp only [t_2f7a_c43] at hs
    act_walk
    refine Ahead.callKeepA (show cert.prog[142]? = some t_2f8d_c142 from rfl) entry142
      (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
    intro mid out olen hc hst hm hs
    match out, olen with
    | [o], _ =>
    show Ahead F S C _ _
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    dsimp only [t_40cb_c43] at hs
    simp only [List.drop, List.cons_append, List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm f
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f86_c43] at hs
    act_walk
    refine Ahead.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine spec143 nx ek' M [_, x] _ _ rfl lo fmp hs hc hst hm ?_
    intro mid M' outs same hc olen hst hm f
    match outs, olen with
    | [o], _ =>
    have hs := cont mid same
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    show Ahead F S C mid ek
    dsimp only [t_40cb_c43] at hs
    simp only [List.cons_append, List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm f

/-- **A payment `141`** (`0x4ea7`): from this contract, a currency's transfer (`210`); else
`Permit2`'s `transferFrom` (data beginning with `0x36`). -/
theorem spec141 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_4ea7_c141 3 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_4ea7_c141] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4ebb_c141] at hs
    act_walk
    refine Ahead.enterCall (show cert.prog[210]? = some t_4d37_c210 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine spec210 rules safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
    intro mid M' outs same hc olen hst hm f
    match outs, olen with
    | [], _ =>
    have hs := cont mid same
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    show Ahead F S C mid ek
    dsimp only [t_02b5_c141] at hs
    simp only [List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm f
  intro nx _ hs hc hst hm hw
  dsimp only [t_4eef_c141] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4f22_c141] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  show Ahead F S C nx ek
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4fa4_c141] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4fa8_c141] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M2 [] same hc rfl hst hm f2
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[39]? = some t_3dc7_c39 from rfl))
    exact spec39 nx ek M2 [_] _ _ rfl lo f2 hs hc hst hm k

/-- **The manager's `settle` `42`** (`0x4064`): for a token, a payment (`141`) first; then one `CALL`
whose data begins with `0x11`, and the reply decoder `43`. -/
theorem spec42 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_4064_c42 5 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2, a3, a4], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_4064_c42] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4074_c42] at hs
    act_walk
    rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
    have ⟨lo, hi⟩ := fmp
    generalize M.wordAt 0x40 = Q at hst hm lo hi
    obtain ⟨M1, hm, f1, h1⟩ : ∃ M1, nx.start.state.memory.ByteEq M1 ∧ FmpOk M1 ∧
        SafeHead (M1.byteAt Q.toNat) :=
      ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp, by unfold SafeHead; head_simp; decide +kernel⟩
    refine Ahead.callSafe rules safe hs hc hst hm (Or.inr h1) ?_
    intro nx flag bytes hs hc hst blen hm
    have f2 := fmpOk_reply (oi := Q) f1 (Or.inr (by omega)) blen
    obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
    clear * - hs hc hst hm hw f2 lo k
    show Ahead F S C nx ek
    act_walk
    refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
    swap
    · intro nx _ hs _ _ _ _
      exact Ahead.closedA hs (by decide +kernel)
    intro nx _ hs hc hst hm hw
    dsimp only [t_40ad_c42] at hs
    act_walk
    refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_40b1_c42] at hs
      act_walk
      refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
      intro mid same hc hst hm _
      exact k mid _ [] same hc rfl hst hm f2
    · intro nx g _ found hs hc hst hm hw
      cases Option.some.inj (found.symm.trans (show cert.prog[43]? = some t_40b3_c43 from rfl))
      exact spec43 nx ek _ [_] _ _ rfl lo f2 hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_40ce_c42] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[141]? = some t_4ea7_c141 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec141 rules safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe
  show Ahead F S C mid ek
  dsimp only [t_40dd_c42] at hs
  simp only [List.nil_append] at hst
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M'.wordAt 0x40 = Q at hst hm lo hi
  obtain ⟨M1, hm, f1, h1⟩ : ∃ M1, nx.start.state.memory.ByteEq M1 ∧ FmpOk M1 ∧
      SafeHead (M1.byteAt Q.toNat) :=
    ⟨_, hm, fmpOk_of_wordAt (M := M') (by fmp_simp) fmp, by unfold SafeHead; head_simp; decide +kernel⟩
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr h1) ?_
  intro nx flag bytes hs hc hst blen hm
  have f2 := fmpOk_reply (oi := Q) f1 (Or.inr (by omega)) blen
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  show Ahead F S C nx ek
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4112_c42] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4116_c42] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid _ [] same hc rfl hst hm f2
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[43]? = some t_40b3_c43 from rfl))
    exact spec43 nx ek _ [_] _ _ rfl lo f2 hs hc hst hm k

/-- **The manager's `sync` and `settle` `279`** (`0x3fe2`): nothing for a zero amount, else one
`CALL` whose data begins with `0xa5`, then `settle` (`42`). -/
theorem spec279 (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    FnSpec F S C t_3fe2_c279 3 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3fe2_c279] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[40]? = some t_3e01_c40 from rfl))
    exact ret40 fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3fea_c279] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_401c_c279] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k rules safe
  show Ahead F S C nx ek
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4060_c279] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact spec42 rules safe nx ek M2 [_, _, _, _, _] _ _ rfl trivial f2 hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_4118_c279] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine allocOk lo hs hc hst hm hw ?_
  intro mid M' same hc hst hm f
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_050e_c279] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[139]? = some t_0656_c139 from rfl) entry139
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_4126_c279] at hs
  simp only [List.drop, List.nil_append] at hst
  act_walk
  refine cpsPre_jump (show cert.prog[42]? = some t_4064_c42 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact spec42 rules safe nx ek M' [_, _, _, _, _] _ _ rfl trivial f hs hc hst hm k

/-- **Taking two currencies `276`** (`0x412c`): a balance read (`299`) and a `take` (`281`) for
each. -/
theorem spec276 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    FnSpec F S C t_412c_c276 3 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_412c_c276] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec299 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe hC
  show Ahead F S C mid ek
  dsimp only [t_39bb_c276] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[281]? = some t_3eca_c281 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec281 rules safe nx ek' M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe hC
  show Ahead F S C mid ek
  dsimp only [t_413e_c276] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec299 rules hC nx ek' M' [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe hC
  show Ahead F S C mid ek
  dsimp only [t_39bb_c276_1] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[281]? = some t_3eca_c281 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec281 rules safe nx ek' M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_02b5_c276] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M' [] same hc rfl hst hm fmp

/-- The delta's sign check `150` (`0x3e06`) is quiet and keeps memory. -/
theorem entry150 : cert.entries[150]? = some ⟨0x3e06, [.unk, .ret], 1⟩ := rfl

/-- **Closing a currency `283`** (`0x3e32`): the manager's delta (`307`); a debt is settled (`279`),
a credit taken (`281`). -/
theorem spec283 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    FnSpec F S C t_3e32_c283 1 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3e32_c283] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[307]? = some t_4e49_c307 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec307 rules hC nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe hC
  show Ahead F S C mid ek
  dsimp only [t_3e5d_c283] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3e89_c283] at hs
    act_walk
    refine Ahead.callKeepA (show cert.prog[150]? = some t_3e06_c150 from rfl) entry150
      (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
    intro mid out olen hc hst hm hs
    match out, olen with
    | [o'], _ =>
    show Ahead F S C _ _
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    dsimp only [t_3989_c283] at hs
    simp only [List.drop, List.cons_append, List.nil_append] at hst
    act_walk
    refine Ahead.enterCall (show cert.prog[279]? = some t_3fe2_c279 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine spec279 rules safe nx ek' M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
    intro mid M' outs same hc olen hst hm fmp
    match outs, olen with
    | [], _ =>
    have hs := cont mid same
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    show Ahead F S C mid ek
    dsimp only [t_02b5_c283] at hs
    simp only [List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm fmp
  intro nx _ hs hc hst hm hw
  dsimp only [t_3e94_c283] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[281]? = some t_3eca_c281 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec281 rules safe nx ek' M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_02b5_c283] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M' [] same hc rfl hst hm fmp

/-- **Sweeping a currency `285`** (`0x3d07`): this contract's balance (`305`), then a transfer
(`210`) unless it is zero. -/
theorem spec285 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    FnSpec F S C t_3d07_c285 2 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3d07_c285] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[305]? = some t_4cd1_c305 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec305 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe
  show Ahead F S C mid ek
  dsimp only [t_3d11_c285] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3d18_c285] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm fmp
  intro nx _ hs hc hst hm hw
  dsimp only [t_3d1c_c285] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[210]? = some t_4d37_c210 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec210 rules safe nx ek' M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_02b5_c285] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M' [] same hc rfl hst hm fmp

/-- **Clearing a currency `284`** (`0x3d25`): the manager's delta (`299`); above the limit, a `take`
(`281`); else the manager's `clear` (data beginning with `0x80`). -/
theorem spec284 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    FnSpec F S C t_3d25_c284 2 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3d25_c284] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec299 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules safe
  show Ahead F S C mid ek
  dsimp only [t_3d2f_c284] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[40]? = some t_3e01_c40 from rfl))
    exact ret40 fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3d37_c284] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3dd5_c284] at hs
    act_walk
    refine Ahead.enterCall (show cert.prog[281]? = some t_3eca_c281 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine spec281 rules safe nx ek' M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
    intro mid M' outs same hc olen hst hm fmp
    match outs, olen with
    | [], _ =>
    have hs := cont mid same
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    show Ahead F S C mid ek
    dsimp only [t_02b5_c284] at hs
    simp only [List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [] same hc rfl hst hm fmp
  intro nx _ hs hc hst hm hw
  dsimp only [t_3d3d_c284] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3d6f_c284] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have ⟨lo, hi⟩ := fmp
  generalize M'.wordAt 0x40 = Q at hst hm lo hi
  rw [Blanc.Lift.WordBits.U256.add_assoc,
    show Bytes.toU256 [4] + Bytes.toU256 [32] = Bytes.toU256 [36] from rfl] at hm
  refine Ahead.callSafe rules safe hs hc hst hm (Or.inr (by unfold SafeHead; head_simp; decide +kernel)) ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M') (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  show Ahead F S C nx ek
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3dc1_c284] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3dc5_c284] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M2 [] same hc rfl hst hm f2
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[39]? = some t_3dc7_c39 from rfl))
    exact spec39 nx ek M2 [_] _ _ rfl lo f2 hs hc hst hm k

/-! ### The balance views' tails: quiet returns of one word, or the overflow revert `35` -/

theorem spec41 : FnSpec F S C t_3ec6_c41 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3ec6_c41] at hs
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M [_] same hc rfl hst hm fmp

theorem spec36 : FnSpec F S C t_3b4f_c36 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3b4f_c36] at hs
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M [_] same hc rfl hst hm fmp

theorem spec37 : FnSpec F S C t_3b8e_c37 3 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3b8e_c37] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3b96_c37] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M [_] same hc rfl hst hm fmp
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[35]? = some t_3b16_c35 from rfl))
    exact Ahead.closedA hs (by decide)

theorem spec34 : FnSpec F S C t_3b0d_c34 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3b0d_c34] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3b14_c34] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M [_] same hc rfl hst hm fmp
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[35]? = some t_3b16_c35 from rfl))
    exact Ahead.closedA hs (by decide)

theorem tail0339 : FnSpec F S C t_0339_c2 1 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_0339_c2] at hs
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M [_] same hc rfl hst hm fmp

/-- **A currency's balance `278`** (`0x3fa1`): this contract's (`305`/`304`), by static calls. -/
theorem spec278 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) :
    FnSpec F S C t_3fa1_c278 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3fa1_c278] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3fca_c278] at hs
    act_walk
    refine Ahead.enterCall (show cert.prog[305]? = some t_4cd1_c305 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine spec305 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
    intro mid M' outs same hc olen hst hm fmp
    match outs, olen with
    | [o], _ =>
    have hs := cont mid same
    show Ahead F S C mid ek
    simp only [List.cons_append, List.nil_append] at hst
    exact tail0339 mid ek M' [_] _ _ rfl trivial fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3fd3_c278] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[41]? = some t_3ec6_c41 from rfl))
    exact spec41 nx ek M [_, _] _ _ rfl trivial fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3fd9_c278] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[304]? = some t_4c5f_c304 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec304 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  show Ahead F S C mid ek
  simp only [List.cons_append, List.nil_append] at hst
  exact tail0339 mid ek M' [_] _ _ rfl trivial fmp hs hc hst hm k

/-- **The manager's delta `280`** (`0x3eb6`), by a static call (`299`). -/
theorem spec280 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) :
    FnSpec F S C t_3eb6_c280 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3eb6_c280] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[41]? = some t_3ec6_c41 from rfl))
    exact spec41 nx ek M [_, _] _ _ rfl trivial fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3ebd_c280] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec299 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  show Ahead F S C mid ek
  simp only [List.cons_append, List.nil_append] at hst
  exact tail0339 mid ek M' [_] _ _ rfl trivial fmp hs hc hst hm k

/-- **`WETH`'s balance `286`** (`0x3b54`): a static `balanceOf` (`308`), then `304` for the full-balance sentinel. -/
theorem spec286 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) :
    FnSpec F S C t_3b54_c286 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3b54_c286] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[308]? = some t_4bdf_c308 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec308 rules hC nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC
  show Ahead F S C mid ek
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3b5f_c286] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3baa_c286] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M [_] same hc rfl hst hm fmp
  intro nx _ hs hc hst hm hw
  dsimp only [t_3b88_c286] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact spec37 nx ek M [_, _, _] _ _ rfl trivial fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3b98_c286] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[304]? = some t_4c5f_c304 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec304 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_3ba3_c286] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine cpsPre_jump (show cert.prog[37]? = some t_3b8e_c37 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact spec37 nx ek M' [_, _, _] _ _ rfl trivial fmp hs hc hst hm k

/-- **This contract's balance of a token `289`** (`0x3ad4`): a static `balanceOf` (`308`), then `304` for the full-balance sentinel. -/
theorem spec289 (rules : F.start.context.block.rules.stateGas = none) (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) :
    FnSpec F S C t_3ad4_c289 2 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3ad4_c289] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[308]? = some t_4bdf_c308 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec308 rules hC nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC
  show Ahead F S C mid ek
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3adf_c289] at hs
  act_walk
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[36]? = some t_3b4f_c36 from rfl))
    exact spec36 nx ek M [_, _] _ _ rfl trivial fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3b07_c289] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact spec34 nx ek M [_, _] _ _ rfl trivial fmp hs hc hst hm k
  intro nx _ hs hc hst hm hw
  dsimp only [t_3b3e_c289] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[304]? = some t_4c5f_c304 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec304 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M' outs same hc olen hst hm fmp
  match outs, olen with
  | [o], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  show Ahead F S C mid ek
  dsimp only [t_3b49_c289] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine cpsPre_jump (show cert.prog[34]? = some t_3b0d_c34 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact spec34 nx ek M' [_, _] _ _ rfl trivial fmp hs hc hst hm k

end

end Blanc.Lift.UniswapV4.PositionManager.ActionCalls

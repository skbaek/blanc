import Blanc.Lift.UniswapV4.PositionManager.ActionKit

/-! # The actions' static helpers keep the free-memory pointer

Row B2f of goal `blanc-uniswap-line-v1`. The helpers the non-handler actions share before they call
out: the reply decoders (`142`, `143`, `47`), the manager's transient reads (`307`, `exttload`, and
`299`, the currency's delta), and the balance reads (`305`, `308`, `304`). Each is a `FnSpec`: it
stores nothing, spawns only static children, and keeps a valid free-memory pointer.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ActionHelpers

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerEntry ActionKit

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The reply decoder `142`** (`0x2f8d`) is quiet and keeps memory: crossed by `callKeepA`. -/
theorem entry142 : cert.entries[142]? = some ⟨0x2f8d, [.unk, .unk, .ret], 1⟩ := rfl

/-- **The reply decoder `143`** (`0x2f70`): allocates the reply at its second argument (a valid
pointer) and reads one word of it. -/
theorem spec143 : FnSpec F S C t_2f70_c143 2 1 fun args => 0x80 ≤ (args.getD 1 0).toNat := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x, y], _, lo, hst =>
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append] at lo hst
  show Ahead F S C nd ek
  clear fmp
  dsimp only [t_2f70_c143] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine allocOk lo hs hc hst hm hw ?_
  intro mid M' same hc hst hm f
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f k
  show Ahead F S C mid ek
  dsimp only [t_2f7a_c143] at hs
  act_walk
  refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2f8d_c142] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f99_c142] at hs
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [_] same hc rfl hst hm f
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide)

/-- **The reply decoder `47`** (`0x4c46`): allocates the reply at its first argument (a valid
pointer) and reads one word of it. -/
theorem spec47 : FnSpec F S C t_4c46_c47 2 1 fun args => 0x80 ≤ (args.getD 0 0).toNat := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x, y], _, lo, hst =>
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.getD_cons_zero, List.cons_append, List.nil_append] at lo hst
  show Ahead F S C nd ek
  dsimp only [t_4c46_c47] at hs
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear fmp
    dsimp only [t_4c56_c47] at hs
    act_walk
    refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine allocOk lo hs hc hst hm hw ?_
    intro mid M' same hc hst hm f
    have hs := cont mid same
    clear * - hs hc hst hm f k
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    show Ahead F S C mid ek
    dsimp only [t_2f7a_c47] at hs
    act_walk
    refine Ahead.callKeepA (show cert.prog[142]? = some t_2f8d_c142 from rfl) entry142 (by decide +kernel) (by decide +kernel) hs hc
      hst hm ?_
    intro mid out olen hc hst hm hs
    match out, olen with
    | [o], _ =>
    show Ahead F S C _ _
    obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
    dsimp only [t_0339_c2] at hs
    simp only [List.drop, List.cons_append, List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [_] same hc rfl hst hm f
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f86_c47] at hs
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
    dsimp only [t_0339_c2] at hs
    simp only [List.cons_append, List.nil_append] at hst
    act_walk
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact k mid M' [_] same hc rfl hst hm f

/-- **The manager's transient read `307`** (`0x4e49`, `exttload` of a currency's delta): one
`STATICCALL`, whose reply it decodes (`47`). -/
theorem spec307 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) :
    FnSpec F S C t_4e49_c307 3 1 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a, b, c], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_4e49_c307] at hs
  act_walk
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  fmp_simp at hm
  have ⟨lo, hi⟩ := fmp
  generalize M.wordAt 0x40 = Q at hst hm lo hi
  refine Ahead.staticcallC rules hC hs hc hst hm ?_
  intro nx flag bytes hs hc hst blen hm
  obtain ⟨M2, hm, f2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
    ⟨_, hm, fmpOk_of_wordAt (M := M) (by fmp_simp) fmp⟩
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw f2 lo k
  act_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4e9e_c307] at hs
    act_walk
    refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_4ea4_c307] at hs
      act_walk
      refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
      intro mid same hc hst hm _
      exact k mid M2 [_] same hc rfl hst hm f2
    · intro nx g _ found hs hc hst hm hw
      cases Option.some.inj (found.symm.trans (show cert.prog[47]? = some t_4c46_c47 from rfl))
      exact spec47 nx ek M2 [_, _] _ _ rfl lo f2 hs hc hst hm k
  · intro nx _ hs _ _ _ _
    exact Ahead.closedA hs (by decide +kernel)

end

end Blanc.Lift.UniswapV4.PositionManager.ActionHelpers

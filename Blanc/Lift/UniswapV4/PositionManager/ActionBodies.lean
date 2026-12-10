import Blanc.Lift.UniswapV4.PositionManager.ActionCalls

/-! # The non-handler actions' bodies

Row B2f of goal `blanc-uniswap-line-v1`. The nine action bodies the dispatcher `239` runs for codes
`0x0b`, `0x0d`, `0x0e`, `0x11`–`0x16` meet `BodySpec` at any store predicate `S` (none of them
reaches an `SSTORE`) and any spawn predicate `C` that holds at every static spawn and at every
`CALL` whose data is empty or begins with a byte other than `0x5a` and `0x48` (`SendsSafe`). With
`burnSpec`, they give the action specs of every request whose actions are burns or non-handler
actions.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ActionBodies

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerEntry ActionKit ActionHelpers ActionCalls

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **Settling a pair `274`** (`0x4147`): for each currency, this contract's balance (`304`, static)
and `sync`-and-`settle` (`279`). -/
theorem spec274 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    FnSpec F S C t_4147_c274 2 0 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_4147_c274] at hs
  act_walk
  refine Ahead.enterCall (show cert.prog[304]? = some t_4c5f_c304 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec304 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o0], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_3989_c274] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[279]? = some t_3fe2_c279 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec279 rules safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_417c_c274] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[304]? = some t_4c5f_c304 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec304 rules hC nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o0], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_3989_c274_1] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[279]? = some t_3fe2_c279 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec279 rules safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c274] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M [] same hc rfl hst hm fmp

/-- **Action `0x0b`'s body** (`t_3964_c239`): decode, read the currency's balance (`278`), `sync` and `settle` (`279`). -/
theorem body0b (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_3964_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3964_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[275]? = some t_3e9e_c275 from rfl)
    (show cert.entries[275]? = some ⟨0x3e9e, [.unk, .unk, .ret], 3⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0, o1, o2], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3977_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.callKeepA (show cert.prog[277]? = some t_3f73_c277 from rfl)
    (show cert.entries[277]? = some ⟨0x3f73, [.unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3983_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[278]? = some t_3fa1_c278 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec278 rules hC nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o0], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_3989_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[279]? = some t_3fe2_c279 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec279 rules safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x0d`'s body** (`t_3920_c239`): decode, settle a pair (`274`). -/
theorem body0d (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_3920_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3920_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[273]? = some t_3caf_c273 from rfl)
    (show cert.entries[273]? = some ⟨0x3caf, [.unk, .unk, .ret], 2⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0, o1], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_392d_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[274]? = some t_4147_c274 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec274 rules hC safe nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x0e`'s body** (`t_3998_c239`): decode, read the delta (`280`), `take` (`281`). -/
theorem body0e (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_3998_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3998_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[275]? = some t_3e9e_c275 from rfl)
    (show cert.entries[275]? = some ⟨0x3e9e, [.unk, .unk, .ret], 3⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0, o1, o2], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_39ab_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.callKeepA (show cert.prog[267]? = some t_3cc2_c267 from rfl)
    (show cert.entries[267]? = some ⟨0x3cc2, [.unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_39b5_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[280]? = some t_3eb6_c280 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec280 rules hC nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o0], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_39bb_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[281]? = some t_3eca_c281 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec281 rules safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x11`'s body** (`t_393c_c239`): decode, take a pair (`276`). -/
theorem body11 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_393c_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_393c_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[275]? = some t_3e9e_c275 from rfl)
    (show cert.entries[275]? = some ⟨0x3e9e, [.unk, .unk, .ret], 3⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0, o1, o2], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_394c_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.callKeepA (show cert.prog[267]? = some t_3cc2_c267 from rfl)
    (show cert.entries[267]? = some ⟨0x3cc2, [.unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3955_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[276]? = some t_412c_c276 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec276 rules hC safe nx ek' M [_, _, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x12`'s body** (`t_39ca_c239`): decode, close the currency (`283`). -/
theorem body12 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_39ca_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_39ca_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[282]? = some t_3ac8_c282 from rfl)
    (show cert.entries[282]? = some ⟨0x3ac8, [.unk, .unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_39d7_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[283]? = some t_3e32_c283 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec283 rules hC safe nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x13`'s body** (`t_39e5_c239`): decode, clear or take (`284`). -/
theorem body13 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_39e5_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_39e5_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[273]? = some t_3caf_c273 from rfl)
    (show cert.entries[273]? = some ⟨0x3caf, [.unk, .unk, .ret], 2⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0, o1], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_39f2_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[284]? = some t_3d25_c284 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec284 rules hC safe nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x14`'s body** (`t_3a01_c239`): decode, sweep (`285`). -/
theorem body14 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_3a01_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3a01_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[273]? = some t_3caf_c273 from rfl)
    (show cert.entries[273]? = some ⟨0x3caf, [.unk, .unk, .ret], 2⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0, o1], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3a11_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.callKeepA (show cert.prog[267]? = some t_3cc2_c267 from rfl)
    (show cert.entries[267]? = some ⟨0x3cc2, [.unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3a19_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[285]? = some t_3d07_c285 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec285 rules hC safe nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x15`'s body** (`t_3a28_c239`): decode, read the balance (`286`), `WETH`'s `deposit` (`287`). -/
theorem body15 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_3a28_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3a28_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[282]? = some t_3ac8_c282 from rfl)
    (show cert.entries[282]? = some ⟨0x3ac8, [.unk, .unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3a38_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[286]? = some t_3b54_c286 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec286 rules hC nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o0], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_3a68_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[287]? = some t_3c39_c287 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec287 rules safe nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

/-- **Action `0x16`'s body** (`t_3a82_c239`): decode, read `WETH`'s balance (`289`), `WETH`'s `withdraw` (`290`). -/
theorem body16 (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (safe : SendsSafe C) :
    BodySpec F S C t_3a82_c239 3 fun _ => True := by
  intro nd ek M args ret rest len _ fmp hs hc hst hm k
  match args, len, hst with
  | [a0, a1, a2], _, hst =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append] at hst
  dsimp only [t_3a82_c239] at hs
  act_walk
  refine Ahead.callKeepA (show cert.prog[282]? = some t_3ac8_c282 from rfl)
    (show cert.entries[282]? = some ⟨0x3ac8, [.unk, .unk, .ret], 1⟩ from rfl)
    (by decide +kernel) (by decide +kernel) hs hc hst hm ?_
  intro mid out olen hc hst hm hs
  match out, olen with
  | [o0], _ =>
  show Ahead F S C _ _
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3a94_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[289]? = some t_3ad4_c289 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec289 rules hC nx ek' M [_, _] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [o0], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_3ac3_c239] at hs
  simp only [List.cons_append, List.nil_append] at hst
  act_walk
  refine Ahead.enterCall (show cert.prog[290]? = some t_3bb0_c290 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine spec290 rules safe nx ek' M [_] _ _ rfl trivial fmp hs hc hst hm ?_
  intro mid M outs same hc olen hst hm fmp
  match outs, olen with
  | [], _ =>
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - hs hc hst hm hw fmp k rules hC safe
  show Ahead F S C mid ek
  dsimp only [t_02b5_c239] at hs
  simp only [List.nil_append] at hst
  act_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M same hc hst hm fmp

end

end Blanc.Lift.UniswapV4.PositionManager.ActionBodies

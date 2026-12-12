import Blanc.Composition.Uniswap.V4.Proof.RoundCallPacket

/-! The liquidity round's walk from the dispatcher to the manager call. -/

namespace Blanc.V4.Proof.RoundCallsRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager
open HandlerKit HandlerEntry TailKit
open Blanc.V4.Proof.LiquidityCallRequest (RoundOk)

section
variable {F : Frame.Run.Node}

set_option hygiene false in
local macro "round_instances" : tactic => `(tactic|
  (have stepInst : SpineStep (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (RoundCalled F)))
   have cutInst : SpineCut (fun nx ek => Ends F (RoundCalled F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (RoundCalled F)))))

set_option hygiene false in
local macro "round_skip" body:term:max entry:term:max : tactic => `(tactic|
  (refine Ends.call fin_checked (by decide +kernel) $body $entry hs hst ?_
   intro mid mc ⟨out, outLen, hst⟩ hs
   have hc := mc.trans hc
   have hm := Memory.ByteEq.refl mid.start.state.memory
   have hw : mid.start.state.world = mid.start.state.world := rfl))

set_option hygiene false in
local macro "round_stack" : tactic => `(tactic|
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.drop_succ_cons, List.drop_zero, List.set] at hst)

set_option hygiene false in
local macro "round_one" : tactic => `(tactic|
  (obtain ⟨x, rfl⟩ : ∃ x, out = [x] := by
    match out, outLen with
    | [x], _ => exact ⟨x, rfl⟩
   round_stack))

set_option hygiene false in
local macro "round_two" : tactic => `(tactic|
  (obtain ⟨x, y, rfl⟩ : ∃ x y, out = [x, y] := by
    match out, outLen with
    | [x, y], _ => exact ⟨x, y, rfl⟩
   round_stack))

set_option hygiene false in
local macro "round_enter" body:term : tactic => `(tactic|
  (refine LoopWalkF.enterCall (R := Ends F (RoundCalled F)) $body hs hc hst hm hw ?_
   intro nx ek' hs hc hst hm hw cont))

private theorem increaseEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {x0 x1 x2 x3 hoff hlen ret : U256} {rest : List U256}
    (len : hlen.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_4b63_c262] at hs
  step_spine_all
  refine cpsPre_tload (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  round_skip (show cert.prog[167]? = some t_32b6_c167 from rfl)
    (show cert.entries[167]? = some ⟨0x32b6, [.unk, .unk, .ret], 1⟩ from rfl)
  round_one
  clear * - stepInst cutInst rules len hs hc hst hm hw
  dsimp only [t_4b97_c262] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed HandlerEntry.quiet_checked HandlerEntry.closed_checked hs
      (by decide +kernel) (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4b9d_c262] at hs
  step_spine_all
  round_skip (show cert.prog[160]? = some t_2669_c160 from rfl)
    (show cert.entries[160]? = some ⟨0x2669, [.unk, .ret], 2⟩ from rfl)
  round_two
  clear * - stepInst cutInst rules len hs hc hst hm hw
  dsimp only [t_4bb7_c262] at hs
  step_spine_all
  round_skip (show cert.prog[294]? = some t_507e_c294 from rfl)
    (show cert.entries[294]? = some ⟨0x507e, [.unk, .ret], 1⟩ from rfl)
  round_one
  dsimp only [t_4a6d_c262] at hs
  step_spine_all
  round_enter (show cert.prog[295]? = some t_56fc_c295 from rfl)
  exact modify295Ends rules len hs hc hst hm

private theorem decreaseEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {x0 x1 x2 x3 hoff hlen ret : U256} {rest : List U256}
    (len : hlen.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_4a0e_c265] at hs
  step_spine_all
  refine cpsPre_tload (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  round_skip (show cert.prog[167]? = some t_32b6_c167 from rfl)
    (show cert.entries[167]? = some ⟨0x32b6, [.unk, .unk, .ret], 1⟩ from rfl)
  round_one
  clear * - stepInst cutInst rules len hs hc hst hm hw
  dsimp only [t_4a42_c265] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed HandlerEntry.quiet_checked HandlerEntry.closed_checked hs
      (by decide +kernel) (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_4a48_c265] at hs
  step_spine_all
  round_skip (show cert.prog[160]? = some t_2669_c160 from rfl)
    (show cert.entries[160]? = some ⟨0x2669, [.unk, .ret], 2⟩ from rfl)
  round_two
  clear * - stepInst cutInst rules len hs hc hst hm hw
  dsimp only [t_4a65_c265] at hs
  step_spine_all
  round_skip (show cert.prog[294]? = some t_507e_c294 from rfl)
    (show cert.entries[294]? = some ⟨0x507e, [.unk, .ret], 1⟩ from rfl)
  round_one
  dsimp only [t_42ac_c265] at hs
  step_spine_all
  round_skip (show cert.prog[150]? = some t_3e06_c150 from rfl)
    (show cert.entries[150]? = some ⟨0x3e06, [.unk, .ret], 1⟩ from rfl)
  round_one
  dsimp only [t_4a6d_c265] at hs
  step_spine_all
  round_enter (show cert.prog[295]? = some t_56fc_c295 from rfl)
  exact modify295Ends rules len hs hc hst hm

private theorem ends_sstore {F nd : Frame.Run.Node} {Q : Prop} {c : Cert} {f : SFunc}
    {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {key val : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .sstore) f) ek)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = key :: val :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ nx, SFunc.RunPrefix c nx f ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq M → Ends F Q nx ek) :
    Ends F Q nd ek := by
  cases hs with
  | cut hop last => exact Ends.last last (not_finish_of_op hop (fun _ h => by cases h))
  | next _ step next _ tail =>
    obtain ⟨stack, memory, -⟩ := step_sstore_world hst step
    exact Ends.cons next (k _ tail ((parentNext_context next).1.trans hc) stack (byteEq_of_eq memory hm))

set_option hygiene false in
local macro "round_store" : tactic => `(tactic|
  (refine ends_sstore hs hc hst hm ?_
   intro nx hs hc hst hm
   have hw : nx.start.state.world = nx.start.state.world := rfl))

set_option hygiene false in
local macro "round_jump" body:term : tactic => `(tactic|
  (refine cpsPre_jump (R := Ends F (RoundCalled F)) $body hs hc hst hm hw ?_
   intro nx hs hc hst hm hw))

set_option hygiene false in
local macro "round_close" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _
   exact LoopWalkF.closed HandlerEntry.quiet_checked HandlerEntry.closed_checked hs
     (by decide +kernel) (by decide +kernel)))

private theorem mint4917Ends (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {liq rcall info keyOff tok off n rmodify : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = liq :: rcall :: info :: keyOff :: tok :: off :: n :: rmodify :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_4917_c319] at hs
  repeat step_spine_input
  round_skip (show cert.prog[302]? = some t_44d0_c302 from rfl)
    (show cert.entries[302]? = some ⟨0x44d0, [.unk, .unk, .ret], 1⟩ from rfl)
  round_one
  dsimp only [t_491f_c319] at hs
  step_spine_all
  round_enter (show cert.prog[295]? = some t_56fc_c295 from rfl)
  exact modify295Ends rules len hs hc hst hm

private theorem mint489eEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {addr info liq ref1 ref2 a0 tok off n rmodify : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_489e_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = addr :: info :: liq :: ref1 :: ref2 :: info :: a0 ::
      tok :: off :: n :: rmodify :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_489e_c319] at hs
  step_spine_all
  round_store
  clear * - stepInst cutInst rules len hs hc hst hm hw
  step_spine_all
  round_skip (show cert.prog[322]? = some t_48fc_c322 from rfl)
    (show cert.entries[322]? = some ⟨0x48fc, [.unk, .unk, .ret], 1⟩ from rfl)
  round_one
  clear * - stepInst cutInst rules len hs hc hst hm hw
  dsimp only [t_4907_c319] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4910_c319] at hs
    step_spine_all
    round_skip (show cert.prog[294]? = some t_507e_c294 from rfl)
      (show cert.entries[294]? = some ⟨0x507e, [.unk, .ret], 1⟩ from rfl)
    round_one
    exact mint4917Ends rules len hs hc hst hm
  · intro nx _ hs hc hst hm hw
    dsimp only [t_492b_c319] at hs
    step_spine_all
    round_skip (show cert.prog[323]? = some t_4962_c323 from rfl)
      (show cert.entries[323]? = some ⟨0x4962, [.unk, .unk, .ret], 0⟩ from rfl)
    cases out with
    | cons x xs => cases outLen
    | nil =>
      round_stack
      dsimp only [t_4967_c319] at hs
      step_spine_all
      round_skip (show cert.prog[324]? = some t_4910_c324 from rfl)
        (show cert.entries[324]? = some ⟨0x4910, [.unk, .unk, .unk, .ret], 1⟩ from rfl)
      round_one
      exact mint4917Ends rules len hs hc hst hm

private theorem mint4800Ends (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {addr owner ret1 topic tok a1 a2 ret2 ret3 ret4 liq a0 off n rmodify : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4800_c301 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = addr :: owner :: ret1 :: topic :: tok :: a1 :: a2 ::
      ret2 :: ret3 :: ret4 :: liq :: a0 :: tok :: off :: n :: rmodify :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_4800_c301] at hs
  step_spine_all
  round_store
  clear * - stepInst cutInst rules len hs hc hst hm hw
  step_spine_all
  round_skip (show cert.prog[168]? = some t_0c0e_c168 from rfl)
    (show cert.entries[168]? = some ⟨0xc0e, [.unk, .unk, .ret], 0⟩ from rfl)
  cases out with
  | cons x xs => cases outLen
  | nil =>
    round_stack
    clear * - stepInst cutInst rules len hs hc hst hm hw
    dsimp only [t_4819_c301] at hs
    step_spine_all
    refine cpsPre_log (R := Ends F (RoundCalled F)) (topics := [_, _, _, _]) hs hc hst rfl hm hw ?_
    intro nx hs hc hst hm hw
    repeat step_spine_input
    round_skip (show cert.prog[302]? = some t_44d0_c302 from rfl)
      (show cert.entries[302]? = some ⟨0x44d0, [.unk, .unk, .ret], 1⟩ from rfl)
    round_one
    clear * - stepInst cutInst rules len hs hc hst hm hw
    dsimp only [t_4848_c301] at hs
    step_spine_all
    round_jump (show cert.prog[316]? = some t_488a_c316 from rfl)
    dsimp only [t_488a_c316] at hs
    step_spine_all
    round_jump (show cert.prog[319]? = some t_489e_c319 from rfl)
    exact mint489eEnds rules len hs hc hst hm

private theorem mintEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {a0 a1 a2 liq a4 a5 owner off n ret : U256} {rest : List U256}
    (len : n.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: liq :: a4 :: a5 :: owner :: off :: n :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_478a_c268] at hs
  step_spine_all
  round_store
  clear * - stepInst cutInst rules len hs hc hst hm hw
  step_spine_all
  round_skip (show cert.prog[233]? = some t_3094_c233 from rfl)
    (show cert.entries[233]? = some ⟨0x3094, [.unk, .ret], 0⟩ from rfl)
  cases out with
  | cons x xs => cases outLen
  | nil =>
    round_stack
    clear * - stepInst cutInst rules len hs hc hst hm hw
    dsimp only [t_47b4_c268] at hs
    step_spine_all
    refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ (by round_close)
    intro nx _ hs hc hst hm hw
    dsimp only [t_47cf_c268] at hs
    step_spine_all
    round_jump (show cert.prog[301]? = some t_4800_c301 from rfl)
    exact mint4800Ends rules len hs hc hst hm


private theorem increaseDispatchEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {act q p R2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_380e_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_380e_c239] at hs
  step_spine_all
  round_enter (show cert.prog[261]? = some t_49cc_c261 from rfl)
  refine decode261R (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  refine Ends.irr (e := ek) (e' := none) ?_
  clear * - stepInst cutInst rules hs hc hst hm hw
  dsimp only [t_381b_c239] at hs
  step_spine_all
  round_stack
  round_enter (show cert.prog[262]? = some t_4b63_c262 from rfl)
  exact increaseEnds rules (hookLen_lt _ _ _) hs hc hst hm

private theorem decreaseDispatchEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {act q p R2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_384f_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_384f_c239] at hs
  step_spine_all
  round_enter (show cert.prog[261]? = some t_49cc_c261 from rfl)
  refine decode261R (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  refine Ends.irr (e := ek) (e' := none) ?_
  clear * - stepInst cutInst rules hs hc hst hm hw
  dsimp only [t_385c_c239] at hs
  step_spine_all
  round_stack
  round_enter (show cert.prog[265]? = some t_4a0e_c265 from rfl)
  exact decreaseEnds rules (hookLen_lt _ _ _) hs hc hst hm

private theorem mintDispatchEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {act q p R2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_3871_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_3871_c239] at hs
  step_spine_all
  round_enter (show cert.prog[266]? = some t_45df_c266 from rfl)
  refine decode266R (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  refine Ends.irr (e := ek) (e' := none) ?_
  clear * - stepInst cutInst rules hs hc hst hm hw
  dsimp only [t_3881_c239] at hs
  step_spine_all
  round_stack
  round_skip (show cert.prog[267]? = some t_3cc2_c267 from rfl)
    (show cert.entries[267]? = some ⟨0x3cc2, [.unk, .ret], 1⟩ from rfl)
  round_one
  clear * - stepInst cutInst rules hs hc hst hm hw
  dsimp only [t_3891_c239] at hs
  step_spine_all
  round_stack
  round_enter (show cert.prog[268]? = some t_478a_c268 from rfl)
  exact mintEnds rules (hookLen_lt _ _ _) hs hc hst hm

private theorem liquidityDispatchEnds (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {act p q R2 : U256} {rest : List U256} (codes : act = 0 ∨ act = 1 ∨ act = 2)
    (hs : SFunc.RunPrefix cert nd t_37fc_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: p :: q :: R2 :: rest)
    (hm : nd.start.state.memory.ByteEq M) : Ends F (RoundCalled F) nd ek := by
  round_instances
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_37fc_c239] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  swap
  · intro _ dead _ _ _ _ _
    rcases codes with rfl | rfl | rfl <;> exact absurd dead (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3809_c239] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm _
    exact increaseDispatchEnds rules hs hc hst hm
  intro nx miss0 hs hc hst hm hw
  dsimp only [t_3827_c239] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  · intro _ hz _ _ _ _ _
    rcases codes with rfl | rfl | rfl <;> exact absurd hz (by decide)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3846_c239] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm _
    exact decreaseDispatchEnds rules hs hc hst hm
  intro nx miss1 hs hc hst hm hw
  dsimp only [t_3868_c239] at hs
  step_spine_all
  refine cpsPre_branch (R := Ends F (RoundCalled F)) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm _
    exact mintDispatchEnds rules hs hc hst hm
  · intro _ miss2 _ _ _ _ _
    rcases codes with rfl | rfl | rfl
    · exact absurd miss0 (by decide)
    · exact absurd miss1 (by decide)
    · exact absurd miss2 (by decide)

end

/-- Round `pay.before.length` reaches its manager call if the frame finishes. -/
theorem roundNWalk (F : Frame.Run.Node) (pay : Payment) (a : PosmAction)
    (frame : PosmFrame F) (_settles : pay.Settles) (low : a.code.toNat ≤ 0x02) :
    RoundNWalk F (pay.before ++ a :: pay.after) pay.before.length := by
  intro nd ek M act p q R2 rest ok hs hc hst hm
  obtain ⟨b, get, rfl⟩ := ok
  have atRound : (pay.before ++ a :: pay.after)[pay.before.length]? = some a := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  cases Option.some.inj (get.symm.trans atRound)
  have codes : a.code.toNat = 0 ∨ a.code.toNat = 1 ∨ a.code.toNat = 2 := by omega
  have codeWord : a.code.toNat.toU256 = 0 ∨ a.code.toNat.toU256 = 1 ∨ a.code.toNat.toU256 = 2 := by
    rcases codes with h | h | h <;> rw [h] <;> decide
  have hw : nd.start.state.world = nd.start.state.world := rfl
  refine LoopWalkF.enterCall (R := Ends F (RoundCalled F))
    (show cert.prog[239]? = some t_37fc_c239 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm _ _
  exact liquidityDispatchEnds frame.noStateGas codeWord hs hc hst hm

/-- A finished liquidity request made a successful manager call in its liquidity round. -/
theorem liquidityRoundCalls : LiquidityRoundCalls := liquidityRoundCalls_of roundNWalk


end Blanc.V4.Proof.RoundCallsRequest

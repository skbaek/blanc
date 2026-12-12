import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Composition.Lift.UniswapV4.PositionManager.ModifyCallHead

/-! # `unlockCallback` runs only the actions its request names

Row B2e of goal `blanc-uniswap-line-v1` (H-req). `ShellLoop.callbackFrame` walks `unlockCallback`
for obligations under which every supported action's walk is given. Here the walk keeps the values
the decoder (`157` and the inline `decodeActionsRouterParams` at `0x18e7`) computes: the bytes
argument's start `callbackData` and the action count `callbackCount`. The parameters' validation
loop (`181`) keeps their stack slots (`checkLoopOk`), and the action loop gets the action bytes at
`callbackData + 0x60` with length `callbackCount` (`checkExitOk`). So `callbackFrameOk` needs the
walks only of the actions whose codes appear there (`ActionSpecs F S C ActOk`). -/

namespace Blanc.Lift.UniswapV4.PositionManager.CallbackActions

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerEntry ShellLoop ModifyCallHead


/-- Where the bytes argument of `unlockCallback(bytes)` begins in the call data: past the selector,
the offset word read at `4`, and the length word. -/
def callbackData (cd : Bytes) : U256 :=
  Bytes.toU256 [4] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [4]).toNat 32 0) + Bytes.toU256 [32]

/-- The number of actions `unlockCallback` runs, as its decoder reads it: the word at `0x40` of
its bytes argument, masked to 32 bits. -/
def callbackCount (cd : Bytes) : U256 :=
  (Bytes.toU256 (cd.sliceD (callbackData cd + Bytes.toU256 [64]).toNat 32 0)).and
    (Bytes.toU256 [255, 255, 255, 255])

/-- Where `unlockCallback`'s parameters' offsets table begins, as its decoder reads it: past the
action bytes (rounded up to a word), the parameters' offset and length words. -/
def callbackParams (cd : Bytes) : U256 :=
  callbackData cd + (callbackCount cd + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 224]) +
    Bytes.toU256 [128]

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

set_option hygiene false in
macro "cb_close" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _; exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)))


/-- `checkExitOk` for any walk relation the loop carries where the finish matters (`LoopWalkF`), the
region after the loop given (`post`). -/
theorem checkExitOkF {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv) {n q x9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (x9 + Bytes.toU256 [128]) j))
    (post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs n.toNat mid none)
    {nd : Frame.Run.Node} {M : Memory}
    {W : World} {x0 x1 x2 x3 x4 x5 x6 x10 x11 : U256} {rest : List U256} (fmp : Inv M)
    (hs : SFunc.RunPrefix cert nd t_1930_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: n :: q :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) : Rs 0 nd none := by
  dsimp only [t_1930_c181] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - instR post specs ok fmp hs hc hst hm hw
  dsimp only [t_1941_c181] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[177]? = some t_376b_c177 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm _ cont
  refine loopWalkG specs ok fmp hs hc hst hm ?_
  intro mid M' same _ _ _ _
  exact post mid _ (cont mid same) (by decide +kernel)

/-- `checkExitOk` for any walk relation the loop carries (`LoopWalk`). -/
theorem checkExitOkR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalk (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r)) {n q x9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (x9 + Bytes.toU256 [128]) j))
    {nd : Frame.Run.Node} {M : Memory}
    {W : World} {x0 x1 x2 x3 x4 x5 x6 x10 x11 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_1930_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: n :: q :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) : Rs 0 nd none :=
  checkExitOkF (LoopSpecG.ofR specs) ok (fun _ _ hs hf => LoopWalk.quiet shellQuiet_checked hs hf (fun _ h => by cases h)) fmp hs hc hst hm hw

/-- **The parameters' check passed, with the action bytes known**: as `ShellLoop.checkExit`, with
the action bytes' offset `q + 0x60` and length `n` in their stack slots, so the loop gets them.
One obligation per round of the action loop (`HandlerEntry.loopWalkAtI`). -/
theorem checkExitOkI {Cs : Nat → Frame.Run.Node → Spawn → Prop}
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r)) {n q x9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (x9 + Bytes.toU256 [128]) j))
    {nd : Frame.Run.Node} {M : Memory}
    {W : World} {x0 x1 x2 x3 x4 x5 x6 x10 x11 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_1930_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: n :: q :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) : Ahead F S (Cs 0) nd none :=
  checkExitOkR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok fmp hs hc hst hm hw

/-- **The parameters' check passed, with the action bytes known**: as `ShellLoop.checkExit`, with
the action bytes' offset `q + 0x60` and length `n` in their stack slots, so the loop gets them. -/
theorem checkExitOk {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk) {n q x9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (x9 + Bytes.toU256 [128]) j))
    {nd : Frame.Run.Node} {M : Memory}
    {W : World} {x0 x1 x2 x3 x4 x5 x6 x10 x11 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_1930_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: n :: q :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  checkExitOkI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs.toH) ok fmp hs hc hst hm hw

/-- **The parameters' validation loop's body, keeping the action bytes' slots**. -/
theorem checkBodyOk {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] [SpineCut R]
    {nd : Frame.Run.Node} {M : Memory} {W : World} {n q x9 x10 : U256}
    {x0 x1 x2 x3 x4 x5 x6 x11 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_196f_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: n :: q :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (y0 y1 y2 y3 y4 y5 y10 : U256) (rest' : List U256),
      SFunc.RunPrefix cert nx t_1927_c181 none → nx.start.context = F.start.context →
      nx.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: n :: q :: x9 :: x10 :: y10 :: rest' →
      nx.start.state.memory.ByteEq M → R nx none) : R nd none := by
  dsimp only [t_196f_c181] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine cpsPre_jump (R := R) (show cert.prog[181]? = some t_1927_c181 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm _
  exact k nx _ _ _ _ _ _ _ _ hs hc hst hm

/-- `checkLoopOk` for any walk relation the loop carries where the finish matters (`LoopWalkF`), the
region after the loop given (`post`). -/
theorem checkLoopOkF {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv)
    {n q y8 y9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (y8 + Bytes.toU256 [128]) j))
    (post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs n.toNat mid none)
    {M : Memory} (fmp : Inv M) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (y0 y1 y2 y3 y4 y5 y10 : U256)
      (rest : List U256), (Frame.Run.spine nd.run).length < N →
      SFunc.RunPrefix cert nd t_1927_c181 none → nd.start.context = F.start.context →
      nd.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: n :: q :: y8 :: y9 :: y10 :: rest →
      nd.start.state.memory.ByteEq M → Rs 0 nd none := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ _ _ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro nd y0 y1 y2 y3 y4 y5 y10 rest hN hs hc hst hm
    dsimp only [t_1927_c181] at hs
    cases hs with
    | cut hop hpn => exact SpineCut.cut (R := Rs 0) hop rfl (by intro h; cases h) hpn
    | dest hop hpn hb hs =>
    refine SpineStep.step (R := Rs 0) hop rfl (by intro h; cases h) hpn
      (WalkLt.run (L := (Frame.Run.spine nd.run).length) ?_ (spine_length_lt_of_parentNext hpn))
    rename_i nx
    have hst : nx.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: n :: q :: y8 :: y9 :: y10 ::
      rest := (Burn.stack_eq hb).trans hst
    have hm : nx.start.state.memory.ByteEq M :=
      fun j => (congrArg (fun m => m.byteAt j) (Burn.memory_eq hb)).trans (hm j)
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hle : (Frame.Run.spine nd.run).length ≤ N := by omega
    obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
    clear hop hpn hb hN
    generalize (Frame.Run.spine nd.run).length = L at hle
    clear * - instR post specs ok fmp IH hs hc hst hm hw hle
    repeat step_spine_input
    refine cpsPre_branch (R := WalkLt (Rs 0) L) hs hc hst hm hw
      (fun nx _ hs hc hst hm hw _ => checkExitOkF specs ok post fmp hs hc hst hm hw) ?_
    intro nx _ hs hc hst hm hw
    exact checkBodyOk (R := WalkLt (Rs 0) L) hs hc hst hm hw
      fun nx _ _ _ _ _ _ _ _ hs hc hst hm hlt => IH nx _ _ _ _ _ _ _ _ (by omega) hs hc hst hm

/-- `checkLoopOk` for any walk relation the loop carries (`LoopWalk`). -/
theorem checkLoopOkR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalk (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    {n q y8 y9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (y8 + Bytes.toU256 [128]) j))
    {M : Memory} (fmp : FmpOk M) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (y0 y1 y2 y3 y4 y5 y10 : U256)
      (rest : List U256), (Frame.Run.spine nd.run).length < N →
      SFunc.RunPrefix cert nd t_1927_c181 none → nd.start.context = F.start.context →
      nd.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: n :: q :: y8 :: y9 :: y10 :: rest →
      nd.start.state.memory.ByteEq M → Rs 0 nd none :=
  checkLoopOkF (LoopSpecG.ofR specs) ok (fun _ _ hs hf => LoopWalk.quiet shellQuiet_checked hs hf (fun _ h => by cases h)) fmp

/-- **The parameters' validation loop, keeping the action bytes' slots**.
One obligation per round of the action loop (`HandlerEntry.loopWalkAtI`). -/
theorem checkLoopOkI {Cs : Nat → Frame.Run.Node → Spawn → Prop}
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    {n q y8 y9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (y8 + Bytes.toU256 [128]) j))
    {M : Memory} (fmp : FmpOk M) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (y0 y1 y2 y3 y4 y5 y10 : U256)
      (rest : List U256), (Frame.Run.spine nd.run).length < N →
      SFunc.RunPrefix cert nd t_1927_c181 none → nd.start.context = F.start.context →
      nd.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: n :: q :: y8 :: y9 :: y10 :: rest →
      nd.start.state.memory.ByteEq M → Ahead F S (Cs 0) nd none :=
  checkLoopOkR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok fmp

/-- **The parameters' validation loop, keeping the action bytes' slots**. -/
theorem checkLoopOk {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    {n q y8 y9 : U256}
    (ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (y8 + Bytes.toU256 [128]) j))
    {M : Memory} (fmp : FmpOk M) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (y0 y1 y2 y3 y4 y5 y10 : U256)
      (rest : List U256), (Frame.Run.spine nd.run).length < N →
      SFunc.RunPrefix cert nd t_1927_c181 none → nd.start.context = F.start.context →
      nd.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: n :: q :: y8 :: y9 :: y10 :: rest →
      nd.start.state.memory.ByteEq M → Ahead F S C nd none :=
  checkLoopOkI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs.toH) ok fmp

/-- `callbackArmOk` for any walk relation the loop carries where the finish matters (`LoopWalkF`), the
region after the loop given (`post`). -/
theorem callbackArmOkF {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv)
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    (post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs (callbackCount F.start.context.calldata).toNat mid none)
    {nd : Frame.Run.Node}
    {M : Memory} {W : World} {s0 : U256} {st : List U256} (fmp : Inv M)
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = s0 :: st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Rs 0 nd none := by
  dsimp only [t_0209_c358] at hs
  step_spine_all
  refine cpsPre_jump (R := Rs 0) (show cert.prog[99]? = some t_1884_c99 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1884_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_188a_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1896_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - instR post specs ok fmp hs hc hst hm hw
  dsimp only [t_18a8_c99] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine LoopWalkF.enterCall prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  generalize hoff : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = off
    at hst
  dsimp only [t_02b7_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_02c4_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx short hs hc hst hm hw
  dsimp only [t_02d6_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := Rs 0) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  refine LoopWalkF.irr (e := none) (e' := ek) ?_
  clear * - instR post specs ok fmp hs hc hst hm hw hoff
  simp only [List.set] at hst
  generalize hLd : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4] + off).toNat 32 0) = L
    at hst
  generalize hq : Bytes.toU256 [4] + off + Bytes.toU256 [32] = q at hst
  dsimp only [t_18b5_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - instR post specs ok fmp hs hc hst hm hw hoff hLd hq
  dsimp only [t_18e7_c99] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  generalize hn : (Bytes.toU256 (List.sliceD F.start.context.calldata (q + Bytes.toU256 [64]).toNat 32 0)).and
    (Bytes.toU256 [255, 255, 255, 255]) = n at hst
  generalize hr : (n + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 224]) = r at hst
  have ok : ∀ j : U256, j.toNat < n.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (q + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (q + r + Bytes.toU256 [128]) j) := by
    rw [← hr, ← hn, ← hq, ← hoff]
    exact ok
  have post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs n.toNat mid none := by
    rw [← hn, ← hq, ← hoff]
    exact post
  clear * - instR post specs ok fmp hs hc hst hm hw
  rw [check_exit_eq, check_body_eq] at hs
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw
    (fun nx _ hs hc hst hm hw => checkExitOkF specs ok post fmp hs hc hst hm hw) ?_
  intro nx _ hs hc hst hm hw
  exact checkBodyOk (R := Rs 0) hs hc hst hm hw fun nx _ _ _ _ _ _ _ _ hs hc hst hm =>
    checkLoopOkF specs ok post fmp _ nx _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) hs hc hst hm

/-- `callbackArmOk` for any walk relation the loop carries (`LoopWalk`). -/
theorem callbackArmOkR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalk (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    {nd : Frame.Run.Node}
    {M : Memory} {W : World} {s0 : U256} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = s0 :: st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Rs 0 nd none :=
  callbackArmOkF (LoopSpecG.ofR specs) ok (fun _ _ hs hf => LoopWalk.quiet shellQuiet_checked hs hf (fun _ h => by cases h)) fmp hs hc hst hm hw

/-- **The `unlockCallback` arm, from its wrapper, one obligation per round of the action loop**
(`HandlerEntry.loopWalkAtI`): the call-value and length checks, the decoder `157`, the
`onlyPoolManager` check, the parameters' validation loop, the action loop, the reply. -/
theorem callbackArmOkI {Cs : Nat → Frame.Run.Node → Spawn → Prop}
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    {nd : Frame.Run.Node}
    {M : Memory} {W : World} {s0 : U256} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = s0 :: st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S (Cs 0) nd none :=
  callbackArmOkR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok fmp hs hc hst hm hw

theorem callbackArmOk {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    {nd : Frame.Run.Node}
    {M : Memory} {W : World} {s0 : U256} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = s0 :: st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  callbackArmOkI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs.toH) ok fmp hs hc hst hm hw

/-- `callbackFrameOk` for any walk relation the loop carries where the finish matters (`LoopWalkF`), the
region after the loop given (`post`). -/
theorem callbackFrameOkF {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv) (inv : ∀ M, FmpOk M → Inv M)
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    (post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs (callbackCount F.start.context.calldata).toNat mid none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Rs 0 nd none :=
  fromStart (idx := 358) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => callbackArmOkF specs ok post (inv _ fmp) hs hc hst hm hw

/-- `callbackFrameOk` for any walk relation the loop carries (`LoopWalk`). -/
theorem callbackFrameOkR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalk (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Rs 0 nd none :=
  callbackFrameOkF (LoopSpecG.ofR specs) (fun _ h => h) ok (fun _ _ hs hf => LoopWalk.quiet shellQuiet_checked hs hf (fun _ h => by cases h)) selector long sized hs hc hst hm hw

/-- **`unlockCallback`, from the frame's first instruction, one obligation per round of the action
loop**: every store and spawn of the frame satisfies `S` and `Cs 0`, given every round's walk (round
`j.toNat` for the loop index `j`, `HandlerEntry.loopWalkAtI`), for the codes among the first
`callbackCount` bytes from `callbackData + 0x60`. -/
theorem callbackFrameOkAtI {Cs : Nat → Frame.Run.Node → Spawn → Prop}
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S (Cs 0) nd none :=
  callbackFrameOkR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok selector long sized hs hc hst hm hw

/-- **`unlockCallback`, from the frame's first instruction, for a request whose codes `ActOk`
admits**: every store and spawn of the frame satisfies `S` and `C`, given the walks of the admitted
actions, if every code among the first `callbackCount` bytes from `callbackData + 0x60` is
admitted. -/
theorem callbackFrameOkAt {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  callbackFrameOkAtI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs.toH) ok selector long
    sized hs hc hst hm hw

/-- **`unlockCallback`, for a predicate of the codes alone** (`callbackFrameOkAt` with
`ActionSpecs.toAt`). -/
theorem callbackFrameOk {ActOk : U256 → Prop} (specs : ActionSpecs F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  callbackFrameOkAt specs.toAt ok selector long sized hs hc hst hm hw

end

end Blanc.Lift.UniswapV4.PositionManager.CallbackActions

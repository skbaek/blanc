import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerKit
import Blanc.Lift.SpineEnds
import Blanc.Lift.ReturnDataStep

/-! # One walk of a handler's tail, for two purposes

The stretch of a liquidity handler from the manager's call to its slippage check is walked twice:
in `EAhead` (every store and spawn ahead meets the obligations, `HandlerKit`) and in `Ends` (if the
frame finished, the check passed, `SpineEnds`). The helpers on that stretch are stated once, over a
relation `R` with the few primitives they use (`TailWalk`): the quiet steps (`SpineStep`,
`SpineCut`), an end-irrelevance (`irr`, for entering a helper), and a region that halts in the frame
by reverting (`closed`, on a tree decided both store- and message-free (`SFunc.aheadClosed`) and
free of finishing leaves (`SFunc.noFinish`)). A `CALL` on the stretch (the subscriber's
notification) needs one more (`TailCall`): `EAhead` proves the call's obligation there, `Ends`
nothing.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.TailKit

open Jaune Blanc.Lift Blanc.Chain
open HandlerKit

/-- A region decided store- and message-free with no `.ret` (`SFunc.aheadClosed`) ends nowhere. -/
theorem SFunc.RunPrefix.none_of_aheadClosed {c : Cert} {quiet closed : List Bool} {nd : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node} (hent : entriesAheadClosed c.prog quiet closed = true)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.aheadClosed quiet closed = true) : endN = none := by
  have entry {k : Nat} {g : SFunc} (hmk : closed.getD k false = true) (hg : c.prog[k]? = some g) :
      g.aheadClosed quiet closed = true := by
    unfold entriesAheadClosed at hent
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at hent
    rcases hent.2 k (List.getElem?_eq_some_iff.mp hg).1 with hfalse | hok
    · rw [hmk] at hfalse; cases hfalse
    · simp only [hg, Option.elim_some] at hok
      exact hok
  induction hs with
  | zero _ _ _ _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ih hf.1
  | succ _ _ _ _ _ _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ih hf.2
  | toZero _ _ _ _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ih hf.1
  | toSucc _ _ _ hg _ _ _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ih (entry hf.2 hg)
  | last => rfl
  | @next _ _ n _ _ _ _ _ _ _ ih =>
    cases n with
    | message m => simp only [SFunc.aheadClosed] at hf; cases hf
    | _ =>
      simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
      exact ih hf.2
  | dest _ _ _ _ ih => exact ih hf
  | jump _ hg _ _ _ _ ih => exact ih (entry hf hg)
  | ret => simp only [SFunc.aheadClosed] at hf; cases hf
  | callHalt => rfl
  | callRet _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SFunc.aheadClosed, Bool.and_eq_true] at hf
    exact ih hf.2
  | pcAt _ _ _ _ _ _ ih => exact ih hf
  | cut => rfl

/-- The entries of the position manager with no finishing leaf on any path (calls allowed). -/
def finList : List Nat :=
  [2, 6, 10, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 112,
    113, 114, 115, 116, 118, 119, 120, 122, 123, 127, 128, 129, 130, 134, 135, 136, 137, 138, 139, 140,
    141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161,
    162, 163, 165, 166, 167, 168, 169, 170, 172, 173, 174, 176, 177, 180, 182, 183, 184, 185, 186, 189,
    191, 192, 194, 195, 197, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 212, 213, 214, 215,
    216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 236,
    237, 239, 240, 241, 242, 243, 244, 245, 246, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258,
    259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
    279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298,
    299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318,
    319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331]

/-- `finList` as a mask. -/
def finMask : List Bool := (List.range cert.prog.length).map finList.contains

theorem fin_checked : entriesNoFinish true cert.prog finMask = true := by decide +kernel

/-- **A region that halts in the frame by reverting**: store- and message-free with no `.ret`
(`SFunc.aheadClosed`, for some checked masks) and with no finishing leaf (`SFunc.noFinish`). -/
def Closed (f : SFunc) : Prop :=
  (∃ quiet closed, entriesAheadQuiet cert.prog quiet = true ∧
    entriesAheadClosed cert.prog quiet closed = true ∧ f.aheadClosed quiet closed = true) ∧
  f.noFinish true finMask = true

/-- **The primitives of a handler's tail walk.** -/
class TailWalk (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop extends SpineStep R, SpineCut R where
  irr {nd : Frame.Run.Node} {e e' : Option Frame.Run.Node} : R nd e → R nd e'
  closed {nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node} :
    SFunc.RunPrefix cert nd f e → Closed f → R nd e

/-- **A `CALL` on a tail walk**, its obligation `G` at the call's spawn. -/
class TailCall (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop where
  call {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {gas target value ii size oi os : U256} {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix cert nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → G nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → R nx endN) : R nd endN

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop} {Q : Prop}

instance : TailWalk (EAhead F g S C) where
  irr h := h
  closed hs h := by
    obtain ⟨⟨_, _, hq, hent, hf⟩, _⟩ := h
    exact EAhead.drop (hs.ahead_of_closed hq hent hf)

instance : TailWalk (Ends F Q) where
  irr h := h
  closed hs h := by
    obtain ⟨⟨_, _, _, hent, hf⟩, hfin⟩ := h
    cases SFunc.RunPrefix.none_of_aheadClosed hent hs hf
    exact Ends.of_finishAhead (C := fun _ _ => True)
      (hs.finishAhead_of_tree fin_checked (fun _ _ _ => trivial) hfin (fun _ h => by cases h))

instance : TailCall (fun _ _ => True) (Ends F Q) where
  call hn run hc hst hm _ k := by
    cases run with
    | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
    | next _ step hpn _ tail =>
      obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.call_run_effects hst step
      exact Ends.cons hpn (k _ flag bytes tail ((parentNext_context hpn).1.trans hc) stack len
        (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _)))

/-- `WithReply` keeps the tail-walk primitives. -/
instance {out : Bytes} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R] :
    TailWalk (WithReply out R) where
  irr h := fun e => TailWalk.irr (h e)
  closed hs h := WithReply.drop (TailWalk.closed hs h)

end

end Blanc.Lift.UniswapV4.PositionManager.TailKit

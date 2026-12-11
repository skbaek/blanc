import Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall
import Blanc.Lift.ReturnDataStep

/-! # The four stores of a pool key

The first store still sees the zero tick spacing checked by the mint handler. From there
to each later store, track all intervening steps, including the two updates of word one.
The internal validators either return without storing or terminate the frame.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMint

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn

/-- **The check before a pool key is filed**: `g` runs in `F`'s context, the frame hashed
`(pid, 10)`, and in `g`'s world the tick spacing bits (`184` to `208`) of the second word filed
under `pid` are zero. -/
def FileAt (F g : Frame.Run.Node) (pid : U256) : Prop :=
  g.start.context = F.start.context ∧ pid.toBytes ++ (10 : U256).toBytes ∈ hashed F ∧
    (word F.start.context g.start.state.world (keccakTwoWords pid 10 + 1)).toNat / 2 ^ 184 % 2 ^ 24 = 0

/-- The only writes since the check are to this pool id's three words, and no child ran. -/
def FiledPrefix (pid : U256) (g x : Frame.Run.Node) : Prop :=
  ∃ p, p ++ Frame.Run.spine x.run = Frame.Run.spine g.run ∧
    ∀ y ∈ p, nodeSpawn y = none ∧
      (IsSStoreNode y → ∃ j : Nat, j < 3 ∧ SStoreKey y = keccakTwoWords pid 10 + j.toU256)

variable {F g nd nx : Frame.Run.Node} {pid : U256} {S : Frame.Run.Node → Prop}
  {C : Frame.Run.Node → Spawn → Prop} {endN : Option Frame.Run.Node}

theorem FiledPrefix.static (h : FiledPrefix pid g nd) : StaticPrefix g nd := by
  obtain ⟨p, eq, safe⟩ := h
  refine ⟨p, eq, fun y hy s sp => ?_⟩
  rw [(safe y hy).1] at sp
  cases sp

private theorem FiledPrefix.step {op : Op} (h : FiledPrefix pid g nd)
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (quiet : OpQuiet (some op) = true)
    (next : nd.parentNext = some nx)
    (store : IsSStoreNode nd → ∃ j : Nat, j < 3 ∧ SStoreKey nd = keccakTwoWords pid 10 + j.toU256) :
    FiledPrefix pid g nx := by
  obtain ⟨p, eq, safe⟩ := h
  refine ⟨p ++ [nd], by rw [List.append_assoc, List.singleton_append, ← spine_of_parentNext_some next, eq], ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with old | last
  · exact safe y old
  cases List.mem_singleton.mp last
  refine ⟨?_, store⟩
  cases sp : nodeSpawn nd with
  | none => rfl
  | some child =>
    obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
    rw [hop] at hm
    cases Option.some.inj hm
    cases quiet

/-- Evidence carried between the first store and the last one. -/
def Filing (F : Frame.Run.Node) (pid : U256) (nd : Frame.Run.Node) : Prop :=
  ∃ g, FileAt F g pid ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ FiledPrefix pid g nd

/-- Carry the filing evidence alongside the handler's original static prefix. -/
def FilingAhead (F g : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (pid : U256) (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  Filing F pid nd → SAhead F g S C nd endN

instance : SpineStep (FilingAhead F g S C pid) where
  step {nd _ op _} hop quiet noStore next k := by
    rintro ⟨first, zero, loc, pre⟩
    refine SpineStep.step (R := SAhead F g S C) hop quiet noStore next
      (k ⟨first, zero, loc, pre.step (op := op) hop quiet next ?_⟩)
    intro st
    exact (not_isSStore_of_code_ne (by
      change nd.start.getOp ≠ _
      rw [hop]
      exact fun he => noStore (Option.some.inj he)) st).elim

instance : SpineCut (FilingAhead F g S C pid) where
  cut hop quiet noStore last := fun _ => SpineCut.cut (R := SAhead F g S C) hop quiet noStore last

theorem FilingAhead.start (zero : FileAt F nd pid)
    (k : FilingAhead F g S C pid nd endN) : SAhead F g S C nd endN := by
  intro loc pre
  exact k ⟨nd, zero, pre.suffix.trans loc, [], rfl, by intro y h; cases h⟩ loc pre

theorem FilingAhead.store {c : Cert} {f : SFunc} {j : Nat}
    (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (bound : j < 3) (key : SStoreKey nd = keccakTwoWords pid 10 + j.toU256)
    (atNode : Filing F pid nd → SStoreKey nd = keccakTwoWords pid 10 + j.toU256 → S nd)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state →
      SFunc.RunPrefix c nx f endN → FilingAhead F g S C pid nx endN) : FilingAhead F g S C pid nd endN := by
  intro path
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine SAhead.store run (fun _ _ _ => atNode path key) ?_
  obtain ⟨first, zero, loc, pre⟩ := path
  intro nx hn hr hs
  exact k nx hn hr hs ⟨first, zero, loc, pre.step hop rfl hn (fun _ => ⟨j, bound, key⟩)⟩

/-- The failure branches of the position manager's validators end the walk. -/
class ValidatorWalk (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop where
  closed {x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc} :
    ∀ {q cl : List Bool}, entriesAheadQuiet cert.prog q = true →
      entriesAheadClosed cert.prog q cl = true → SFunc.RunPrefix cert x f e →
      f.aheadClosed q cl = true → R x e

instance : ValidatorWalk (SAhead F g S C) where
  closed hq hc hs hf := SAhead.closed hq hc hs hf

instance : ValidatorWalk (FilingAhead F g S C pid) where
  closed hq hc hs hf := fun _ => SAhead.closed hq hc hs hf

end Blanc.Lift.UniswapV4.PositionManager.HandlerMint

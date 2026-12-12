import Blanc.Composition.Uniswap.V4.Usdc.TraceDelegate

/-! # Usability through attempted proxy code

Follow the proxy spine even if it will not commit. A delegate with a
successful reply has its own proof. When the proxy cannot take the reply,
the attempted trace records the entry world at both ends.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {F : Frame.Run.Node}
    {items : List Item} {made : Call}

private def Checked (r : Address) (items part : List Item) : Prop :=
  (∀ x ∈ everywhere part, x ∈ everywhere items) → KeepsUsdcUsable r part

private theorem Checked.step {b : Frame.Running} {rest : List Item} (tail : Checked r items rest) :
    Checked r items (.step b :: rest) := by
  intro seen m i a mem
  rw [everywhere] at mem seen
  rcases List.mem_cons.mp mem with clash | mem
  · cases clash
  exact tail (fun x h => seen x (List.mem_cons_of_mem _ h)) m i a mem

private theorem Checked.cons {x : Item} {rest : List Item}
    (first : Checked r items [x]) (tail : Checked r items rest) :
    Checked r items (x :: rest) := by
  change Checked r items ([x] ++ rest)
  intro seen m i a mem
  rcases mem_everywhere_append.mp mem with one | later
  · exact first (fun x h => seen x (mem_everywhere_append.mpr (.inl h))) _ _ _ one
  · exact tail (fun x h => seen x (mem_everywhere_append.mpr (.inr h))) _ _ _ later

private theorem Checked.emptyCall {m : Call} {a : World} (kept : Keeps r (.call m [] a)) :
    Checked r items [.call m [] a] := by
  intro _ _ _ _ mem
  simp only [everywhere, List.nil_append, List.mem_singleton] at mem
  cases mem
  exact kept

private theorem ProxyAttempt.walk (h : ProxyAttempt root F made items)
    (live : Live landing root freshAt readAt r) (roles : UsdcRolesSendNothing r items)
    {b : Frame.Running} {endAt : Except Fault Frame.Exit} (t : Frame.Run b (.exit endAt))
    (mem : (⟨b, endAt, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run) :
    Checked r items (keeping Lp.Ours (tried t)) := by
  obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
  cases t with
  | halt =>
    rw [tried, keeping, keeping]
    apply Checked.step
    intro _ _ _ _ seen
    rw [everywhere] at seen
    exact nomatch seen
  | next _ rest =>
    rw [tried, keeping]
    exact Checked.step (h.walk live roles rest (spine_mem_parentNext mem rfl))
  | @callDone _ f p pc result state _ spawn entry reply rest =>
    let c : DoneAt F i := ⟨b, f, p, pc, result, state, endAt, spawn, entry, reply, rest, spine⟩
    simp only [tried, keeping, ite_self]
    exact Checked.step (Checked.cons (Checked.emptyCall (h.toRouted.done c))
      (h.walk live roles rest (spine_mem_parentNext mem rfl)))
  | @callRan _ f p pc cr raw state _ spawn entry child reply rest =>
    let c : RanAt F i := ⟨b, f, p, pc, cr, raw, state, endAt, spawn, entry, child, reply, rest, spine⟩
    have other := (h.delegate live.silent mem spawn).2
    rw [tried, keeping, keeping, ite_eq_right other, keeping_if_succeeded]
    exact Checked.step (Checked.cons (h.ran live roles c)
      (h.walk live roles rest (spine_mem_parentNext mem rfl)))
  | callDoneEnd =>
    simp only [tried, keeping, ite_self]
    exact Checked.step (Checked.emptyCall (fun _ prior => prior))
  | @callRanEnd _ f p pc cr raw _ spawn entry child lost =>
    have other := (h.delegate live.silent mem spawn).2
    have site : OpenSite (rootNode root)
        ⟨b, endAt, .callRanEnd spawn entry child lost⟩ := ⟨F, h.visit, h.toRouted, mem⟩
    have failed := site.noLostSuccess spawn lost
    rw [tried, keeping, keeping, keeping, ite_eq_right other, ite_eq_right failed]
    exact Checked.step (Checked.emptyCall (fun _ prior => prior))
termination_by sizeOf t

theorem ProxyAttempt.keeps (h : ProxyAttempt root F made items)
    (live : Live landing root freshAt readAt r) (roles : UsdcRolesSendNothing r items)
    (seen : ∀ x ∈ everywhere (keeping Lp.Ours (tried F.run)), x ∈ everywhere items) :
    KeepsUsdcUsable r (keeping Lp.Ours (tried F.run)) :=
  h.walk live roles F.run (spine_self_mem F) seen

end Blanc.V4.Usdc.Trace

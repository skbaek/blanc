import Blanc.Composition.Uniswap.V4.Usdc.TraceProxyBody

/-! # Entry into a USDC attempt from outside the token

A nested entry can be followed even when the caller never resumes.
A top-level execution has the same input and proxy code by construction.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried} {G : Frame.Run.Node}

private theorem entry_site
    (child : ReachedCall usdc (fun _ => True) (rootNode root) c.before c.made G) :
    ∃ (prior : List Item) (site : Frame.Run.Node) (f : Frame) (p : Pending) (pc : Nat),
      ReachedOutside usdc (rootNode root) prior site ∧ site.start.context.recipient ≠ usdc ∧
      enteredNode? site = some G ∧ step site.start = .ok (.spawn f p pc) ∧
      enter f = .run G.start ∧ c.made.call.message = f.message := by
  rcases child.outcome with ⟨prior, site, d, _, walk, other, eq, msg, frame, _⟩ |
    ⟨_, prior, site, f, p, pc, walk, spawn, _, other, enters, entry, msg⟩
  · refine ⟨prior, site, d.f, d.pending, d.pc, walk, other, ?_, ?_, ?_, ?_⟩
    · rw [← eq, frame]; rfl
    · exact (congrArg (fun n : Frame.Run.Node => step n.start) eq).symm.trans d.stepped
    · rw [frame]; exact d.entered
    · rw [msg]; rfl
  · exact ⟨prior, site, f, p, pc, walk, other, enters, spawn, entry, msg⟩

private theorem at_child (live : Live landing root freshAt readAt r)
    (child : ReachedCall usdc (fun _ => True) (rootNode root) c.before c.made G)
    (who : c.made.call.message.context.recipient = usdc)
    (ready : Ready (wordsOf usdc c.made.call.start)) :
    ProxyAttempt root G c.made.call [c.made.attempt] := by
  obtain ⟨prior, site, f, p, pc, walk, other, enters, spawn, entry, msg⟩ := entry_site child
  obtain ⟨W, parent, route, mem⟩ := (OpenSite.root live.current).reached walk
  have ctx : G.start.context = c.made.call.message.context := by
    rw [msg]; exact Frame.enter_run_context entry
  have target : f.message.context.recipient = usdc := by rw [← msg]; exact who
  obtain ⟨nd, nc⟩ := route.outsideSpawnOps mem other spawn target
  have legacy : site.start.context.block.rules.stateGas = none := by
    rw [spine_context W.run site mem, route.legacy]
  have code := spawn_code_at_recipient spawn legacy target ProxyCarry.code_size_ne
    (route.codes.spine mem).proxy ProxyCarry.code_not_designator (fun _ => nc) (fun _ => nd)
  have edge : childNode? site = some G := by
    rcases site with ⟨b, out, run⟩
    cases run <;> exact enters
  have input : Input G c.made.call :=
    ⟨congrArg CallContext.caller ctx, congrArg CallContext.calldata ctx, by rw [child.start]⟩
  refine ⟨route.outsideChild mem other enters, visitIn_child parent mem edge, ?_,
    by rw [ctx, who], by rw [ctx, msg]; exact code, input, ?_⟩
  · rw [input.words]
    exact ready
  intro _ mutableCall _
  rw [ctx, msg] at mutableCall
  refine ⟨c.made.call, input, route.directSpawn mem spawn msg target mutableCall nd nc, ?_⟩
  rw [CallMade.attempt, everywhere]
  exact ⟨_, _, List.mem_cons_self⟩

private theorem at_root (live : Live landing root freshAt readAt r)
    (who : (ownCall root).made.call.message.context.recipient = usdc) :
    ProxyAttempt root (rootNode root) (ownCall root).made.call [(ownCall root).made.attempt] := by
  have ctx := (Frame.enterWith_run root.entered).2.1
  have recipient : root.running.context.recipient = usdc := by rw [ctx]; exact who
  have input : Input (rootNode root) (ownCall root).made.call :=
    ⟨congrArg CallContext.caller ctx, congrArg CallContext.calldata ctx, rfl⟩
  refine ⟨live.current.routed, visitIn_self _, ?_, recipient,
    live.current.proxy.executes recipient, input, ?_⟩
  · exact live.stored.ready
  intro _ _ _
  refine ⟨_, input, live.current.enters recipient, ?_⟩
  rw [CallMade.attempt, everywhere]
  exact ⟨_, _, List.mem_cons_self⟩

theorem Live.keeps (live : Live landing root freshAt readAt r)
    (tried : TriedOutside usdc landing tx admitted root c)
    (roles : UsdcRolesSilent hist readAt landing c r) :
    UsdcKeptUsable hist readAt landing c r := by
  apply live.keepsThrough tried roles
  intro runs
  have who := beq_iff_eq.mp runs
  have conduct : UsdcRolesSendNothing r [c.made.attempt] :=
    fun _ _ _ m => roles.2.2 _ _ _ (mem_everywhere_append.mpr (.inr m))
  have seen : ∀ x ∈ everywhere (keeping Lp.Ours c.made.inside), x ∈ everywhere [c.made.attempt] := by
    intro x member
    rw [CallMade.attempt, everywhere, everywhere, List.append_nil]
    exact List.mem_cons_of_mem _ member
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial tried.1 tried.2 with rfl | ⟨G, child⟩ | ⟨site, done⟩
  · exact (at_root live who).keeps live conduct seen
  · have before := live.before tried (live.available roles)
      (fun _ _ _ m => roles.2.2 _ _ _ (mem_everywhere_append.mpr (.inl m)))
    have attempt := at_child live child who before.2.1.ready
    rw [child.inside] at seen ⊢
    exact attempt.keeps live conduct seen
  rw [done.inside, keeping]
  intro _ _ _ mem
  rw [everywhere] at mem
  exact nomatch mem

end Blanc.V4.Usdc.Trace

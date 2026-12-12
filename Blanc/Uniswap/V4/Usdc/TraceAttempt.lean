import Blanc.Uniswap.V4.Proof.AttemptChildren
import Blanc.Uniswap.V4.Usdc.TraceRetained

/-! # USDC rules and holdings at calls reached through the two managers

Calls in the attempt can have different prefixes. Their earlier siblings
are among the calls to which the role restrictions apply. Only the manager
frames still in progress stand between them and the original attempt.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof ProxyWindows

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried}

theorem outside_managers (ctx : CallContext) (ours : Lp.Ours ctx) : RunsAs usdc ctx = false := by
  unfold RunsAs
  rcases ours with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide +kernel

theorem Live.inside (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root))
    (tried : TriedOutside usdc landing tx admitted root c)
    (ours : Lp.Ours c.made.call.message.context) :
    KeepsRulesInside usdcBook c.made.attempt := by
  intro hit member other
  obtain ⟨child, actual, outside, _, msg, post, body⟩ :=
    call_of_attempt outside_managers tried.1 tried.2 member
  rw [body ours other, msg, post]
  exact live.effects entry (c := child) (tx := tx) (admitted := admitted) ⟨actual, outside⟩

theorem Live.atMember (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root))
    (tried : TriedOutside usdc landing tx admitted root c)
    (roles : UsdcRolesSilent hist readAt landing c r) {hit : CallMade}
    (member : hit ∈ callsAmong (ownCalls [c.made.attempt])) :
    Stored hist (observed landing root) freshAt r (wordsOf usdc hit.call.start) ∧
      UsdcUsable hit.call.start r := by
  obtain ⟨child, actual, outside, prior, msg, _⟩ :=
    call_of_attempt outside_managers tried.1 tried.2 member
  have earlier : UsdcRolesSendNothing r child.before := by
    intro made inside after mem
    obtain ⟨_, seen⟩ := prior made inside after mem
    exact roles.2.2 _ _ _ seen
  obtain ⟨_, stored, _, usable⟩ :=
    live.before entry (c := child) (tx := tx) (admitted := admitted) ⟨actual, outside⟩
      (live.available roles) earlier
  rw [msg]
  exact ⟨stored, usable⟩

theorem Live.below (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root)) (created : UsdcFromCreation hist freshAt)
    (tried : TriedOutside usdc landing tx admitted root c)
    (roles : UsdcRolesSilent hist readAt landing c r) :
    BelowLimit usdcBook c.made.attempt := by
  intro hit member
  obtain ⟨stored, usable⟩ := live.atMember entry tried roles (List.mem_filter.mp member).1
  exact lt_of_le_of_lt ((stored.covered created).balance_le (.inr (.inl rfl))) usable.2

theorem Live.readsApart (live : Live landing root freshAt readAt r) : BookReadsApart usdcBook hist := by
  intro a mem
  change a ∈ [usdc, usdc, usdc] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
  subst a
  have proxy : hist.now.state.getCode usdc = PlacePoints.proxyCode := live.reading.now.1.proxy
  rw [proxy]
  exact ⟨by decide +kernel, by decide +kernel, ProxyCarry.code_size_ne, ProxyCarry.code_not_designator⟩

theorem Current.implementation {run : List Item} (h : Current hist run root)
    (tried : TriedOutside usdc landing tx admitted root c) (kind : c.made.call.message.kind = .call) :
    c.made.call.start.state.getCode usdcImpl = mainnetCodes.v22 := by
  have start := OpenSite.root h
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial tried.1 tried.2 with rfl | ⟨G, child⟩ | ⟨site, done⟩
  · exact h.routed.codes.impl
  · obtain ⟨_, _, route, mem⟩ := start.reached child.reached
    rw [child.start]
    exact (route.codes.spine mem).impl
  · obtain ⟨_, _, walk⟩ := done.reached
    obtain ⟨_, _, route, mem⟩ := start.reached walk
    have code := (route.codes.spine mem).impl
    obtain ⟨f, _, _, spawn, _, message, initial, _⟩ := done.spawn
    have size : (site.start.state.world.state.get usdcImpl).code.size ≠ 0 := by
      change (site.start.state.world.state.getCode usdcImpl).size ≠ 0
      rw [code]
      exact mainnetMemberCodes.size_ne usdcImpl (by decide +kernel)
    rw [initial, Frame.enteredWorld, ← message, kind]
    exact (step_code (out := .spawn f _ _) size spawn).trans code

end Blanc.V4.Usdc.Trace

import Blanc.Composition.Uniswap.V4.Usdc.TraceInside

/-! # The implementation call in an attempted USDC proxy frame

A non-admin proxy frame can only delegate. The implementation sees
the same request and starts with the same words even when the outer
frame later fails. A successful implementation therefore has its own
complete usability proof, independent of the outer result.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline ProxyWalk

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {F x : Frame.Run.Node} {i : Nat}
    {items : List Item} {made : Call}

structure ProxyAttempt (root : TopLevel.Execution) (F : Frame.Run.Node) (made : Call)
    (items : List Item) : Prop extends Routed F where
  visit : VisitIn (rootNode root) F
  readyAt : Ready (wordsOf usdc F.start.state.world)
  who : F.start.context.recipient = usdc
  proxy : F.start.context.code = PlacePoints.proxyCode
  input : Input F made
  origin : Origin (fun call => ∃ body after, Item.call call body after ∈ everywhere items) F

theorem ProxyAttempt.delegate (h : ProxyAttempt root F made items)
    (silent : NoAdmin (rootNode root)) (mem : x ∈ Frame.Run.spine F.run)
    {f : Frame} {p : Pending} {pc : Nat} (spawn : step x.start = .ok (.spawn f p pc)) :
    x.start.getOp = some (.next (.message .delegatecall)) ∧
      ¬ Lp.Ours f.message.context := by
  have guard := proxy_frame h.proxy h.fresh x mem
  have op : x.start.getOp = some (.next (.message .delegatecall)) := by
    obtain ⟨kind, eq, _⟩ := spawn_opcode spawn
    rcases guard.2.1 kind eq with rfl | rfl
    · have admin := (guard.2.2.2.1 eq).1
      rw [adminWord h.who (ready_iff.mp h.readyAt).1] at admin
      exact (silent F h.visit (Address.toU256_inj admin)).elim
    exact eq
  have ctx := spine_context F.run x mem
  have legacy : x.start.context.block.rules.stateGas = none := by rw [ctx, h.legacy]
  have target := (delegate_spawn_route spawn legacy (.inl op)).1
  refine ⟨op, fun ours => ?_⟩
  have other := outside_managers _ ours
  rw [RunsAs, target, ctx, h.who, beq_self_eq_true] at other
  cases other

theorem ProxyAttempt.following (h : ProxyAttempt root F made items)
    (live : Live landing root freshAt readAt r)
    (c : RanAt F i) (ok : succeeded c.made.result = true)
    (seen : ∀ x ∈ everywhere [c.item], x ∈ everywhere items) :
    Following hist (observed landing root) items (rootNode root) c.childNode := by
  have op := (h.delegate live.silent c.node_mem c.stepped).1
  have child := h.input.forward h.toRouted h.proxy c op
  have wired := (ready_iff.mp h.readyAt).1
  have visit : VisitIn (rootNode root) c.childNode := visitIn_child h.visit c.node_mem rfl
  have legacy : c.cr.context.block.rules.stateGas = none := by
    rw [Frame.enter_run_context c.entered, step_spawn_rules c.stepped,
      show c.r.context = F.start.context from spine_context F.run c.node c.node_mem, h.legacy]
  have route : Routed c.childNode :=
    ⟨step_spawn_enter_entered c.stepped c.entered (ProxyCarry.spine_gas h.fresh c.node_mem),
      legacy, h.codes.child c, h.toRouted.childRoute wired c⟩
  refine ⟨⟨route, visit, Frame.raw_commits_of_settlementCommits
    ((succeeded_bind_settle c.f c.raw).symm.trans ok), Tracks.of_visit visit⟩, ?_, ?_, ?_⟩
  · rw [child.words, ← h.input.words]
    exact h.readyAt
  · intro x mem
    apply seen
    rw [RanAt.item, ite_eq_left ok, everywhere, everywhere, List.append_nil]
    exact List.mem_cons_of_mem _ mem
  · intro who mutableCall notLib
    have call : Item.call c.made (did c.child) c.state.world ∈ everywhere items := by
      apply seen
      rw [RanAt.item, ite_eq_left ok, everywhere]
      exact List.mem_cons_self
    obtain ⟨m, input, enters, body, post, listed⟩ := h.origin.child
      (Q := fun call => ∃ body after, Item.call call body after ∈ everywhere items)
      h.toRouted wired c (fun _ => ⟨_, _, call⟩) (fun _ _ keep => keep) who mutableCall notLib
    exact ⟨m, body, post, input, enters, listed⟩

theorem ProxyAttempt.ran (h : ProxyAttempt root F made items)
    (live : Live landing root freshAt readAt r)
    (roles : UsdcRolesSendNothing r items) (c : RanAt F i)
    (seen : ∀ x ∈ everywhere [c.item], x ∈ everywhere items) :
    KeepsUsdcUsable r [c.item] := by
  intro call body after mem
  have child := fun ok => h.following live c ok seen
  have keeps := h.toRouted.callKeeps live.silent live.reading.apart roles c child
  rw [RanAt.item, everywhere, everywhere, List.append_nil] at mem
  rcases List.mem_cons.mp mem with eq | inside
  · cases eq
    exact keeps
  split at inside
  · rename_i ok
    exact (child ok).each live.silent live.reading.apart roles _ inside
  rw [everywhere] at inside
  exact nomatch inside

end Blanc.V4.Usdc.Trace

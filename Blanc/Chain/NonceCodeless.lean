import Blanc.Chain.CodelessCaller
import Blanc.Chain.NoncePrepare
import Blanc.Chain.NonceRun
import Blanc.Chain.SiteFacts
import Blanc.Chain.TriedCallSites
import Jaune.FrameRun.Sized

/-! A positive nonce excludes creation even on a reverted path. If an account also has empty
code and did not send the root, it cannot be the caller of any frame in that root. -/

namespace Blanc.Chain

open Jaune CallView

open private run_nonce_atLeast spawn_nonce_atLeast from Blanc.Chain.NonceRun

/-- The collision check sees the nonce at the spawn checkpoint, before CREATE sets up its
target. Follow each tried call back to that step, including calls whose effects were undone. -/
theorem tried_noCreateAt_of_nonce {a : Address} {n : Nat} {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) (hn : 0 < n)
    (legacy : r.context.block.rules.stateGas = none) (h : NonceAtLeast a n r.state.world.state) :
    NoCreateAt a (tried t) := by
  let P := fun F : Frame.Run.Node => F.start.context.block.rules.stateGas = none ∧
    NonceAtLeast a n F.start.state.world.state
  have spine : ∀ {F w : Frame.Run.Node}, P F → w ∈ Frame.Run.spine F.run → P w := by
    intro F w hF hw
    obtain ⟨pre, -, -⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr hw
    exact ⟨by rw [spine_context F.run w hw]; exact hF.1,
      (run_nonce_atLeast pre hn hF.1 hF.2).1⟩
  intro made inside after hm hk
  obtain ⟨G, w, sp, hG, hw, hsp, -, hmsg⟩ :=
    tried_call_site (P := P) (by
      intro F w f p pc cr raw child hF hw hs he
      have hsite := spine hF hw
      obtain ⟨hcp, hd⟩ := spawn_nonce_atLeast hn hsite.1 hsite.2 hs
      have kept := enterWith_keeps_account a f f.startState (.inl (hcp.nonce_ne_zero hn)) hd
      exact ⟨(step_spawn_enter_context hs he).1 ▸ hsite.1,
        hcp.of_accountKept (kept.1 cr he)⟩)
      ⟨r, out, t⟩ ⟨legacy, h⟩ made inside after hm
  obtain ⟨p, pc, hs⟩ := spawnOf_step (v := bare w) hsp
  have hsite := spine hG hw
  rw [hmsg] at hk ⊢
  exact (spawn_nonce_atLeast hn hsite.1 hsite.2 hs).2.resolve_left (by rw [hk]; decide)

open private Jaune.Frame.Run.visit_event from Jaune.FrameRun.Sized

/-- A plain account with positive nonce that did not send the root is not the caller of
any frame, even one whose effects were rolled back. -/
theorem root_plain_caller_ne {a : Address} {n : UInt64} {root : TopLevel.Execution}
    (legacy : root.running.context.block.rules.stateGas = none)
    (hpre : ¬ root.running.context.block.rules.isPrecompile a)
    (hn : n ≠ 0) (h : KeptAs a n ByteArray.empty root.running.state.world.state)
    (hsd : a ∉ root.running.state.selfDestructs)
    (hcaller : root.running.context.caller ≠ a)
    (hown : root.running.context.recipient = a → root.running.context.code.size = 0)
    {v : Frame.Run.Visit} (hv : v ∈ root.run.visits) (hfs : v.frameStart = true) :
    v.node.start.context.caller ≠ a := by
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun h0 => hn (UInt64.toNat_inj.mp h0)
  have hb : Bare a n.toNat root.running.state.world.state := by
    unfold Bare
    rw [h.1, h.2]
    exact ⟨rfl, Nat.le_refl _⟩
  have hnc := tried_noCreateAt_of_nonce (a := a) root.run pos legacy hb.2
  have hempty : ∀ u ∈ root.run.visits, u.node.start.context.recipient = a →
      u.node.start.context.code.size = 0 := by
    intro u hu
    exact eventsFrom_bare_code root.run [] true true [] 0 legacy hpre
      (imp_iff_not_or.mp hown) hb hsd hnc
      (Jaune.Frame.Run.visit_event hu)
  intro hc
  rcases root_codeless_caller legacy hempty hv hfs hc with rfl | ⟨-, hc', -⟩
  · exact hcaller hc
  · exact hcaller hc'

/-- A transaction or system message using the recipient's code cannot execute nonempty code
as an account still plain at the prepared checkpoint, even after EIP-7702 authorizations. -/
theorem topLevel_root_plain_code {input : TopLevel.Input} {run : TopLevel.Result}
    {root : TopLevel.Execution} {a : Address} {n : UInt64}
    (legacy : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (htop : TopLevel.run input = .ok run) (hr : run.execution? = some root)
    (hn : n ≠ 0) (hcp : KeptAs a n ByteArray.empty root.frame.checkpoint.world.state) :
    root.running.context.recipient = a → root.running.context.code.size = 0 := by
  obtain ⟨⟨_, hp⟩, he⟩ := topLevel_root_prepared htop hr
  rw [(Frame.enterWith_run he).2.1]
  intro hrec
  have hdep := prepared_dep_of_nonce (a := a) (by rw [hcp.1]; exact hn) hp
  exact prepare_call_code_of_plain_checkpoint legacy hin hp (by rw [hcp.2]; rfl)
    (hdep.resolve_right fun hne => hne hrec) hrec

/-- A recorded transaction, system call or request uses the recipient's empty code when
its prepared checkpoint still has the positive nonce and empty code. -/
theorem stepRun_root_plain_code {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {root : TopLevel.Execution}
    {a : Address} {n : UInt64} (legacy : block.rules.stateGas = none)
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root)
    (hn : n ≠ 0) (hcp : KeptAs a n ByteArray.empty root.frame.checkpoint.world.state) :
    root.running.context.recipient = a → root.running.context.code.size = 0 := by
  have system {target : Address} {data : Bytes} {sr : SystemCall.Result}
      (hs : SystemCall.run block q.state target (q.state.getCode target) data = .ok sr)
      (hex : sr.messageResult.execution? = some root) :
      root.running.context.recipient = a → root.running.context.code.size = 0 := by
    obtain ⟨-, hb, hin, -, htop⟩ := systemRun_input hs
    exact topLevel_root_plain_code (by rw [hb]; exact legacy) hin htop hex hn hcp
  cases op <;> simp only [Body.stepRecorded, Body.stepWith] at h
  case transaction =>
    obtain ⟨⟨_, _⟩, ht, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, _, hp, he, htop⟩ := transaction_run_input ht
    obtain ⟨-, hb, hin, -⟩ := transaction_prepare_start hp
    rw [← he] at hb hin
    exact topLevel_root_plain_code (by rw [hb]; exact legacy) hin htop hr hn hcp
  case systemCall =>
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨_, hs, h⟩ := Except.bind_eq_ok h
    cases h
    exact system (Except.mapError_eq_ok_iff.mp hs) hr
  case requestCall =>
    obtain ⟨_, hs, h⟩ := Except.bind_eq_ok h
    cases h
    exact system (requestCall_native hs) hr
  all_goals
    try obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr

end Blanc.Chain

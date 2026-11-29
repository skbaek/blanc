import Blanc.Lift.UniswapV4.PoolManager.LockFlag
import Blanc.Lift.UniswapV4.PoolManager.ManagerKeys
import Blanc.Lift.UniswapV4.PoolManager.DispatchEntry
import Blanc.Lift.NodeKinds
import Blanc.Lift.CodeStarts
import Blanc.Lift.WordBits

/-!
# Unlock preservation inside deployed PoolManager frames

Every deployed PoolManager entry other than `unlock` (`0x48c89491`) never writes `unlockedSlotU256`
(`ManagerKeys.manager_tstore_ne_lock`), while `unlock` reverts before mutating storage or spawning
any external call when entered already unlocked (`unlock_reverts_of_unlocked`). Under hash separation
`PreApart`, any finishing PoolManager frame entered `Unlocked` whose external calls resume `Unlocked`
therefore reaches every finishing node `Unlocked` (`managerFrame_finishUnlocked`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Every message operation on `F`'s spine that starts `Unlocked` resumes `Unlocked`. -/
def ManagerCallsKeepUnlocked (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run,
    (∃ op, w.start.context.code.getOp w.start.pc = some (.next (.message op))) →
    V4.Unlocked (V4.Proof.nodeWorldN w) →
    ∀ n, w.parentNext = some n → V4.Unlocked (V4.Proof.nodeWorldN n)

private theorem c134_runp_world {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {a b c : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2f4d_c134 o)
    (hst : s.stack = a :: b :: c :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun st => st.world = w0) o := by
  dsimp only [t_2f4d_c134] at hs
  step_runp_all
  norm_stack_runp hst
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2f5a_c134] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_2f6c_c134] at hs
      step_runp_all
      norm_stack_runp hst
      apply runp_branch hs hst hm hw
      · intro s _ hs hst hm hw
        dsimp only [t_2f7a_c134] at hs
        exact runp_ret hs hst hm hw (fun _ _ _ hw' => hw')
      · intro _ _ hs _ _ _
        exact runp_revertOnly_ret rfl hs
    · intro _ _ hs _ _ _
      exact runp_revertOnly_ret rfl hs
  · intro _ _ hs _ _ _
    exact runp_revertOnly_ret rfl hs

private theorem t_0330_c218_fin {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {o : Outcome} {P : Bytes → Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0330_c218 o) : FinishedPred P o := by
  dsimp only [t_0330_c218] at hs
  exact runp_revertOnly_fin rfl hs

private theorem unlock_body_reverts {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hrec : ctx.recipient = V4.manager) (hunl : V4.Unlocked w0)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_226a_c218 o)
    (hst : s.stack = [Nat.toU256 0x48c89491]) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun _ _ => False) o := by
  dsimp only [t_226a_c218] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2270_c218] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_229a_c218] at hs
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro s _ hs hst hm hw
        dsimp only [t_22ac_c218] at hs
        step_runp_all
        norm_stack_runp hst
        apply runp_callNext_fin hs hst hm hw
        · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
          rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c134_runp_world hs₁ hst₁ hm₁ hw₁
        · intro s₁ s₂ _ _ _ hw₂ hs₂
          dsimp only [t_22b9_c218] at hs₂
          have hs := hs₂
          have hst : s₂.stack = s₂.stack := rfl
          have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
          have hw : s₂.world = w0 := hw₂
          step_runp_all
          have huslot : Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
              0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d,
              0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] = unlockedSlotU256 := rfl
          rw [hrec, huslot] at hst
          apply runp_branch hs hst hm hw
          · intro _ hz _ _ _ _
            exact absurd hz ((v4_unlocked_eq_tload w0).mp hunl)
          · intro _ _ hs _ _ _
            dsimp only [t_24cd_c218] at hs
            exact runp_revertOnly_fin rfl hs
      · intro _ _ hs _ _ _
        exact t_0330_c218_fin hs
    · intro _ _ hs _ _ _
      exact t_0330_c218_fin hs
  · intro _ _ hs _ _ _
    exact t_0330_c218_fin hs

/-- **`unlock` reverts when entered `Unlocked`**: a stopping execution of the deployed PoolManager
on selector `0x48c89491` with `V4.Unlocked r.state.world` cannot finish cleanly. -/
theorem unlock_reverts_of_unlocked {r : Frame.Running} {ex : Frame.Exit} {out : Bytes}
    {st : Frame.State}
    (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hrec : r.context.recipient = V4.manager) (hst0 : r.state.stack = [])
    (hmem0 : r.state.memory = Memory.empty)
    (hcd_len : r.context.calldata.length < 2 ^ 128)
    (hsel : selectorOf r = Nat.toU256 0x48c89491)
    (hunl : V4.Unlocked r.state.world)
    (hex : ex = .finished out st) (t : Frame.Run r (.exit (.ok ex))) : False := by
  subst ex
  obtain ⟨f, hf, hrun⟩ := lift hcode hpc (show Stops (.finished out st) from trivial) t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  have hfin : FinishedPred (fun _ _ => False) (.halted (.finished out st)) := by
    by_cases h4 : 4 ≤ r.context.calldata.length
    · obtain ⟨s', g, hg, hs', hst', hm', hw'⟩ :=
        manager_dispatch_entry (fuel := 32) (index := 218) ⟨h4, hcd_len⟩ hsel
          (by decide) (by decide +kernel) hrun hst0
          (by rw [hmem0]; exact Memory.ByteEq.refl _) rfl
      rw [show cert.prog[218]? = some t_226a_c218 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact unlock_body_reverts hrec hunl hs' hst' hm' hw'
    · have hs : SFunc.RunP (StepIn ⟨r, .ok (.finished out st), t⟩) cert.prog
          r.context r.state t_0000_c0 (.halted (.finished out st)) := hrun
      have hst : r.state.stack = [] := hst0
      have hm : r.state.memory.ByteEq Memory.empty := by rw [hmem0]; exact Memory.ByteEq.refl _
      have hw : r.state.world = r.state.world := rfl
      dsimp only [t_0000_c0] at hs
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro s _ hs _ _ _
        exact runp_revertOnly_fin rfl hs
      · intro _ hne _ _ _ _
        have hlt0 := U256.ltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp hne)
        rw [show Bytes.toU256 [0x04] = Nat.toU256 4 from by decide,
          U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by omega),
          U256.toNat_toU256_of_lt (by decide)] at hlt0
        exact absurd (Nat.le_of_not_lt hlt0) h4
  exact hfin

private theorem node_step_keeps_unlocked_of_tstore_ne
    {nd nx : Frame.Run.Node}
    (hrec : nd.start.context.recipient = V4.manager)
    (hpn : nd.parentNext = some nx)
    (ht : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .tstore)) →
      nd.start.state.stack.headD 0 ≠ unlockedSlotU256)
    (hcall : (∃ op, nd.start.context.code.getOp nd.start.pc = some (.next (.message op))) →
      V4.Unlocked (V4.Proof.nodeWorldN nd) → V4.Unlocked (V4.Proof.nodeWorldN nx))
    (hunl : V4.Unlocked (V4.Proof.nodeWorldN nd)) :
    V4.Unlocked (V4.Proof.nodeWorldN nx) := by
  rcases nd with ⟨r, raw, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | callDone hs _ _ _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst nx
    exact hcall (step_spawn_getOp hs) hunl
  | callRan hs _ _ _ _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst nx
    exact hcall (step_spawn_getOp hs) hunl
  | next hstep rest =>
    rename_i pc' nextState
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst nx
    have hstep' := hstep
    unfold step at hstep'
    cases opEq : r.getOp with
    | none => rw [opEq] at hstep'; cases hstep'
    | some op =>
      rw [opEq] at hstep'
      cases op with
      | halt _ =>
        simp only [Except.map] at hstep'
        split at hstep' <;> cases hstep'
      | jump j =>
        have keeps := JumpOp.runCore_wk (R := fun _ τ => τ = r.state.world.transientStorage)
          r.pc r.context rfl j
        simp only [JumpOp.step] at hstep'
        split at hstep'
        · cases hstep'
        · rename_i p next he
          rw [he] at keeps
          cases hstep'
          rw [v4_unlocked_eq_tload] at hunl ⊢
          change (next.world.transientStorage.getD V4.manager .empty).get unlockedSlotU256 ≠ 0
          rw [keeps]
          exact hunl
      | next n =>
        have hnxt := Except.ok.inj hstep'
        by_cases hmsg : ∃ mop, n = .message mop
        · obtain ⟨mop, rfl⟩ := hmsg
          exact hcall ⟨mop, opEq⟩ hunl
        · have hnrun : NextOp.Run r.context r.state n nextState := ⟨r.pc, pc', Or.inl hnxt⟩
          by_cases hts : n = .plain .tstore
          · subst hts
            obtain ⟨pc0, hpl⟩ := nodeRun_plain (NodeRun.of_nextOpRun hnrun)
            simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
              Frame.State.liftStore] at hpl
            split at hpl
            · cases hpl
            · rename_i m t hm
              obtain ⟨key, val, tail, -, -, hstk, -, -, _⟩ := TstoreRow.step_ok hm
              obtain ⟨_, _, _, _, hne, _⟩ := step_tstore_world hstk hnrun
              have hneKey : unlockedSlotU256 ≠ key := by
                intro eq
                apply ht opEq
                change List.headD r.state.machine.stack 0 = unlockedSlotU256
                rw [hstk]
                exact eq.symm
              rw [v4_unlocked_eq_tload] at hunl ⊢
              change (nextState.world.transientStorage.getD V4.manager .empty).get
                unlockedSlotU256 ≠ 0
              rw [← hrec, hne unlockedSlotU256 hneKey, hrec]
              exact hunl
          · have hteq := Keys.NextOp.Run.transient_eq (fun x hx => hmsg ⟨x, hx⟩) hts hnrun
            rw [v4_unlocked_eq_tload] at hunl ⊢
            change (nextState.world.transientStorage.getD V4.manager .empty).get unlockedSlotU256 ≠ 0
            rw [hteq]
            exact hunl

private theorem spine_finish_unlocked_of_tstore_ne_aux :
    ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (raw : Except Fault Frame.Exit) (he : e = .exit raw),
      r.context.recipient = V4.manager →
      (∀ w ∈ Frame.Run.spine (he ▸ t),
        w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
        w.start.state.stack.headD 0 ≠ unlockedSlotU256) →
      (∀ w ∈ Frame.Run.spine (he ▸ t),
        (∃ op, w.start.context.code.getOp w.start.pc = some (.next (.message op))) →
        V4.Unlocked (V4.Proof.nodeWorldN w) →
        ∀ n, w.parentNext = some n → V4.Unlocked (V4.Proof.nodeWorldN n)) →
      V4.Unlocked (V4.Proof.nodeWorldN ⟨r, raw, he ▸ t⟩) →
      ∀ m ∈ Frame.Run.spine (he ▸ t), IsFinishNode m = true → V4.Unlocked (V4.Proof.nodeWorldN m) := by
  intro r e t
  induction t with
  | stop => intro raw he; cases he
  | halt _ =>
    intro raw he _ _ _ hunl m hm _
    cases he
    rw [Frame.Run.spine, List.mem_singleton] at hm
    subst m
    exact hunl
  | callDoneEnd _ _ _ =>
    intro raw he _ _ _ _ m hm hfin
    cases he
    rw [Frame.Run.spine, List.mem_singleton] at hm
    subst m
    simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at hfin
  | callRanEnd _ _ _ _ =>
    intro raw he _ _ _ _ m hm hfin
    cases he
    rw [Frame.Run.spine, List.mem_singleton] at hm
    subst m
    simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at hfin
  | next hstep rest ih =>
    intro raw he hrec ht hcalls hunl m hm hfin
    subst he
    dsimp only at ht hcalls hunl
    rw [Frame.Run.spine, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at hfin
    · have hpn : Frame.Run.Node.parentNext ⟨_, raw, .next hstep rest⟩ = some ⟨_, raw, rest⟩ := rfl
      have hnd : ⟨_, raw, .next hstep rest⟩ ∈ Frame.Run.spine (Frame.Run.next hstep rest) := by
        rw [Frame.Run.spine]; exact List.mem_cons_self
      have hunl' := node_step_keeps_unlocked_of_tstore_ne hrec hpn (ht _ hnd)
        (fun h hu => hcalls _ hnd h hu _ hpn) hunl
      exact ih raw rfl hrec
        (fun w hw => ht w (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hw))
        (fun w hw => hcalls w (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hw))
        hunl' m hm' hfin
  | callDone hstep heCall hres rest ih =>
    intro raw he hrec ht hcalls hunl m hm hfin
    subst he
    dsimp only at ht hcalls hunl
    rw [Frame.Run.spine, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at hfin
    · have hpn : Frame.Run.Node.parentNext ⟨_, raw, .callDone hstep heCall hres rest⟩ =
          some ⟨_, raw, rest⟩ := rfl
      have hnd : ⟨_, raw, .callDone hstep heCall hres rest⟩ ∈
          Frame.Run.spine (Frame.Run.callDone hstep heCall hres rest) := by
        rw [Frame.Run.spine]; exact List.mem_cons_self
      have hunl' := node_step_keeps_unlocked_of_tstore_ne hrec hpn (ht _ hnd)
        (fun h hu => hcalls _ hnd h hu _ hpn) hunl
      exact ih raw rfl hrec
        (fun w hw => ht w (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hw))
        (fun w hw => hcalls w (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hw))
        hunl' m hm' hfin
  | callRan hstep heCall child hres rest _ ihr =>
    intro raw he hrec ht hcalls hunl m hm hfin
    subst he
    dsimp only at ht hcalls hunl
    rw [Frame.Run.spine, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at hfin
    · have hpn : Frame.Run.Node.parentNext ⟨_, raw, .callRan hstep heCall child hres rest⟩ =
          some ⟨_, raw, rest⟩ := rfl
      have hnd : ⟨_, raw, .callRan hstep heCall child hres rest⟩ ∈
          Frame.Run.spine (Frame.Run.callRan hstep heCall child hres rest) := by
        rw [Frame.Run.spine]; exact List.mem_cons_self
      have hunl' := node_step_keeps_unlocked_of_tstore_ne hrec hpn (ht _ hnd)
        (fun h hu => hcalls _ hnd h hu _ hpn) hunl
      exact ihr raw rfl hrec
        (fun w hw => ht w (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hw))
        (fun w hw => hcalls w (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hw))
        hunl' m hm' hfin

private theorem spine_finish_unlocked_of_tstore_ne {r : Frame.Running} {raw : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit raw))
    (hrec : r.context.recipient = V4.manager)
    (ht : ∀ w ∈ Frame.Run.spine t,
      w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
      w.start.state.stack.headD 0 ≠ unlockedSlotU256)
    (hcalls : ∀ w ∈ Frame.Run.spine t,
      (∃ op, w.start.context.code.getOp w.start.pc = some (.next (.message op))) →
      V4.Unlocked (V4.Proof.nodeWorldN w) →
      ∀ n, w.parentNext = some n → V4.Unlocked (V4.Proof.nodeWorldN n))
    (hunl : V4.Unlocked (V4.Proof.nodeWorldN ⟨r, raw, t⟩)) :
    ∀ m ∈ Frame.Run.spine t, IsFinishNode m = true → V4.Unlocked (V4.Proof.nodeWorldN m) :=
  spine_finish_unlocked_of_tstore_ne_aux t raw rfl hrec ht hcalls hunl

/-- **A finishing PoolManager frame entered `Unlocked` finishes `Unlocked`** whenever its spine
preimages are hash-separated from the transient constants and its message calls preserve `Unlocked`. -/
theorem managerFrame_finishUnlocked {F : Frame.Run.Node}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsz : F.start.context.calldata.length < 2 ^ 128)
    (hap : V4.Proof.PreApart
      ((Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ++ V4.constantPres))
    (hunl : V4.Unlocked F.start.state.world) (hcalls : ManagerCallsKeepUnlocked F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
      V4.Unlocked (V4.Proof.nodeWorldN m) := by
  rcases F with ⟨r, raw, t⟩
  have hex : ∃ out st, raw = .ok (.finished out st) := by
    cases raw with
    | error _ => cases hfin
    | ok ex =>
      cases ex with
      | finished out st => exact ⟨out, st, rfl⟩
      | reverted _ _ | halted _ _ => cases hfin
  obtain ⟨out, st, rfl⟩ := hex
  have hcode : r.context.code = code := hF.code.trans code_eq_managerCode.symm
  have hrec : r.context.recipient = V4.manager := beq_iff_eq.mp hF.runsAs
  have hu : selectorOf r ≠ Nat.toU256 0x48c89491 := fun hsel =>
    unlock_reverts_of_unlocked hcode hF.entered.pc hrec hF.entered.stack hF.entered.memory
      hsz hsel hunl rfl t
  have ht := manager_tstore_ne_lock hcode hF.entered.pc (show Stops (.finished out st) from trivial)
    hF.entered.stack hu t hap
  exact spine_finish_unlocked_of_tstore_ne t hrec ht hcalls hunl

end Blanc.Lift.UniswapV4.PoolManager

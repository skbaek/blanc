import Blanc.Lift.UniswapV4.PoolManager.ClaimTransferBody
import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionDecode
import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionHash
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Uniswap.V4.Proof.ClaimTransferBook

/-! Spine hash obligations, entry dispatch, and world outcomes for deployed ERC-6909 transfers. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Proof

/-- Obligations shared by both ERC-6909 claim transfer arms: no calls, no TSTORE, every SSTORE
targets one of the two claim words or a typed permission slot, and finishing nodes see all four
claim preimages plus any branch-specific extra obligation. -/
def claimTransferOb (sender recipient : Address) (id : U256)
    (extra : List Bytes → Prop := fun _ => True) : NodeOb where
  sstore := fun H w =>
    (SStoreKey w).toNat = hashSlot (claimWordPre sender id) 0 ∨
    (SStoreKey w).toNat = hashSlot (claimWordPre recipient id) 0 ∨
    ClaimPermissionSlot H (SStoreKey w).toNat
  tstore := fun _ _ => False
  call := fun _ _ => False
  finish := fun H w =>
    w.start.getOp = some (.halt .return_) ∧
    claimInnerPre sender ∈ H ∧ claimInnerPre recipient ∈ H ∧
    claimWordPre sender id ∈ H ∧ claimWordPre recipient id ∈ H ∧
    extra H

theorem claimKey_toNat (a : Address) (id : U256) :
    (claimKey a.toU256 id).toNat = hashSlot (claimWordPre a id) 0 := by
  unfold claimKey claimWordPre claimInnerPre addrWord
  rw [← hashSlot_mapPre_zero, ← hashSlot_mapPre_zero, hashSlot_zero_eq_keccakN,
    hashSlot_zero_eq_keccakN, show (4 : U256).toNat = 4 from by decide, hashSlot_zero_eq_keccakN]

theorem claimAllowKey_toNat (owner spender : Address) (id : U256) :
    (claimAllowKey owner.toU256 spender.toU256 id).toNat =
      hashSlot (mapPre id.toBytes (hashSlot (allowanceSpenderPre owner spender) 0)) 0 := by
  unfold claimAllowKey allowanceSpenderPre allowanceOwnerPre addrWord
  rw [← hashSlot_mapPre_zero, ← hashSlot_mapPre_zero, ← hashSlot_mapPre_zero]
  rfl

private theorem claim_inner_preimage (h : Address) :
    mapPre h.toU256.toBytes (Bytes.toU256 [0x04]).toNat = claimInnerPre h := rfl

private theorem claim_outer_preimage (h : Address) (id : U256) :
    mapPre id.toBytes (hashSlot (claimInnerPre h) 0) = claimWordPre h id := by
  rw [claimWordPre, hashSlot_zero_eq_keccakN]

private theorem allow_owner_preimage (owner : Address) :
    mapPre owner.toU256.toBytes (Bytes.toU256 [0x05]).toNat = allowanceOwnerPre owner := rfl

private theorem keccakBytes_mapPre (a b : U256) :
    keccakBytes (mapPre a.toBytes b.toNat) = keccakTwoWords a b := by
  rw [mapPre, wordOf_toNat]
  rfl

private theorem hashSlot_allowanceOwner (owner : Address) :
    hashSlot (allowanceOwnerPre owner) 0 = (keccakTwoWords owner.toU256 5).toNat := by
  unfold allowanceOwnerPre addrWord
  rw [show (5 : Nat) = (5 : U256).toNat from rfl, hashSlot_mapPre_zero]

private theorem hashSlot_allowanceSpender (owner spender : Address) :
    hashSlot (allowanceSpenderPre owner spender) 0 =
      (keccakTwoWords spender.toU256 (keccakTwoWords owner.toU256 5)).toNat := by
  unfold allowanceSpenderPre addrWord
  rw [hashSlot_allowanceOwner, hashSlot_mapPre_zero]

private theorem hashSlot_claimOp (owner : Address) :
    hashSlot (mapPre owner.toU256.toBytes (Bytes.toU256 [0x03]).toNat) 0 =
      (keccakTwoWords owner.toU256 3).toNat := by
  rw [show (Bytes.toU256 [0x03]).toNat = (3 : U256).toNat from rfl, hashSlot_mapPre_zero]

private theorem mem_last {α : Type*} (x : α) (xs : List α) : x ∈ xs ++ [x] :=
  List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))

private theorem mem_prev {α : Type*} {x : α} {xs : List α} (h : x ∈ xs) (y : α) :
    x ∈ xs ++ [y] :=
  List.mem_append.mpr (.inl h)

private def claimQuietMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    i == 122 || i == 123 || i == 124 || i == 126 || i == 127

private theorem claimQuietMask_checked : entriesQuietH cert.prog claimQuietMask = true := by
  decide +kernel

private theorem claimNoWorldMask_checked : entriesNoWorldWrite cert.prog claimQuietMask = true := by
  decide +kernel

private def claimReturnTail : SFunc → Bool
  | .next op rest => OpQuietH (some (.next op)) && claimReturnTail rest
  | .dest rest => claimReturnTail rest
  | .last .return_ => true
  | _ => false

private theorem claim_return_tail {nd : Frame.Run.Node} {H : List Bytes} {f : SFunc}
    {O : NodeOb} (run : SFunc.RunSpine cert nd f none) (check : claimReturnTail f = true)
    (finish : ∀ w, w.start.getOp = some (.halt .return_) → O.finish H w) :
    SpineHist O H nd := by
  induction f generalizing nd with
  | next op f ih =>
    obtain ⟨quiet, tail⟩ := Bool.and_eq_true_iff.mp check
    cases run with
    | next hop _ next _ rest =>
      exact spineHist_cons_quiet next (by rw [hop]; exact quiet) (ih rest tail)
  | dest f ih =>
    cases run with
    | dest hop next _ rest =>
      exact spineHist_cons_quiet next (quietH_jump hop) (ih rest check)
  | last op =>
    cases op with
    | return_ =>
      cases run with
      | last hop _ next _ =>
        have decodes : nd.start.context.code.getOp nd.start.pc = some (.halt .return_) := hop
        unfold SpineHist
        rw [spine_of_parentNext_none next]
        refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hc => ?_, fun _ => finish nd decodes⟩, trivial⟩
        · rw [hs.1] at decodes; cases decodes
        · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at decodes; cases decodes
        · obtain ⟨msg, hmsg⟩ := isCallNode_getOp hc
          rw [hmsg] at decodes; cases decodes
    | _ => cases check
  | _ => cases check

private def claimJumpReturnTail (jIdx : Nat) : SFunc → Bool
  | .next op rest => OpQuietH (some (.next op)) && claimJumpReturnTail jIdx rest
  | .dest rest => claimJumpReturnTail jIdx rest
  | .jump k => k == jIdx
  | _ => false

private theorem claim_jump_return_tail {nd : Frame.Run.Node} {H : List Bytes} {f g : SFunc}
    {jIdx : Nat} {O : NodeOb} (run : SFunc.RunSpine cert nd f none)
    (check : claimJumpReturnTail jIdx f = true)
    (hj : cert.prog[jIdx]? = some g) (cg : claimReturnTail g = true)
    (finish : ∀ w, w.start.getOp = some (.halt .return_) → O.finish H w) :
    SpineHist O H nd := by
  induction f generalizing nd with
  | next op f ih =>
    obtain ⟨quiet, tail⟩ := Bool.and_eq_true_iff.mp check
    cases run with
    | next hop _ next _ rest =>
      exact spineHist_cons_quiet next (by rw [hop]; exact quiet) (ih rest tail)
  | dest f ih =>
    cases run with
    | dest hop next _ rest =>
      exact spineHist_cons_quiet next (quietH_jump hop) (ih rest check)
  | jump k =>
    have hk : k = jIdx := beq_iff_eq.mp check
    subst hk
    cases run with
    | jump _ hg hop next _ rest =>
      rw [hj] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact spineHist_cons_quiet next (quietH_jump hop) (claim_return_tail rest cg finish)
  | _ => cases check

private theorem claim_cpsH_sstore {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {key val : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hok : O.sstore H nd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_sstore_world hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) := hop
    have hnotT : IsTStoreNode nd → O.tstore H nd := fun ht => by
      have ht' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .tstore)) := ht
      rw [hop'] at ht'; cases ht'
    have hnotC : IsCallNode nd = true → O.call H nd := fun hc => by
      obtain ⟨msg, hm⟩ := isCallNode_getOp hc; rw [hop'] at hm; cases hm
    have hnotF : IsFinishNode nd = true → O.finish H nd := fun hf => by
      obtain ⟨hlt, hh⟩ := isFinishNode_getOp hf; rw [hop'] at hh; cases hh
    refine SpineSegH.cons hpn ⟨fun _ => hok, hnotT, hnotC, hnotF⟩ ?_
    rw [nodeHash_of_ne (by rw [hop']; intro eq; cases eq), List.append_nil]
    exact k _ hs' hc' hst' (fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j))

private theorem c122_decode_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {sz ret : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2d85_c122 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sz :: ret :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    mid.start.state.stack =
      calldataWord ctx.calldata 0x44 :: approveIdWord ctx :: permissionAddressWord ctx :: rest ∧
      mid.start.state.memory.ByteEq mem :=
  approve_decode_rest hs hc hst hm

private theorem c123_quiet_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {x y ret : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_2fed_c123 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) :
    mid.start.state.stack = (x - y) :: rest := by
  have visit : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2fed_c123
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) visit (fun h => by cases h)
  rw [hc] at run
  obtain ⟨_, hst', _, _⟩ := claim_debit_run run hst (Memory.ByteEq.refl _) rfl
  exact hst'

private theorem c124_quiet_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {x y ret : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_2ffa_c124 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) :
    mid.start.state.stack = (x + y) :: rest := by
  have visit : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2ffa_c124
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) visit (fun h => by cases h)
  rw [hc] at run
  obtain ⟨_, hst', _, _⟩ := claim_credit_run run hst (Memory.ByteEq.refl _) rfl
  exact hst'

private theorem c208_transfer_spine {nd : Frame.Run.Node} {ctx : CallContext} {stack : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_2b6c_c208 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = stack) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (claimTransferOb ctx.caller (calldataWord ctx.calldata 4).toAddress
      (calldataWord ctx.calldata 0x24)) (fun _ _ => False) H nd none := by
  let recipient := (calldataWord ctx.calldata 4).toAddress
  let id := calldataWord ctx.calldata 0x24
  dsimp only [t_2b6c_c208] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_2b72_c208] at hs
    step_clear_spine_all
    refine cpsH_callNext claimQuietMask_checked (by decide +kernel) hs hc hst hm
      (Qk := fun _ mid => mid.start.state.stack = calldataWord ctx.calldata 0x44 :: approveIdWord ctx ::
        permissionAddressWord ctx :: mask160 :: stack ∧ mid.start.state.memory.ByteEq mem) ?_ ?_
    · intro nd g mid found run context stk memEq
      obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[122]? = some t_2d85_c122 from rfl))
      exact c122_decode_rest run context stk memEq
    · intro _ nd _ _ _ _ _ _ hc ⟨hst, hm⟩ hs
      dsimp only [t_2b8f_c208] at hs
      step_clear_spine_all
      apply cpsH_keccak256 hs hc hst hm
      intro nd hs hc hst hm
      simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage,
        claim_inner_preimage] at hst ⊢
      step_clear_spine_all
      apply cpsH_keccak256 hs hc hst hm
      intro nd hs hc hst hm
      simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage,
        permission_hash_toNat, claim_outer_preimage] at hst ⊢
      step_clear_spine_all
      apply cpsH_sload hs hc hst hm
      intro nd sval hs hc hst hm
      step_clear_spine_all
      refine cpsH_callNext claimQuietMask_checked (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack = (sval - calldataWord ctx.calldata 0x44) ::
          keccakBytes (claimWordPre ctx.caller id) :: permissionAddressWord ctx :: mask160 ::
          calldataWord ctx.calldata 0x44 :: id :: stack) ?_ ?_
      · intro nd g mid found run context stk _
        obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[123]? = some t_2fed_c123 from rfl))
        exact c123_quiet_rest run context stk
      · intro _ nd _ _ _ _ _ _ hc hst hs
        have hm := Memory.ByteEq.refl nd.start.state.memory
        dsimp only [t_2bb4_c208] at hs
        step_clear_spine_all
        refine claim_cpsH_sstore hs hc hst hm ?_ ?_
        · dsimp only [claimTransferOb, SStoreKey]
          rw [hst, List.headD_cons, permission_hash_toNat]
          exact Or.inl rfl
        · intro nd hs hc hst hm
          have hrecAnd : (permissionAddressWord ctx).and mask160 = recipient.toU256 :=
            mask160_and_toAddress_toU256 _
          step_clear_spine_all
          norm_stack_runp hst
          rw [hrecAnd] at hst hm
          apply cpsH_keccak256 hs hc hst hm
          intro nd hs hc hst hm
          simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
            permission_map_preimage, claim_inner_preimage] at hst ⊢
          step_clear_spine_all
          apply cpsH_keccak256 hs hc hst hm
          intro nd hs hc hst hm
          simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
            permission_map_preimage, permission_hash_toNat, claim_outer_preimage] at hst ⊢
          step_clear_spine_all
          apply cpsH_sload hs hc hst hm
          intro nd sval2 hs hc hst hm
          step_clear_spine_all
          refine cpsH_callNext claimQuietMask_checked (by decide +kernel) hs hc hst hm
            (Qk := fun _ mid => mid.start.state.stack = (sval2 + calldataWord ctx.calldata 0x44) ::
              keccakBytes (claimWordPre recipient id) :: calldataWord ctx.calldata 0x44 ::
              recipient.toU256 :: id :: stack) ?_ ?_
          · intro nd g mid found run context stk _
            obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[124]? = some t_2ffa_c124 from rfl))
            exact c124_quiet_rest run context stk
          · intro _ nd _ _ _ _ _ _ hc hst hs
            have hm := Memory.ByteEq.refl nd.start.state.memory
            dsimp only [t_2bd9_c208] at hs
            step_clear_spine_all
            refine claim_cpsH_sstore hs hc hst hm ?_ ?_
            · dsimp only [claimTransferOb, SStoreKey]
              rw [hst, List.headD_cons, permission_hash_toNat]
              exact Or.inr (Or.inl rfl)
            · intro nd hs hc hst hm
              refine ⟨[], fun _ => claim_jump_return_tail hs (by decide +kernel)
                (show cert.prog[125]? = some t_0279_c125 from rfl) (by decide +kernel)
                fun _ hop => ?_, fun _ h => by cases h⟩
              refine ⟨hop, ?_, ?_, ?_, ?_, trivial⟩
              · exact mem_prev (mem_prev (mem_prev (mem_last _ _) _) _) _
              · exact mem_prev (mem_last _ _) _
              · dsimp only [approveIdWord, id]
                exact mem_prev (mem_prev (mem_last _ _) _) _
              · exact mem_last _ _
  · intro nd _ hs hc hst hm
    dsimp only [t_0330_c208] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

/-- The deployed `transfer` frame (`0x095bcdb6`) has no external calls or transient stores,
records all four claim balance preimages, and only writes the two claim slots. -/
theorem transfer_frame_spine {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (selector : calldataSelector F.start.context.calldata = 0x095bcdb6) :
    SpineHist (claimTransferOb F.start.context.caller
      (calldataWord F.start.context.calldata 4).toAddress
      (calldataWord F.start.context.calldata 0x24)) [] F := by
  have word := calldataWord_shr_of_selector selector (by decide : 0x095bcdb6 < 2 ^ 32)
  have route : (findSelector (Nat.toU256 0x095bcdb6) 32 c0_dispatch_head).map Subtype.val = some 208 := by
    decide +kernel
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  refine (manager_dispatch_spine word (by decide) route spine rfl entered.stack (Memory.ByteEq.refl _)
    (fun _ _ found run context stack memory => ?_)).spineHist
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[208]? = some t_2b6c_c208 from rfl))
  exact c208_transfer_spine run context stack memory

/-- World outcome for a finished deployed `transfer` frame (`0x095bcdb6`). -/
theorem transfer_outcome {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st)) (size : FrameSized F)
    (selector : calldataSelector F.start.context.calldata = 0x095bcdb6) :
    let ctx := F.start.context
    let recipient := (calldataWord ctx.calldata 4).toAddress
    let id := calldataWord ctx.calldata 0x24
    ClaimMove ctx (claimKey ctx.caller.toU256 id) (claimKey recipient.toU256 id)
      (nodeWorldN F) st.world := by
  have hlen : 4 ≤ F.start.context.calldata.length :=
    (manager_frame_dispatch frame (by rw [raw]; rfl) size).1
  have word := calldataWord_shr_of_selector selector (by decide : 0x095bcdb6 < 2 ^ 32)
  have route : (findSelector (Nat.toU256 0x095bcdb6) 32 c0_dispatch_head).map Subtype.val = some 208 := by
    decide +kernel
  rcases F with ⟨r, exit, run⟩
  dsimp only at raw
  subst exit
  obtain ⟨f, found, hrun⟩ := PoolManager.lift (frame.code.trans code_eq_managerCode.symm)
    frame.entered.pc (by trivial) run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have mem : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := frame.entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  obtain ⟨s, g, found, hs, hst, hm, hw⟩ := manager_dispatch_entry ⟨hlen, size.1⟩ word (by decide)
    route hrun frame.entered.stack mem rfl
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[208]? = some t_2b6c_c208 from rfl))
  exact c208_transfer_spec hs hst hm hw

/-! ### Inline `transferFrom` (`0xfe99049a`) dispatch and world-carrying spine -/

private theorem byteEq_eq {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

private theorem quiet_op_next {nd : Frame.Run.Node} {n : NextOp}
    (hop : NextOp.At nd.start.context.code nd.start.pc n) (hq : OpQuietH (some (.next n)) = true) :
    OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
  rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]
  exact hq

section WorldSpine

variable {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
  {mem : Memory} {w0 : World}

private theorem cpsHw_dest {st : List U256}
    (hs : SFunc.RunSpine cert nd (.dest f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) ((Burn.stack_eq hb).trans hst)
        (byteEq_eq (Burn.memory_eq hb) hm) ((Burn.world_eq hb).trans hw))

private theorem cpsHw_push {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_pop {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .pop) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_dup {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hm', hw'⟩ := step_dup hv' hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_swap {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hrun
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_unary {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_binary {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_binary_shift {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary_shift hf hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_mstore {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hrun
    refine SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' fun j => ?_) (hw'.trans hw))
    rw [Memory.byteAt_write, Memory.byteAt_write]
    split
    · rfl
    · exact hm j

private theorem cpsHw_calldataload {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldataload) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldataload hst hrun
    rw [hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_calldatasize {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldatasize) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldatasize hrun
    rw [hst, hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_callvalue {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .callvalue) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_callvalue hrun
    rw [hst, hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_caller {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .caller) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_caller hrun
    rw [hst, hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_keccak256 {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      SpineSegH O Q (H ++ [(mem.read i.toNat sz.toNat).1]) nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_keccak256 hst hrun
    have hrd : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hm.agreeOn _ _)
    rw [hrd] at hst'
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := hop
    refine SpineSegH.cons hpn (O.at_of_free H (by rw [hop']; rfl)) ?_
    rw [nodeHash_keccak hop' hst, hrd]
    exact k _ hs' ((parentNext_context hpn).trans hc) hst' (hm'.trans hm) (hw'.trans hw)

private theorem cpsHw_sload {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = claimStored ctx w0 skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_sload hst hrun
    rw [hc, hw] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm) (hw'.trans hw))

private theorem cpsHw_branch {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.branch f g) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hwz, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hwz hs' ((parentNext_context hpn).trans hc) hst'.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' ((parentNext_context hpn).trans hc) hst'.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw))

private theorem cpsHw_branchTo {kIdx : Nat} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.branchTo f kIdx) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN)
    (knz : ∀ nx g, w ≠ 0 → cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hwz, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hwz hs' ((parentNext_context hpn).trans hc) hst'.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' ((parentNext_context hpn).trans hc) hst'.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw))

private theorem cpsHw_jump {jIdx : Nat} {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.jump jIdx) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx g, cert.prog[jIdx]? = some g → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ _ hg hs' ((parentNext_context hpn).trans hc) (List.cons.inj hpb).2.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw))

private theorem cpsHw_callNext {mask : List Bool} {kIdx : Nat}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {d : U256} {rest : List U256}
    (hent : entriesQuietH cert.prog mask = true) (hnow : entriesNoWorldWrite cert.prog mask = true)
    (hmk : mask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (hcallee : ∀ nx g mid, cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      Qk nx mid)
    (hcont : ∀ nx mid e, cert.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → mid.start.state.world = w0 → Qk nx mid →
      SFunc.RunSpine cert mid f endN → SpineSegH O Q H mid endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    refine ⟨H, fun _ => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs'.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun _ hm => by cases hm),
      fun _ hm => by cases hm⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).trans hc
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_eq (PopBurn.memory_eq pb) hm
    have hw1 : _ := (PopBurn.world_eq pb).trans hw
    have hwMid := (hs1.world_eq_of_entry hnow hmk hg).trans hw1
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨Hm, h1, h2⟩ :=
      hcont _ mid e he hc' hst1 hm1 hstk' hmctx hwMid (hcallee _ _ _ hg hs1 hc' hst1 hm1) hs2
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs1.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun m hm => by
        cases hm; exact h1 hend), h2⟩

end WorldSpine

syntax "step_world_spine" : tactic

open Lean in
macro_rules
  | `(tactic| step_world_spine) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let node := mkIdent `nd
    `(tactic|
      first
      | (apply cpsHw_dest $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_push $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_pop $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_dup $hs $hc $hst rfl $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_swap $hs $hc $hst rfl $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_unary rfl rfl $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_binary rfl rfl $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_binary_shift rfl rfl $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_mstore $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_calldataload $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_calldatasize $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_callvalue $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw)
      | (apply cpsHw_caller $hs $hc $hst $hm $hw; intro $node $hs $hc $hst $hm $hw))

macro "step_world_spine_all" : tactic => `(tactic| repeat step_world_spine)

private inductive LastMissRoute (sel : U256) : SFunc → Prop where
  | last : LastMissRoute sel t_0179_c0
  | step {bytes dest : Bytes} {hb : bytes.length ≤ 32} {hd : dest.length ≤ 32} {tail : SFunc}
      {index : Nat} (ne : sel ≠ Bytes.toU256 bytes) (rest : LastMissRoute sel tail) :
      LastMissRoute sel (.next (.plain (.dup 0)) (.next (.push bytes hb) (.next (.plain .eq)
        (.next (.push dest hd) (.branchTo tail index)))))

private theorem last_route_checked :
    LastMissRoute (Nat.toU256 0xfe99049a) c0_dispatch_head := by
  iterate 31 (refine .step (by decide) ?_)
  exact .last

private theorem LastMissRoute.enter {sel : U256} {tree : SFunc} (route : LastMissRoute sel tree)
    {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {o : Outcome} {mem : Memory} {w : World}
    (run : SFunc.RunP (StepIn T) cert.prog ctx s tree o) (stack : s.stack = [sel])
    (memory : s.memory.ByteEq mem) (world : s.world = w) :
    ∃ s', SFunc.RunP (StepIn T) cert.prog ctx s' t_0179_c0 o ∧
      s'.stack = [sel] ∧ s'.memory.ByteEq mem ∧ s'.world = w := by
  induction route generalizing s with
  | last => exact ⟨s, run, stack, memory, world⟩
  | step ne _ ih =>
    apply runp_dispatch_miss ne run stack memory world
    intro _ body st m w'
    exact ih body st m w'

private theorem LastMissRoute.spineW {sel : U256} {tree : SFunc} (route : LastMissRoute sel tree)
    {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {w0 : World} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd tree none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (body : ∀ nx, SFunc.RunSpine cert nx t_0179_c0 none →
      nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  induction route generalizing nd with
  | last => exact body nd hs hc hst hm hw
  | step ne _ ih =>
    step_world_spine_all
    apply cpsHw_branchTo hs hc hst hm hw
    · intro nx _ run ctx stack mem w
      exact ih run ctx stack mem w
    · intro _ _ hne _ _ _ _ _ _
      exact (ne (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

private theorem manager_dispatch_last_spineW {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {w0 : World} {O : NodeOb} {H : List Bytes}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Nat.toU256 0xfe99049a)
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (body : ∀ nx, SFunc.RunSpine cert nx t_0186_c0 none →
      nx.start.context = ctx → nx.start.state.stack = [] →
      nx.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes) →
      nx.start.state.world = w0 → SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  dsimp only [t_0000_c0] at hs
  step_world_spine_all
  apply cpsHw_branch hs hc hst hm hw
  · intro nd _ hs hc hst hm _
    dsimp only [t_000f_c0] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm hw
    dsimp only [t_0012_c0] at hs
    step_world_spine_all
    norm_stack_runp hst
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsHw_branch hs hc hst hm hw
    · intro nd _ hs hc hst hm hw
      dsimp only [t_0023_c0] at hs
      apply cpsHw_pop hs hc hst hm hw
      intro nd hs hc hst hm hw
      have hm' : nd.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes) := by
        intro j
        rw [hm j, show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]
      apply last_route_checked.spineW hs hc hst hm' hw
      intro nd hs hc hst hm hw
      dsimp only [t_0179_c0] at hs
      step_world_spine_all
      have hselEq : Bytes.toU256 [0xfe, 0x99, 0x04, 0x9a] = Nat.toU256 0xfe99049a := rfl
      rw [hselEq] at hst
      apply cpsHw_branch hs hc hst hm hw
      · intro nd hz _ _ _ _ _
        exact (U256.eqCheck_eq_zero_iff.mp hz rfl).elim
      · intro nd _ hs hc hst hm hw
        exact body nd hs hc hst hm hw
    · intro _ hne _ _ _ _ _
      exact ((by decide : Nat.toU256 0xfe99049a ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
        (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

private theorem c126_decode_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {ret : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2d3f_c126 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    calldataWord ctx.calldata 0x04 = calldataWord ctx.calldata 0x04 &&& mask160 ∧
      mid.start.state.stack = calldataWord ctx.calldata 0x04 :: rest ∧
      mid.start.state.memory.ByteEq mem := by
  have visit : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2d3f_c126
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) visit (fun h => by cases h)
  rw [hc] at run
  obtain ⟨clean, stack, memory, _⟩ := c126_spec run hst hm (w0 := nd.start.state.world) rfl
  exact ⟨clean, stack, memory⟩

private theorem c127_decode_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {ret : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2d62_c127 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    calldataWord ctx.calldata 0x24 = calldataWord ctx.calldata 0x24 &&& mask160 ∧
      mid.start.state.stack = calldataWord ctx.calldata 0x24 :: rest ∧
      mid.start.state.memory.ByteEq mem := by
  have visit : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2d62_c127
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) visit (fun h => by cases h)
  rw [hc] at run
  obtain ⟨clean, stack, memory, _⟩ := c127_spec run hst hm (w0 := nd.start.state.world) rfl
  exact ⟨clean, stack, memory⟩

def transferFromExtra (ctx : CallContext) (w0 : World) (sender : Address) (id : U256)
    (H : List Bytes) : Prop :=
  ctx.caller ≠ sender →
    (claimStored ctx w0 (claimOperatorKey sender.toU256 ctx.caller.toU256) &&& 0xff) = 0 →
    claimStored ctx w0 (claimAllowKey sender.toU256 ctx.caller.toU256 id) ≠ U256.max →
    ClaimPermissionSlot H (claimAllowKey sender.toU256 ctx.caller.toU256 id).toNat

private theorem c2_transferFrom_spine {nd : Frame.Run.Node} {ctx : CallContext} {w0 : World}
    {senderW recW topic amount id : U256} {rest : List U256} {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0219_c2 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = recW :: mask160 :: Nat.toU256 0x279 :: topic :: senderW ::
      amount :: id :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hsend : senderW = senderW.toAddress.toU256) (_hrec : recW = recW.toAddress.toU256)
    (allowOk : transferFromExtra ctx w0 senderW.toAddress id H) :
    SpineSegH (claimTransferOb senderW.toAddress recW.toAddress id
      (transferFromExtra ctx w0 senderW.toAddress id)) (fun _ _ => False) H nd none := by
  let sender := senderW.toAddress
  let recipient := recW.toAddress
  dsimp only [t_0219_c2] at hs
  step_clear_spine_all
  rw [hsend] at hst hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage,
    claim_inner_preimage] at hst ⊢
  step_clear_spine_all
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage,
    permission_hash_toNat, claim_outer_preimage] at hst ⊢
  step_clear_spine_all
  apply cpsH_sload hs hc hst hm
  intro nd sval hs hc hst hm
  step_clear_spine_all
  refine cpsH_callNext claimQuietMask_checked (by decide +kernel) hs hc hst hm
    (Qk := fun _ mid => mid.start.state.stack = (sval - amount) ::
      keccakBytes (claimWordPre sender id) :: recW :: mask160 :: Nat.toU256 0x279 :: topic ::
      senderW.toAddress.toU256 :: amount :: id :: rest) ?_ ?_
  · intro nd g mid found run context stk _
    obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[123]? = some t_2fed_c123 from rfl))
    exact c123_quiet_rest run context stk
  · intro _ nd _ _ _ _ _ _ hc hst hs
    have hm := Memory.ByteEq.refl nd.start.state.memory
    dsimp only [t_023a_c2] at hs
    step_clear_spine_all
    refine claim_cpsH_sstore hs hc hst hm ?_ ?_
    · dsimp only [claimTransferOb, SStoreKey]
      rw [hst, List.headD_cons, permission_hash_toNat]
      exact Or.inl rfl
    · intro nd hs hc hst hm
      have hrecAnd : recW.and mask160 = recipient.toU256 := mask160_and_toAddress_toU256 _
      step_clear_spine_all
      norm_stack_runp hst
      rw [hrecAnd] at hst hm
      apply cpsH_keccak256 hs hc hst hm
      intro nd hs hc hst hm
      simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
        permission_map_preimage, claim_inner_preimage] at hst ⊢
      step_clear_spine_all
      apply cpsH_keccak256 hs hc hst hm
      intro nd hs hc hst hm
      simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
        permission_map_preimage, permission_hash_toNat, claim_outer_preimage] at hst ⊢
      step_clear_spine_all
      apply cpsH_sload hs hc hst hm
      intro nd sval2 hs hc hst hm
      step_clear_spine_all
      refine cpsH_callNext claimQuietMask_checked (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack = (sval2 + amount) ::
          keccakBytes (claimWordPre recipient id) :: amount :: Nat.toU256 0x279 :: topic ::
          senderW.toAddress.toU256 :: recipient.toU256 :: id :: rest) ?_ ?_
      · intro nd g mid found run context stk _
        obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[124]? = some t_2ffa_c124 from rfl))
        exact c124_quiet_rest run context stk
      · intro _ nd _ _ _ _ _ _ hc hst hs
        have hm := Memory.ByteEq.refl nd.start.state.memory
        dsimp only [t_025f_c2] at hs
        step_clear_spine_all
        refine claim_cpsH_sstore hs hc hst hm ?_ ?_
        · dsimp only [claimTransferOb, SStoreKey]
          rw [hst, List.headD_cons, permission_hash_toNat]
          exact Or.inr (Or.inl rfl)
        · intro nd hs hc hst hm
          refine ⟨[], fun _ => claim_jump_return_tail hs (by decide +kernel)
            (show cert.prog[155]? = some t_0279_c155 from rfl) (by decide +kernel)
            fun _ hop => ?_, fun _ h => by cases h⟩
          refine ⟨hop, ?_, ?_, ?_, ?_, ?_⟩
          · exact mem_prev (mem_prev (mem_prev (mem_last _ _) _) _) _
          · exact mem_prev (mem_last _ _) _
          · exact mem_prev (mem_prev (mem_last _ _) _) _
          · exact mem_last _ _
          · exact fun ns noOp nm =>
              (allowOk ns noOp nm).mono fun x hx =>
                mem_prev (mem_prev (mem_prev (mem_prev hx _) _) _) _

private theorem c1_transferFrom_spine {nd : Frame.Run.Node} {ctx : CallContext} {w0 : World}
    {cond senderW recW topic amount id : U256} {rest : List U256} {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0214_c1 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = cond :: recW :: mask160 :: Nat.toU256 0x279 :: topic ::
      senderW :: amount :: id :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (hsend : senderW = senderW.toAddress.toU256) (hrec : recW = recW.toAddress.toU256)
    (hcond : cond = 0 →
      ¬ (ctx.caller ≠ senderW.toAddress ∧
        (claimStored ctx w0 (claimOperatorKey senderW.toAddress.toU256 ctx.caller.toU256) &&& 0xff) = 0)) :
    SpineSegH (claimTransferOb senderW.toAddress recW.toAddress id
      (transferFromExtra ctx w0 senderW.toAddress id)) (fun _ _ => False) H nd none := by
  dsimp only [t_0214_c1] at hs
  step_world_spine_all
  apply cpsHw_branch hs hc hst hm hw
  · intro nd hz hs hc hst hm _
    exact c2_transferFrom_spine hs hc hst hm hsend hrec fun ns noOp => (hcond hz ⟨ns, noOp⟩).elim
  · intro nd _ hs hc hst hm hw
    dsimp only [t_0287_c1] at hs
    step_world_spine_all
    have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
      (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
    have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
      (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
    rw [hsend] at hm
    apply cpsHw_keccak256 hs hc hst hm hw
    intro nd hs hc hst hm hw
    simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
      permission_map_preimage, allow_owner_preimage] at hst ⊢
    step_world_spine_all
    apply cpsHw_keccak256 hs hc hst hm hw
    intro nd hs hc hst hm hw
    simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
      permission_map_preimage, permission_hash_toNat, hcaller] at hst ⊢
    change SpineSegH _ _ (H ++ [allowanceOwnerPre senderW.toAddress] ++
      [allowanceSpenderPre senderW.toAddress ctx.caller]) nd none
    step_world_spine_all
    apply cpsHw_keccak256 hs hc hst hm hw
    intro nd hs hc hst hm hw
    simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
      permission_map_preimage, permission_hash_toNat] at hst ⊢
    apply cpsHw_sload hs hc hst hm hw
    intro nd hs hc hst hm hw
    step_world_spine_all
    apply cpsHw_branch hs hc hst hm hw
    · intro nd hz hs hc hst hm _
      have maxEq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = U256.max := by decide
      rw [maxEq, hashSlot_allowanceOwner, hashSlot_mapPre_zero, keccakBytes_mapPre] at hz
      have eqMax : claimStored ctx w0 (claimAllowKey senderW.toAddress.toU256 ctx.caller.toU256 id) =
          U256.max := by
        unfold claimAllowKey
        exact u256_sub_eq_zero_iff_eq.mp hz
      dsimp only [t_02d3_c3] at hs
      step_clear_spine_all
      apply cpsH_jump hs hc hst hm
      intro nd g found hs hc hst hm
      obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[2]? = some t_0219_c2 from rfl))
      exact c2_transferFrom_spine hs hc hst hm hsend hrec fun _ _ nm => (nm eqMax).elim
    · intro nd _ hs hc hst hm _
      dsimp only [t_02da_c1] at hs
      step_clear_spine_all
      norm_stack_runp hst
      rw [hashSlot_allowanceOwner, hashSlot_mapPre_zero, keccakBytes_mapPre] at hst
      refine cpsH_callNext claimQuietMask_checked (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack =
          (claimStored ctx w0 (keccakTwoWords id (keccakTwoWords ctx.caller.toU256
            (keccakTwoWords senderW.toAddress.toU256 5))) - amount) :: recW :: mask160 ::
          Nat.toU256 0x279 :: topic :: senderW :: amount :: id :: rest) ?_ ?_
      · intro nd g mid found run context stk _
        obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[123]? = some t_2fed_c123 from rfl))
        exact c123_quiet_rest run context stk
      · intro _ nd _ _ _ _ _ _ hc hst hs
        have hm := Memory.ByteEq.refl nd.start.state.memory
        dsimp only [t_02e3_c1] at hs
        step_clear_spine_all
        rw [hsend] at hm
        apply cpsH_keccak256 hs hc hst hm
        intro nd hs hc hst hm
        simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
          permission_map_preimage, allow_owner_preimage] at hst ⊢
        step_clear_spine_all
        apply cpsH_keccak256 hs hc hst hm
        intro nd hs hc hst hm
        simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
          permission_map_preimage, permission_hash_toNat, hcaller] at hst ⊢
        step_clear_spine_all
        apply cpsH_keccak256 hs hc hst hm
        intro nd hs hc hst hm
        simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
          permission_map_preimage, permission_hash_toNat] at hst ⊢
        refine claim_cpsH_sstore hs hc hst hm ?_ ?_
        · dsimp only [claimTransferOb, SStoreKey]
          rw [hst, List.headD_cons, permission_hash_toNat]
          refine Or.inr (Or.inr (.allowance senderW.toAddress ctx.caller id ?_ ?_ ?_))
          · exact mem_prev (mem_prev (mem_last _ _) _) _
          · exact mem_prev (mem_last _ _) _
          · exact mem_last _ _
        · intro nd hs hc hst hm
          step_clear_spine_all
          apply cpsH_jump hs hc hst hm
          intro nd g found hs hc hst hm
          obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[3]? = some t_02d3_c3 from rfl))
          dsimp only [t_02d3_c3] at hs
          step_clear_spine_all
          apply cpsH_jump hs hc hst hm
          intro nd g found hs hc hst hm
          obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[2]? = some t_0219_c2 from rfl))
          refine c2_transferFrom_spine hs hc hst hm hsend hrec fun _ _ _ => ?_
          rw [claimAllowKey_toNat]
          refine .allowance senderW.toAddress ctx.caller id ?_ ?_ ?_
          · exact mem_prev (mem_prev (mem_last _ _) _) _
          · exact mem_prev (mem_last _ _) _
          · exact mem_last _ _

private theorem c0_transferFrom_spine {nd : Frame.Run.Node} {ctx : CallContext} {stack : List U256}
    {mem : Memory} {w0 : World} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0186_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = stack) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) :
    let sender := (calldataWord ctx.calldata 4).toAddress
    let recipient := (calldataWord ctx.calldata 0x24).toAddress
    let id := calldataWord ctx.calldata 0x44
    SpineSegH (claimTransferOb sender recipient id (transferFromExtra ctx w0 sender id))
      (fun _ _ => False) H nd none := by
  dsimp only [t_0186_c0] at hs
  step_world_spine_all
  apply cpsHw_branch hs hc hst hm hw
  · intro nd _ hs hc hst hm hw
    dsimp only [t_018c_c0] at hs
    step_world_spine_all
    apply cpsHw_branch hs hc hst hm hw
    · intro nd _ hs hc hst hm hw
      dsimp only [t_01b6_c0] at hs
      step_world_spine_all
      refine cpsHw_callNext claimQuietMask_checked claimNoWorldMask_checked (by decide +kernel)
        hs hc hst hm hw
        (Qk := fun _ mid => calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 ∧
          mid.start.state.stack = calldataWord ctx.calldata 4 :: stack ∧
          mid.start.state.memory.ByteEq mem) ?_ ?_
      · intro nd g mid found run context stk memEq
        obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[126]? = some t_2d3f_c126 from rfl))
        exact c126_decode_rest run context stk memEq
      · intro _ nd _ _ _ _ _ _ hc hw ⟨hsend0, hst, hm⟩ hs
        dsimp only [t_01bd_c0] at hs
        step_world_spine_all
        refine cpsHw_callNext claimQuietMask_checked claimNoWorldMask_checked (by decide +kernel)
          hs hc hst hm hw
          (Qk := fun _ mid => calldataWord ctx.calldata 0x24 = calldataWord ctx.calldata 0x24 &&& mask160 ∧
            mid.start.state.stack = calldataWord ctx.calldata 0x24 :: calldataWord ctx.calldata 4 ::
              stack ∧ mid.start.state.memory.ByteEq mem) ?_ ?_
        · intro nd g mid found run context stk memEq
          obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[127]? = some t_2d62_c127 from rfl))
          exact c127_decode_rest run context stk memEq
        · intro _ nd _ _ _ _ _ _ hc hw ⟨hrec0, hst, hm⟩ hs
          have hsend : calldataWord ctx.calldata 4 = (calldataWord ctx.calldata 4).toAddress.toU256 :=
            hsend0.trans (mask160_and_toAddress_toU256 _)
          have hrec : calldataWord ctx.calldata 0x24 = (calldataWord ctx.calldata 0x24).toAddress.toU256 :=
            hrec0.trans (mask160_and_toAddress_toU256 _)
          dsimp only [t_01c5_c0] at hs
          step_world_spine_all
          norm_stack_runp hst
          have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
          have h44 : (Bytes.toU256 [0x44]).toNat = 0x44 := by decide
          have h64 : (Bytes.toU256 [0x64]).toNat = 0x64 := by decide
          have h279 : Bytes.toU256 [0x02, 0x79] = Nat.toU256 0x279 := rfl
          have hsendAnd : (calldataWord ctx.calldata 4).and mask160 = calldataWord ctx.calldata 4 :=
            hsend0.symm
          rw [hmask, h44, h64, h279, hsendAnd] at hst
          apply cpsHw_branch hs hc hst hm hw
          · intro nd hz hs hc hst hm hw
            refine c1_transferFrom_spine hs hc hst hm hw hsend hrec fun _ ⟨ns, _⟩ => ?_
            apply ns
            have eqW : ctx.caller.toU256 = calldataWord ctx.calldata 4 :=
              U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz)
            rw [← toAddress_toU256 ctx.caller, eqW]
          · intro nd _ hs hc hst hm hw
            dsimp only [t_030d_c0] at hs
            step_world_spine_all
            have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
              (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
            rw [hsend] at hm
            apply cpsHw_keccak256 hs hc hst hm hw
            intro nd hs hc hst hm hw
            simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
              permission_map_preimage] at hst ⊢
            step_world_spine_all
            apply cpsHw_keccak256 hs hc hst hm hw
            intro nd hs hc hst hm hw
            simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize,
              permission_map_preimage, permission_hash_toNat, hcaller] at hst ⊢
            apply cpsHw_sload hs hc hst hm hw
            intro nd hs hc hst hm hw
            step_world_spine_all
            apply cpsHw_jump hs hc hst hm hw
            intro nd g found hs hc hst hm hw
            obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[1]? = some t_0214_c1 from rfl))
            refine c1_transferFrom_spine hs hc hst hm hw hsend hrec fun hz ⟨_, noOp⟩ => ?_
            have hff : Bytes.toU256 [0xff] = (255 : U256) := by decide
            rw [hff, hashSlot_claimOp, keccakBytes_mapPre] at hz
            exact (U256.eqCheck_eq_zero_iff.mp hz) noOp
    · intro nd _ hs hc hst hm _
      dsimp only [t_0330_c0] at hs
      step_clear_spine_all
      exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm _
    dsimp only [t_0330_c0] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

/-- The deployed `transferFrom` frame (`0xfe99049a`) has no external calls or transient stores,
records all four claim balance preimages (and allowance preimages when allowance is debited),
and only writes claim balance slots or typed permission slots. -/
theorem transferFrom_frame_spine {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (selector : calldataSelector F.start.context.calldata = 0xfe99049a) :
    let ctx := F.start.context
    let sender := (calldataWord ctx.calldata 4).toAddress
    let recipient := (calldataWord ctx.calldata 0x24).toAddress
    let id := calldataWord ctx.calldata 0x44
    SpineHist (claimTransferOb sender recipient id (transferFromExtra ctx (nodeWorldN F) sender id)) [] F := by
  have word := calldataWord_shr_of_selector selector (by decide : 0xfe99049a < 2 ^ 32)
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  refine (manager_dispatch_last_spineW word spine rfl entered.stack (Memory.ByteEq.refl _) rfl
    (fun _ run context stack memory hw => ?_)).spineHist
  exact c0_transferFrom_spine run context stack memory hw

/-- World outcome for a finished deployed `transferFrom` frame (`0xfe99049a`). -/
theorem transferFrom_outcome {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st)) (size : FrameSized F)
    (selector : calldataSelector F.start.context.calldata = 0xfe99049a) :
    let ctx := F.start.context
    let sender := (calldataWord ctx.calldata 4).toAddress
    let recipient := (calldataWord ctx.calldata 0x24).toAddress
    let id := calldataWord ctx.calldata 0x44
    TransferFromBodyEffect ctx sender recipient id (nodeWorldN F) st.world := by
  have hlen : 4 ≤ F.start.context.calldata.length :=
    (manager_frame_dispatch frame (by rw [raw]; rfl) size).1
  have word := calldataWord_shr_of_selector selector (by decide : 0xfe99049a < 2 ^ 32)
  rcases F with ⟨r, exit, run⟩
  dsimp only at raw
  subst exit
  obtain ⟨f, found, hrun⟩ := PoolManager.lift (frame.code.trans code_eq_managerCode.symm)
    frame.entered.pc (by trivial) run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have mem : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := frame.entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  change FinishedPred (fun _ st' =>
    let ctx := ({ start := r, exit := Except.ok (Frame.Exit.finished out st), run := run } :
      Frame.Run.Node).start.context
    TransferFromBodyEffect ctx (calldataWord ctx.calldata 4).toAddress
      (calldataWord ctx.calldata 0x24).toAddress (calldataWord ctx.calldata 0x44)
      (nodeWorldN { start := r, exit := Except.ok (Frame.Exit.finished out st), run := run })
      st'.world) (.halted (.finished out st))
  refine c0_to_selector ⟨hlen, size.1⟩ ?_ hrun frame.entered.stack mem rfl ?_
  · change calldataWord ({ start := r, exit := Except.ok (Frame.Exit.finished out st), run := run } :
        Frame.Run.Node).start.context.calldata 0 >>> (Bytes.toU256 [0xe0]).toNat ≠ _
    rw [show (Bytes.toU256 [0xe0]).toNat = 224 by decide, word]
    decide
  · intro s hs hst hm hw
    rw [show (Bytes.toU256 [0xe0]).toNat = 224 by decide] at hst
    change s.stack = [calldataWord ({ start := r, exit := Except.ok (Frame.Exit.finished out st), run := run } :
      Frame.Run.Node).start.context.calldata 0 >>> 224] at hst
    rw [word] at hst
    obtain ⟨s, hs, hst, hm, hw⟩ := last_route_checked.enter hs hst hm hw
    dsimp only [t_0179_c0] at hs
    step_runp_all
    have hselEq : Bytes.toU256 [0xfe, 0x99, 0x04, 0x9a] = Nat.toU256 0xfe99049a := rfl
    rw [hselEq] at hst
    apply runp_branch hs hst hm hw
    · intro _ hz _ _ _ _
      exact (U256.eqCheck_eq_zero_iff.mp hz rfl).elim
    · intro s _ hs hst hm hw
      exact c0_transferFrom_spec hs hst hm hw

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.ClaimMintBurnBody
import Blanc.Lift.UniswapV4.PoolManager.ClaimTransferSpine
import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.ClearSpineTail
import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionHash

/-!
Spine preimage-history walks for the deployed ERC-6909 `mint` (`0x156e29f6`) and `burn`
(`0xf5298aca`) PoolManager entries, establishing `SpineHist` up to `.halt .stop` (recording
`claimInnerPre`, `claimOuterPre`, `deltaPre` when `amount ≠ 0`, and allowance permission parents on
the non-self non-operator non-max `burn` branch).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- Spine obligation for `mint` and `burn`: no external calls, and any `.halt .stop` finish occurs
after hashing the claim inner/outer preimages, the delta preimage (when `amount ≠ 0`), and `extra`. -/
def claimMintBurnOb (caller owner cur : Address) (amount : U256)
    (extra : List Bytes → Prop := fun _ => True) : NodeOb where
  call := fun _ _ => False
  finish := fun H w =>
    w.start.getOp = some (.halt .stop) ∧
    claimInnerPre owner ∈ H ∧
    claimOuterPre owner cur ∈ H ∧
    (amount ≠ 0 → deltaPre caller cur ∈ H) ∧
    extra H

/-- Additional permission-parent invariant required at finish for `burn`: if `caller ≠ owner`,
not an operator, and allowance is not `U256.max`, then all three allowance preimages were hashed. -/
private def claimStoredState (ctx : CallContext) (ws : State) (key : U256) : U256 :=
  (ws.get ctx.recipient).storage.get key

def burnExtra (ctx : CallContext) (ws : State) (owner cur : Address) (H : List Bytes) : Prop :=
  ctx.caller ≠ owner →
  (claimStoredState ctx ws (claimOperatorKey owner.toU256 ctx.caller.toU256) &&& 0xff) = 0 →
  claimStoredState ctx ws (claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256) ≠ U256.max →
  ClaimPermissionSlot H (claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256).toNat

private theorem delta_read_mem (mem : Memory) (target tok : Address) :
    (((mem.write (Bytes.toU256 []).toNat (target.toU256 &&& mask160).toBytes).write
      (Bytes.toU256 [0x20]).toNat (tok.toU256 &&& mask160).toBytes).read
        (Bytes.toU256 []).toNat (Bytes.toU256 [0x40]).toNat).1 = deltaPre target tok := by
  have ht : target.toU256 &&& mask160 = target.toU256 := by
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  have hk : tok.toU256 &&& mask160 = tok.toU256 := by
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  have h0 : (Bytes.toU256 []).toNat = 0 := rfl
  have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  rw [ht, hk, h0, h20, h40, clear_delta_preimage]
  rfl

private theorem mem_head_last {x : Bytes} {l : List Bytes} : x ∈ l ++ [x] :=
  List.mem_append_right _ List.mem_cons_self

private theorem mem_extend_list {x : Bytes} {l extra : List Bytes} (h : x ∈ l) : x ∈ l ++ extra :=
  List.mem_append_left _ h

private theorem byteEq_eq {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

private theorem quiet_op_next {nd : Frame.Run.Node} {n : NextOp}
    (hop : NextOp.At nd.start.context.code nd.start.pc n) (hq : OpQuietH (some (.next n)) = true) :
    OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
  rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]
  exact hq

/-! ### Quiet masks for `122/123/124/128`, `193/173` (with `tstore`), and message-free tail -/

private def mbQuietMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    i == 122 || i == 123 || i == 124 || i == 128

private theorem mbQuietMask_checked : entriesQuietH cert.prog mbQuietMask = true := by
  decide +kernel

private theorem mbNoWorldMask_checked : entriesNoWorldWrite cert.prog mbQuietMask = true := by
  decide +kernel

private def quietTStoreH (mask : List Bool) : SFunc → Bool
  | .ret => true
  | .last l => l == .revert
  | .dest f => quietTStoreH mask f
  | .next op f => match op with
    | .message _ => false
    | .plain .sstore => false
    | .plain .keccak256 => false
    | _ => quietTStoreH mask f
  | .pcAt _ f => quietTStoreH mask f
  | .jump i => mask.getD i false
  | .branch f g => quietTStoreH mask f && quietTStoreH mask g
  | .branchTo f i => quietTStoreH mask f && mask.getD i false
  | .callNext i f => mask.getD i false && quietTStoreH mask f
  | .undefined => true

private def entriesQuietTStoreH (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun i => !mask.getD i false || (fs[i]?.elim false (quietTStoreH mask))

private def tstoreHelperMask : List Bool :=
  (List.range cert.prog.length).map fun i => i == 173 || i == 193

private theorem tstoreHelperMask_checked : entriesQuietTStoreH cert.prog tstoreHelperMask = true := by
  decide +kernel

private theorem entry_quietTStoreH_of_mask {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesQuietTStoreH cert.prog mask = true) (hmk : mask.getD k false = true)
    (hg : cert.prog[k]? = some g) : quietTStoreH mask g = true := by
  have hk : k < cert.prog.length := (List.getElem?_eq_some_iff.mp hg).1
  unfold entriesQuietTStoreH at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

private theorem nodeOb_at_quietTStore {O : NodeOb} {H : List Bytes} {nd : Frame.Run.Node}
    (hsst : ∀ H w, O.sstore H w) (htst : ∀ H w, O.tstore H w)
    (hcall : IsCallNode nd = false) (hfin : IsFinishNode nd = false) : O.At H nd :=
  ⟨fun _ => hsst _ _, fun _ => htst _ _, fun hc => absurd hc (by rw [hcall]; decide),
    fun hf => absurd hf (by rw [hfin]; decide)⟩

private theorem hist_of_quietTStore {mask : List Bool} {O : NodeOb} {H : List Bytes}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hent : entriesQuietTStoreH cert.prog mask = true)
    (hsst : ∀ H w, O.sstore H w) (htst : ∀ H w, O.tstore H w)
    (hs : SFunc.RunSpine cert nd f endN) (hf : quietTStoreH mask f = true)
    (hend : ∀ mid, endN = some mid → SpineHist O H mid) :
    SpineHist O H nd := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [quietTStoreH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [quietTStoreH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [quietTStoreH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf.1 hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [quietTStoreH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih (entry_quietTStoreH_of_mask hent hf.2 hg) hend)
  | @last nd l ex hop hrun hpn hex =>
    simp only [quietTStoreH, beq_iff_eq] at hf
    subst hf
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .revert) := hop
    refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hcl => ?_, fun hfin => ?_⟩, trivial⟩
    · rw [hs.1] at hc; cases hc
    · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hc; cases hc
    · obtain ⟨x, hx⟩ := isCallNode_getOp hcl
      rw [hx] at hc; cases hc
    · rw [revert_not_finish hrun hex] at hfin; cases hfin
  | @next nd nx n f' endN hAt _ hpn _ _ ih =>
    have hc : nd.start.context.code.getOp nd.start.pc = some (.next n) := hAt
    have hne_msg : ∀ m, n ≠ .message m := fun m hm => by
      subst hm; simp only [quietTStoreH] at hf; cases hf
    have hne_sst : n ≠ .plain .sstore := fun hs => by
      subst hs; simp only [quietTStoreH] at hf; cases hf
    have hne_kec : n ≠ .plain .keccak256 := fun hk => by
      subst hk; simp only [quietTStoreH] at hf; cases hf
    have hq : quietTStoreH mask f' = true := by
      unfold quietTStoreH at hf
      split at hf
      · exact absurd rfl (hne_msg _)
      · cases hf
      · cases hf
      · exact hf
    have hn : nodeHash nd = [] := by
      apply nodeHash_of_ne
      intro eq
      rw [hc] at eq
      cases eq
      exact hne_kec rfl
    have hcall : IsCallNode nd = false := by
      by_contra hcl
      obtain ⟨x, hx⟩ := isCallNode_getOp (Bool.eq_true_of_not_eq_false hcl)
      rw [hx] at hc
      cases hc
      exact hne_msg x rfl
    have hfin : IsFinishNode nd = false := by
      by_contra hfn
      obtain ⟨_, hl⟩ := isFinishNode_getOp (Bool.eq_true_of_not_eq_false hfn)
      rw [hl] at hc
      cases hc
    exact spineHist_cons hpn (nodeOb_at_quietTStore hsst htst hcall hfin)
      (by rw [hn, List.append_nil]; exact ih hq hend)
  | pcAt hAt _ hpn _ _ _ ih =>
    exact spineHist_cons_quiet hpn
      (by rw [show _ = _ from hAt]; rfl) (ih hf hend)
  | dest hop hpn _ _ ih =>
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [quietTStoreH] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih (entry_quietTStoreH_of_mask hent hf hg) hend)
  | ret _ hop hpn _ =>
    exact spineHist_cons_quiet hpn (quietH_jump hop) (hend _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [quietTStoreH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih (entry_quietTStoreH_of_mask hent hf.1 hg) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [quietTStoreH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih1 (entry_quietTStoreH_of_mask hent hf.1 hg) fun _ hm => by
        obtain ⟨rfl⟩ := Option.some.inj hm
        exact ih2 hf.2 hend)

private theorem spineSegH_of_quietTStore {mask : List Bool} {O : NodeOb}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {nd : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (hent : entriesQuietTStoreH cert.prog mask = true)
    (hsst : ∀ H w, O.sstore H w) (htst : ∀ H w, O.tstore H w)
    (hf : quietTStoreH mask f = true) (hs : SFunc.RunSpine cert nd f endN)
    (hq : ∀ mid, endN = some mid → Q H mid) : SpineSegH O Q H nd endN :=
  ⟨H, fun hend => hist_of_quietTStore hent hsst htst hs hf hend, hq⟩

private def tailEntries (i : Nat) : Bool := decide (i = 123 ∨ i = 124 ∨ i = 132)

private theorem tailEntries_closed : ∀ i g, tailEntries i = true → cert.prog[i]? = some g →
    clearNoMessageTree tailEntries g = true := by
  intro i g hm hg
  rw [tailEntries, decide_eq_true_iff] at hm
  have check {k : Nat} {f : SFunc} (found : cert.prog[k]? = some f)
      (good : clearNoMessageTree tailEntries f = true) (same : cert.prog[k]? = some g) := by
    obtain ⟨rfl⟩ := Option.some.inj (same.symm.trans found)
    exact good
  rcases hm with rfl | rfl | rfl
  · exact check (f := t_2fed_c123) rfl (by decide +kernel) hg
  · exact check (f := t_2ffa_c124) rfl (by decide +kernel) hg
  · exact check (f := t_03ed_c132) rfl (by decide +kernel) hg

private theorem spineHist_of_forall_mem {O : NodeOb} {H : List Bytes} {nd : Frame.Run.Node}
    (h : ∀ H' w, w ∈ Frame.Run.spine nd.run → O.At (H ++ H') w) : SpineHist O H nd := by
  unfold SpineHist
  generalize hs : Frame.Run.spine nd.run = L at h
  clear hs
  induction L generalizing H with
  | nil => trivial
  | cons m rest ih =>
    exact ⟨by simpa only [List.append_nil] using h [] m List.mem_cons_self,
      ih (fun H' w hw => by rw [List.append_assoc]; exact h _ w (List.mem_cons_of_mem _ hw))⟩

private theorem spineHist_tail_clear {caller owner cur : Address} {amount : U256}
    {extra : List Bytes → Prop} {H : List Bytes} {nd : Frame.Run.Node} {f : SFunc}
    (hownI : claimInnerPre owner ∈ H) (hownO : claimOuterPre owner cur ∈ H)
    (hdel : amount ≠ 0 → deltaPre caller cur ∈ H)
    (hex : ∀ H', extra H → extra (H ++ H'))
    (hexH : extra H)
    (hs : SFunc.RunSpine cert nd f none) (check : clearNoMessageTree tailEntries f = true) :
    SpineHist (claimMintBurnOb caller owner cur amount extra) H nd := by
  refine spineHist_of_forall_mem fun H' m hm => ?_
  have hpt := clear_spine_ops tailEntries_closed hs check (fun _ h => by cases h) m hm
  refine ⟨fun _ => trivial, fun _ => trivial, fun hc => absurd hc (by rw [hpt.1]; decide),
    fun hf => ⟨hpt.2 hf, mem_extend_list hownI, mem_extend_list hownO,
      fun hnz => mem_extend_list (hdel hnz), hex H' hexH⟩⟩

private theorem cpsH_sstore_trivial {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {key val : U256} {rest : List U256} {mem : Memory}
    (hsst : ∀ H w, O.sstore H w)
    (hs : SFunc.RunSpine cert nd (.next (.plain .sstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: val :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', _, _, _, _, _⟩ := step_sstore_world hst hrun
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = false := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    have hn : nodeHash nd = [] := nodeHash_of_ne (fun eq => by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at eq; cases eq)
    have hat : O.At H nd :=
      ⟨fun _ => hsst _ _,
       (fun ht => by
         have heq : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .tstore)) := ht
         rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at heq
         cases heq),
       (fun hcl => by
         obtain ⟨_, hx⟩ := isCallNode_getOp hcl
         rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hx
         cases hx),
       (fun hf => by
         obtain ⟨_, hl⟩ := isFinishNode_getOp hf
         rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hl
         cases hl)⟩
    refine SpineSegH.cons hpn hat ?_
    rw [hn, List.append_nil]
    exact k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)

/-! ### `c129` (`_accountDelta`) spine walk -/

private theorem c129_delta_spine {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {tok delta target retAddr : U256} {rest : List U256} {mem : Memory}
    (hsst : ∀ H w, O.sstore H w) (htst : ∀ H w, O.tstore H w)
    (htok : tok = tok.toAddress.toU256) (htarg : target = target.toAddress.toU256)
    (hs : SFunc.RunSpine cert nd t_30f0_c129 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: delta :: target :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hq : ∀ Hm mid, endN = some mid →
      ((Bytes.toU256 [0x0f]).signextend delta ≠ 0 → deltaPre target.toAddress tok.toAddress ∈ Hm) →
      (∀ x ∈ H, x ∈ Hm) → Q Hm mid) :
    SpineSegH O Q H nd endN := by
  dsimp only [t_30f0_c129] at hs
  step_clear_spine_all
  norm_stack_runp hst
  apply cpsH_branch hs hc hst hm
  · intro nd hnz hs hc hst hm
    dsimp only [t_30fd_c129] at hs
    step_clear_spine_all
    norm_stack_runp hst
    apply cpsH_keccak256 hs hc hst hm
    intro nd hs hc hst hm
    have hread : (((mem.write (Bytes.toU256 []).toNat (target.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])).toBytes).write
        (Bytes.toU256 [0x20]).toNat (tok.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])).toBytes).read
        (Bytes.toU256 []).toNat (Bytes.toU256 [0x40]).toNat).1 = deltaPre target.toAddress tok.toAddress := by
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
      have hand : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
      conv_lhs => rw [hmask, hand, hand, htarg, htok]
      exact delta_read_mem mem target.toAddress tok.toAddress
    rw [hread] at hst ⊢
    step_clear_spine_all
    apply cpsH_jump hs hc hst hm
    intro nd g hg hs hc hst hm
    have found : cert.prog[193]? = some t_3126_c193 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine spineSegH_of_quietTStore tstoreHelperMask_checked hsst htst (by decide +kernel) hs fun mid hmid => ?_
    exact hq _ mid hmid (fun _ => mem_head_last) (fun _ hx => List.mem_append_left _ hx)
  · intro nd hwz hs hc hst hm
    have hse0 : (Bytes.toU256 [0x0f]).signextend delta = 0 := U256.eqCheck_ne_zero_iff.mp hwz
    dsimp only [t_31f3_c129] at hs
    step_clear_spine_all
    apply cpsH_ret hs hst hm
    intro nx hmid _ _ _
    exact hq _ nx hmid (fun hne => absurd hse0 hne) (fun _ hx => hx)

private theorem cpsH_callNext_c129 {O : NodeOb} {H : List Bytes}
    {nd : Frame.Run.Node} {f : SFunc} {ctx : CallContext}
    {d tok delta target retAddr : U256} {rest : List U256} {mem : Memory} {ws : State}
    (hsst : ∀ H w, O.sstore H w) (htst : ∀ H w, O.tstore H w)
    (htok : tok = tok.toAddress.toU256) (htarg : target = target.toAddress.toU256)
    (hs : SFunc.RunSpine cert nd (.callNext 129 f) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: tok :: delta :: target :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hws : nd.start.state.world.state = ws)
    (hcont : ∀ Hm nx, (∀ x ∈ H, x ∈ Hm) →
      ((Bytes.toU256 [0x0f]).signextend delta ≠ 0 → deltaPre target.toAddress tok.toAddress ∈ Hm) →
      SFunc.RunSpine cert nx f none → nx.start.context = ctx →
      nx.start.state.stack = rest →
      (∀ j, 0x40 ≤ j → nx.start.state.memory.byteAt j = mem.byteAt j) →
      nx.start.state.world.state = ws →
      SpineSegH O (fun _ _ => False) Hm nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hc
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_eq (PopBurn.memory_eq pb) hm
    obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[129]? = some t_30f0_c129 from rfl))
    have hseg := c129_delta_spine (O := O) (Q := fun _ _ => False) (H := H) (endN := none) hsst htst htok htarg
      hs' hc' hst1 hm1 (fun _ _ hm => by cases hm)
    obtain ⟨_, hhist, _⟩ := hseg
    exact ⟨H, fun _ => spineHist_cons_quiet hpn (quietH_jump hop) (hhist (fun _ hm => by cases hm)),
      fun _ hm => by cases hm⟩
  | @callRet _ nx mid _ _ _ _ _ d' _ hg hop hpn pb hs1 _ hs2 =>
    have hc' := (parentNext_context hpn).trans hc
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_eq (PopBurn.memory_eq pb) hm
    have hw1 : nx.start.state.world.state = ws := (congrArg World.state (PopBurn.world_eq pb)).trans hws
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[129]? = some t_30f0_c129 from rfl))
    have run129 := hs1.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self _) (fun h => by cases h)
    rw [hc'] at run129
    obtain ⟨hst_mid, hm_mid, hws_mid⟩ := c129_delta_state_run run129 hst1 hm1 hw1
    have hseg1 := c129_delta_spine (O := O)
      (Q := fun Hm m => (∀ x ∈ H, x ∈ Hm) ∧
        ((Bytes.toU256 [0x0f]).signextend delta ≠ 0 → deltaPre target.toAddress tok.toAddress ∈ Hm))
      hsst htst htok htarg hs1 hc' hst1 hm1
      (fun Hm m hmid hdel hsub => by obtain ⟨rfl⟩ := Option.some.inj hmid; exact ⟨hsub, hdel⟩)
    obtain ⟨Hm, hhist1, hq1⟩ := hseg1
    obtain ⟨hsub, hdel⟩ := hq1 mid rfl
    obtain ⟨Hm2, hhist2, hq2⟩ := hcont Hm mid hsub hdel hs2 hmctx hst_mid hm_mid hws_mid
    exact ⟨Hm2, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (hhist1 (fun _ hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact hhist2 hend)), hq2⟩

/-! ### State-preserving spine stepper for `burn` (`c237`/`c4`) after `c129` -/

private theorem cpsHs_dest {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {st : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.dest f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) ((Burn.stack_eq hb).trans hst)
        (byteEq_eq (Burn.memory_eq hb) hm) ((congrArg World.state (Burn.world_eq hb)).trans hws))

private theorem cpsHs_push {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {bs : Bytes} {hb : bs.length ≤ 32} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {st : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 bs :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_pop {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {x : U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {rest : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .pop) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_dup {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {i : Fin 16} {v : U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hget : st[i.val]? = some v)
    (hm : nd.start.state.memory.ByteEq mem) (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hg : nd.start.state.stack[i.val]? = some v := by rwa [hst]
    obtain ⟨hst', hm', hw'⟩ := step_dup hg hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_swap {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {i : Fin 16} {x y : U256} {xs : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hget : xs[i.val]? = some y)
    (hm : nd.start.state.memory.ByteEq mem) (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hget hrun
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_unary {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_binary {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_mstore {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {i x : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hrun
    refine SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' fun j => ?_)
        ((congrArg World.state hw').trans hws))
    by_cases hlt : i.toNat ≤ j ∧ j < i.toNat + x.toBytes.length
    · rw [Memory.byteAt_write_in hlt.1 hlt.2, Memory.byteAt_write_in hlt.1 hlt.2]
    · have hdisj : j < i.toNat ∨ i.toNat + x.toBytes.length ≤ j := by omega
      rcases hdisj with h1 | h2
      · rw [Memory.byteAt_write_of_lt h1, Memory.byteAt_write_of_lt h1]; exact hm j
      · rw [Memory.byteAt_write_of_ge h2, Memory.byteAt_write_of_ge h2]; exact hm j

private theorem cpsHs_caller {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {st : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .caller) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_caller hrun
    rw [hst, hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_keccak256 {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {i sz : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world.state = ws →
      SpineSegH O Q (H ++ [(mem.read i.toNat sz.toNat).1]) nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_keccak256 hst hrun
    have hc' := (parentNext_context hpn).trans hc
    have hrd : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hm.agreeOn _ _)
    rw [hrd] at hst'
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := hop
    refine SpineSegH.cons hpn (O.at_of_free H (by rw [hop']; rfl)) ?_
    rw [nodeHash_keccak hop' hst, hrd]
    exact k _ hs' hc' hst' (fun j => (hm' j).trans (hm j)) ((congrArg World.state hw').trans hws)

private theorem cpsHs_sload {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {skey : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = claimStoredState ctx ws skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world.state = ws →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_sload hst hrun
    have hval : (nd.start.state.world.state.get nd.start.context.recipient).storage.get skey =
        claimStoredState ctx ws skey := by
      unfold claimStoredState
      rw [hc, hws]
    rw [hval] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_branch {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {nd : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {d w : U256} {rest : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.branch f g) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    have hrest := (List.cons.inj (List.cons.inj hpb).2).2.symm
    have hw0 := (List.cons.inj (List.cons.inj hpb).2).1.symm
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hw0.symm hs' ((parentNext_context hpn).trans hc) hrest
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((congrArg World.state (PopBurn.world_eq pb)).trans hws))
  | succ d' w' hne hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    have hrest := (List.cons.inj (List.cons.inj hpb).2).2.symm
    have hwnz := (List.cons.inj (List.cons.inj hpb).2).1.symm
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ (hwnz ▸ hne) hs' ((parentNext_context hpn).trans hc) hrest
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((congrArg World.state (PopBurn.world_eq pb)).trans hws))

private theorem cpsHs_jump {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {jIdx : Nat} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.jump jIdx) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx g, cert.prog[jIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ _ hg hs' ((parentNext_context hpn).trans hc) (List.cons.inj hpb).2.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((congrArg World.state (PopBurn.world_eq pb)).trans hws))

private theorem cpsHs_binary_shift {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary_shift hf hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_calldataload {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {x : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldataload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldataload hst hrun
    rw [hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_calldatasize {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {st : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldatasize) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem → nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldatasize hrun
    rw [hst, hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_callvalue {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {st : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .callvalue) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_callvalue hrun
    rw [hst, hc] at hst'
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_tload {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {tkey : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .tload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tkey :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (k : ∀ nx tval, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = tval :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_tload hst hrun
    exact SpineSegH.step_quiet (quiet_op_next hop rfl) hpn
      (k _ _ hs' ((parentNext_context hpn).trans hc) hst' (byteEq_eq hm' hm)
        ((congrArg World.state hw').trans hws))

private theorem cpsHs_callNext {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {mask : List Bool} {kIdx : Nat} {Qk : Frame.Run.Node → Frame.Run.Node → Prop}
    {d : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {ws : State}
    (hent : entriesQuietH cert.prog mask = true) (hnow : entriesNoWorldWrite cert.prog mask = true)
    (hmk : mask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (hcallee : ∀ nx g mid, cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      Qk nx mid)
    (hcont : ∀ nx mid e, cert.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → mid.start.state.world.state = ws → Qk nx mid →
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
    have hw1 : _ := (congrArg World.state (PopBurn.world_eq pb)).trans hws
    have hwMid := (congrArg World.state (hs1.world_eq_of_entry hnow hmk hg)).trans hw1
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨Hm, h1, h2⟩ :=
      hcont _ mid e he hc' hst1 hm1 hstk' hmctx hwMid (hcallee _ _ _ hg hs1 hc' hst1 hm1) hs2
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs1.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun m hm => by
        cases hm; exact h1 hend), h2⟩

private theorem cpsHs_branchTo {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {nd : Frame.Run.Node} {f : SFunc} {jIdx : Nat} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {d w : U256} {rest : List U256} {mem : Memory} {ws : State}
    (hs : SFunc.RunSpine cert nd (.branchTo f jIdx) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN)
    (knz : ∀ nx g, w ≠ 0 → cert.prog[jIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hwz, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hwz hs' ((parentNext_context hpn).trans hc) hst'.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((congrArg World.state (PopBurn.world_eq pb)).trans hws))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' ((parentNext_context hpn).trans hc) hst'.symm
        (byteEq_eq (PopBurn.memory_eq pb) hm) ((congrArg World.state (PopBurn.world_eq pb)).trans hws))

syntax "step_state_spine" : tactic
open Lean in
macro_rules
  | `(tactic| step_state_spine) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hws := mkIdent `hws
    let node := mkIdent `nd
    `(tactic| first
      | (apply cpsHs_dest $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_push $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_pop $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_dup $hs $hc $hst rfl $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_swap $hs $hc $hst rfl $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_unary rfl rfl $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_binary rfl rfl $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_binary_shift rfl rfl $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_mstore $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_calldataload $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_calldatasize $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_caller $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws)
      | (apply cpsHs_callvalue $hs $hc $hst $hm $hws; intro $node $hs $hc $hst $hm $hws))

macro "step_state_spine_all" : tactic => `(tactic| repeat step_state_spine)

private theorem selectorRoute_spineS {sel : U256} {tree : SFunc} {index : Nat}
    (route : SelectorRoute sel tree index) {nd : Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {ws : State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd tree none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (body : ∀ nx g, cert.prog[index]? = some g → SFunc.RunSpine cert nx g none →
      nx.start.context = ctx → nx.start.state.stack = [sel] → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = ws → SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  induction route generalizing nd with
  | hit eq =>
    step_state_spine_all
    rw [← eq] at hst
    apply cpsHs_branchTo hs hc hst hm hws
    · intro _ hz _ _ _ _ _
      exact (U256.eqCheck_eq_zero_iff.mp hz rfl).elim
    · intro nx g _ found run ctx stack mem hws
      exact body nx g found run ctx stack mem hws
  | miss ne remaining ih =>
    step_state_spine_all
    apply cpsHs_branchTo hs hc hst hm hws
    · intro nx _ run ctx stack mem hws
      exact ih run ctx stack mem hws body
    · intro _ _ hne _ _ _ _ _ _
      exact (ne (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

private theorem manager_dispatch_spineS {sel : U256} {fuel index : Nat}
    {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {ws : State}
    {O : NodeOb} {H : List Bytes}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (first : sel ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (lookup : (findSelector sel fuel c0_dispatch_head).map Subtype.val = some index)
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws)
    (body : ∀ nx g, cert.prog[index]? = some g → SFunc.RunSpine cert nx g none →
      nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes) →
      nx.start.state.world.state = ws →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  obtain ⟨route⟩ : Nonempty (SelectorRoute sel c0_dispatch_head index) := by
    cases hit : findSelector sel fuel c0_dispatch_head with
    | none => rw [hit] at lookup; cases lookup
    | some r =>
      have eq : r.val = index := Option.some.inj (by simpa only [hit, Option.map_some] using lookup)
      exact ⟨eq ▸ r.property⟩
  dsimp only [t_0000_c0] at hs
  step_state_spine_all
  apply cpsHs_branch hs hc hst hm hws
  · intro nd _ hs hc hst hm _
    dsimp only [t_000f_c0] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm hws
    dsimp only [t_0012_c0] at hs
    step_state_spine_all
    norm_stack_runp hst
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsHs_branch hs hc hst hm hws
    · intro nd _ hs hc hst hm hws
      dsimp only [t_0023_c0] at hs
      apply cpsHs_pop hs hc hst hm hws
      intro nd hs hc hst hm hws
      have hm' : nd.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes) := by
        intro j
        rw [hm j, show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]
      exact selectorRoute_spineS route hs hc hst hm' hws body
    · intro _ hne _ _ _ _ _
      exact (first (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

macro "step_state_spine_all" : tactic => `(tactic| repeat step_state_spine)

/-! ### `mint` (`0x156e29f6`, `t_29d5_c211`) spine walk -/

private theorem c211_mint_spine {nd : Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_29d5_c211 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = rest) (hm : nd.start.state.memory.ByteEq mem) :
    let owner := (calldataWord ctx.calldata 4).toAddress
    let cur := (calldataWord ctx.calldata 0x24 &&& mask160).toAddress
    let amount := calldataWord ctx.calldata 0x44
    SpineSegH (claimMintBurnOb ctx.caller owner cur amount) (fun _ _ => False) H nd none := by
  dsimp only [t_29d5_c211] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_29db_c211] at hs
    step_clear_spine_all
    refine cpsH_callNext mbQuietMask_checked (by decide +kernel) hs hc hst hm
      (Qk := fun _ mid =>
        calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 ∧
        mid.start.state.stack = calldataWord ctx.calldata 0x44 :: calldataWord ctx.calldata 0x24 ::
          calldataWord ctx.calldata 4 :: rest ∧
        mid.start.state.memory.ByteEq mem) ?_ ?_
    · intro nx g mid hg hs1 hc1 hst1 hm1
      obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[122]? = some t_2d85_c122 from rfl))
      have run122 := hs1.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self _) (fun h => by cases h)
      rw [hc1] at run122
      obtain ⟨clean, hst', hm', _⟩ := c122_claim_decode run122 hst1 hm1 rfl
      exact ⟨clean, hst', hm'⟩
    · intro _ nd _ _ _ _ _ _ hc ⟨hown, hst, hm⟩ hs
      have hown' : calldataWord ctx.calldata 4 = (calldataWord ctx.calldata 4).toAddress.toU256 :=
        hown.trans (mask160_and_toAddress_toU256 _)
      dsimp only [t_29e3_c211] at hs
      step_clear_spine_all
      apply cpsH_tload hs hc hst hm
      intro nd _ hs hc hst hm
      step_clear_spine_all
      apply cpsH_branch hs hc hst hm
      · intro nd _ hs hc hst hm
        dsimp only [t_2a0c_c211] at hs
        step_clear_spine_all
        norm_stack_runp hst
        have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
        have hand : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
        rw [hmask, hand] at hst
        refine cpsH_callNext mbQuietMask_checked (by decide +kernel) hs hc hst hm
          (Qk := fun _ mid =>
            (calldataWord ctx.calldata 0x44).toNat < 2 ^ 127 ∧
            mid.start.state.stack = U256.signextend 15 (calldataWord ctx.calldata 0x44) ::
              Bytes.toU256 [42, 98] :: calldataWord ctx.calldata 4 :: mask160 ::
              Bytes.toU256 [3, 237] ::
              Bytes.toU256 [0x1b, 0x3d, 0x7e, 0xdb, 0x2e, 0x9c, 0x0b, 0x0e, 0x7c, 0x52, 0x5b, 0x20,
                0xaa, 0xae, 0xf0, 0xf5, 0x94, 0x0d, 0x2e, 0xd7, 0x16, 0x63, 0xc7, 0xd3, 0x92, 0x66,
                0xec, 0xaf, 0xac, 0x72, 0x88, 0x59] ::
              Bytes.toU256 [] :: calldataWord ctx.calldata 0x44 ::
              (calldataWord ctx.calldata 0x24 &&& mask160) :: rest ∧
            mid.start.state.memory.ByteEq mem) ?_ ?_
        · intro nx g mid hg hs1 hc1 hst1 hm1
          obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[128]? = some t_30aa_c128 from rfl))
          have run128 := hs1.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self _) (fun h => by cases h)
          rw [hc1] at run128
          obtain ⟨fits, hst', hm', _⟩ := c128_spec run128 hst1 hm1 rfl
          exact ⟨fits, hst', hm'⟩
        · intro _ nd _ _ _ _ _ _ hc ⟨fits, hst, hm⟩ hs
          dsimp only [t_2a55_c211] at hs
          step_clear_spine_all
          have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
          have h0_eq : Bytes.toU256 [] = (0 : U256) := rfl
          rw [clear_amount_signextend fits, h0_eq, h0f, clear_neg_signextend fits] at hst
          have hcaller : ctx.caller.toU256 = ctx.caller.toU256.toAddress.toU256 := by
            rw [toAddress_toU256]
          have hcur_addr : calldataWord ctx.calldata 0x24 &&& mask160 =
              (calldataWord ctx.calldata 0x24 &&& mask160).toAddress.toU256 := by
            rw [mask160_and_toAddress_toU256, toAddress_toU256]
          refine cpsH_callNext_c129 (fun _ _ => trivial) (fun _ _ => trivial) hcur_addr hcaller
            hs hc hst hm rfl fun Hm nd _ hdel hs hc hst _ _ => ?_
          have hm : nd.start.state.memory.ByteEq nd.start.state.memory := Memory.ByteEq.refl _
          dsimp only [t_2a62_c211] at hs
          step_clear_spine_all
          norm_stack_runp hst
          have hown_and : (calldataWord ctx.calldata 4).and mask160 =
              (calldataWord ctx.calldata 4).toAddress.toU256 :=
            mask160_and_toAddress_toU256 (calldataWord ctx.calldata 4)
          have h4 : (Bytes.toU256 [4]).toNat = 4 := rfl
          rw [hown_and] at hst
          apply cpsH_keccak256 hs hc hst hm
          intro nd hs hc hst hm
          simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize, permission_map_preimage, h4] at hst ⊢
          step_clear_spine_all
          apply cpsH_keccak256 hs hc hst hm
          intro nd hs hc hst hm
          simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize, permission_map_preimage] at hst ⊢
          have hownI : claimInnerPre (calldataWord ctx.calldata 4).toAddress ∈
              Hm ++ [mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4] ++
                [mapPre (calldataWord ctx.calldata 0x24 &&& mask160).toBytes
                  (keccakBytes (mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4)).toNat] := by
            refine mem_extend_list ?_
            exact mem_head_last
          have hownO : claimOuterPre (calldataWord ctx.calldata 4).toAddress
              (calldataWord ctx.calldata 0x24 &&& mask160).toAddress ∈
              Hm ++ [mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4] ++
                [mapPre (calldataWord ctx.calldata 0x24 &&& mask160).toBytes
                  (keccakBytes (mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4)).toNat] := by
            have heq : mapPre (calldataWord ctx.calldata 0x24 &&& mask160).toBytes
                (keccakBytes (mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4)).toNat =
                claimOuterPre (calldataWord ctx.calldata 4).toAddress
                  (calldataWord ctx.calldata 0x24 &&& mask160).toAddress := by
              conv_lhs => rw [hcur_addr]
              rw [← claimWordPre_currency]
              unfold claimWordPre
              rfl
            rw [← heq]
            exact mem_head_last
          have hdel' : calldataWord ctx.calldata 0x44 ≠ 0 →
              deltaPre ctx.caller (calldataWord ctx.calldata 0x24 &&& mask160).toAddress ∈
                Hm ++ [mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4] ++
                  [mapPre (calldataWord ctx.calldata 0x24 &&& mask160).toBytes
                    (keccakBytes (mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4)).toNat] := by
            intro hanz
            refine mem_extend_list (mem_extend_list ?_)
            have hne' : (Bytes.toU256 [0x0f]).signextend (0 - calldataWord ctx.calldata 0x44) ≠ 0 := by
              rw [h0f, clear_neg_signextend fits]
              intro hz
              apply hanz
              exact (u256_sub_eq_zero_iff_eq.mp hz).symm
            have := hdel hne'
            rwa [toAddress_toU256] at this
          exact ⟨Hm ++ [mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4] ++
              [mapPre (calldataWord ctx.calldata 0x24 &&& mask160).toBytes
                (keccakBytes (mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 4)).toNat],
            fun _ => spineHist_tail_clear hownI hownO hdel' (fun _ h => h) trivial hs (by decide +kernel),
            fun _ hm => by cases hm⟩
      · intro nd _ hs hc hst hm
        dsimp only [t_04d7_c211] at hs
        step_clear_spine_all
        exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm
    dsimp only [t_0330_c211] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

/-- Top-level spine invariant for a stopping deployed `mint` frame (`0x156e29f6`). -/
theorem mint_frame_spine {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (hlen : 4 ≤ F.start.context.calldata.length ∧ F.start.context.calldata.length < 2 ^ 128)
    (selector : calldataSelector F.start.context.calldata = 0x156e29f6) :
    let ctx := F.start.context
    let owner := (calldataWord ctx.calldata 4).toAddress
    let cur := (calldataWord ctx.calldata 0x24 &&& mask160).toAddress
    let amount := calldataWord ctx.calldata 0x44
    SpineHist (claimMintBurnOb ctx.caller owner cur amount) [] F := by
  have word := calldataWord_shr_of_selector selector (by decide : 0x156e29f6 < 2 ^ 32)
  have route : (findSelector (Nat.toU256 0x156e29f6) 32 c0_dispatch_head).map Subtype.val = some 211 := by
    decide +kernel
  rcases F with ⟨r, exit, run⟩
  dsimp only at exitEq
  subst exit
  obtain ⟨f, found, hspine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  obtain ⟨_, hhist, _⟩ := manager_dispatch_spine (H := []) word (by decide) route hspine rfl
    entered.stack hm fun nx g hg hs hc hst hm => by
      obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[211]? = some t_29d5_c211 from rfl))
      exact c211_mint_spine (H := []) hs hc hst hm
  exact hhist (fun _ h => by cases h)

/-! ### `burn` (`0xf5298aca`, `t_0334_c237`) spine walk -/

private theorem burn_c5_spine {ctx : CallContext} {ws : State} {owner cur : Address} {amount : U256}
    {nd : Frame.Run.Node} {topic ownerW curW : U256} {rest : List U256} {mem : Memory} {H : List Bytes}
    (hown : ownerW = owner.toU256) (hcur : curW = cur.toU256)
    (hdel : amount ≠ 0 → deltaPre ctx.caller cur ∈ H)
    (hex : ∀ {L : List Bytes} H', burnExtra ctx ws owner cur L → burnExtra ctx ws owner cur (L ++ H'))
    (hexH : burnExtra ctx ws owner cur H)
    (hs : SFunc.RunSpine cert nd t_03cc_c5 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = amount :: (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) :: curW :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (claimMintBurnOb ctx.caller owner cur amount (burnExtra ctx ws owner cur))
      (fun _ _ => False) H nd none := by
  dsimp only [t_03cc_c5] at hs
  step_clear_spine_all
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize, permission_map_preimage] at hst ⊢
  step_clear_spine_all
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize, permission_map_preimage] at hst ⊢
  have hownI : claimInnerPre owner ∈
      H ++ [mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat] ++
        [mapPre curW.toBytes (keccakBytes (mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat)).toNat] := by
    refine mem_extend_list ?_
    rw [hown]
    exact mem_head_last
  have hownO : claimOuterPre owner cur ∈
      H ++ [mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat] ++
        [mapPre curW.toBytes (keccakBytes (mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat)).toNat] := by
    have heq : mapPre curW.toBytes (keccakBytes (mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat)).toNat =
        claimOuterPre owner cur := by
      rw [← claimWordPre_currency]
      unfold claimWordPre
      rw [hcur, hown]
      rfl
    rw [← heq]
    exact mem_head_last
  have hexH' := hex [mapPre curW.toBytes (keccakBytes (mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat)).toNat]
    (hex [mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat] hexH)
  exact ⟨H ++ [mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat] ++
      [mapPre curW.toBytes (keccakBytes (mapPre ownerW.toBytes (Bytes.toU256 [4]).toNat)).toNat],
    fun _ => spineHist_tail_clear hownI hownO
      (fun hnz => mem_extend_list (mem_extend_list (hdel hnz)))
      (fun H' => hex H') hexH' hs (by decide +kernel),
    fun _ hm => by cases hm⟩

private theorem burn_c6_c5_spine {ctx : CallContext} {ws : State} {owner cur : Address} {amount : U256}
    {nd : Frame.Run.Node} {x0 x1 topic ownerW curW : U256} {rest : List U256} {mem : Memory} {H : List Bytes}
    (hown : ownerW = owner.toU256) (hcur : curW = cur.toU256)
    (hdel : amount ≠ 0 → deltaPre ctx.caller cur ∈ H)
    (hex : ∀ {L : List Bytes} H', burnExtra ctx ws owner cur L → burnExtra ctx ws owner cur (L ++ H'))
    (hexH : burnExtra ctx ws owner cur H)
    (hs : SFunc.RunSpine cert nd t_0452_c6 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: amount :: (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) :: curW :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (claimMintBurnOb ctx.caller owner cur amount (burnExtra ctx ws owner cur))
      (fun _ _ => False) H nd none := by
  dsimp only [t_0452_c6] at hs
  step_clear_spine_all
  apply cpsH_jump hs hc hst hm
  intro nd g hg hs hc hst hm
  obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[5]? = some t_03cc_c5 from rfl))
  exact burn_c5_spine hown hcur hdel @hex hexH hs hc hst hm

private theorem burn_c4_spine {ctx : CallContext} {ws : State} {owner cur : Address} {amount : U256}
    {nd : Frame.Run.Node} {cond topic ownerW curW : U256} {rest : List U256} {mem : Memory} {H : List Bytes}
    (hown : ownerW = owner.toU256) (hcur : curW = cur.toU256)
    (hdel : amount ≠ 0 → deltaPre ctx.caller cur ∈ H)
    (hcond : cond = 0 → ¬ (ctx.caller ≠ owner ∧
      (claimStoredState ctx ws (claimOperatorKey owner.toU256 ctx.caller.toU256) &&& 0xff) = 0))
    (hs : SFunc.RunSpine cert nd t_03c7_c4 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = cond :: amount :: (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) :: curW :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hws : nd.start.state.world.state = ws) :
    SpineSegH (claimMintBurnOb ctx.caller owner cur amount (burnExtra ctx ws owner cur))
      (fun _ _ => False) H nd none := by
  have hex_mono : ∀ {L : List Bytes} H', burnExtra ctx ws owner cur L → burnExtra ctx ws owner cur (L ++ H') :=
    fun H' hex h1 h2 h3 => (hex h1 h2 h3).mono (fun _ hx => List.mem_append_left _ hx)
  dsimp only [t_03c7_c4] at hs
  step_state_spine_all
  apply cpsHs_branch hs hc hst hm hws
  · intro nd hz hs hc hst hm _
    have hexH : burnExtra ctx ws owner cur H := fun hns hop _ => (hcond hz ⟨hns, hop⟩).elim
    exact burn_c5_spine hown hcur hdel hex_mono hexH hs hc hst hm
  · intro nd _ hs hc hst hm hws
    dsimp only [t_03f2_c4] at hs
    step_state_spine_all
    have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 := by
      change ctx.caller.toU256 &&& mask160 = ctx.caller.toU256
      exact (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
    have hown_rw : ownerW = owner.toU256 := hown
    rw [hown_rw] at hm
    apply cpsHs_keccak256 hs hc hst hm hws
    intro nd hs hc hst hm hws
    have h5 : (Bytes.toU256 [0x05]).toNat = 5 := rfl
    simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize,
      permission_map_preimage, h5] at hst ⊢
    step_state_spine_all
    apply cpsHs_keccak256 hs hc hst hm hws
    intro nd hs hc hst hm hws
    simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize,
      permission_map_preimage, permission_hash_toNat, permissionMaskWord_eq, hcaller] at hst ⊢
    have hpre1 : mapPre owner.toU256.toBytes 5 = allowanceOwnerPre owner := rfl
    rw [hpre1] at hst ⊢
    have hpre2 : mapPre ctx.caller.toU256.toBytes (hashSlot (allowanceOwnerPre owner) 0) =
        allowanceSpenderPre owner ctx.caller := rfl
    rw [hpre2] at hst ⊢
    step_state_spine_all
    apply cpsHs_keccak256 hs hc hst hm hws
    intro nd hs hc hst hm hws
    simp only [U256.toNat_zero, permissionWordIndex, permissionHashSize,
      permission_map_preimage, permission_hash_toNat] at hst ⊢
    apply cpsHs_sload hs hc hst hm hws
    intro nd hs hc hst hm hws
    step_state_spine_all
    apply cpsHs_branch hs hc hst hm hws
    · intro nd hz hs hc hst hm _
      have maxEq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = U256.max := by decide
      rw [maxEq] at hz
      have hallow_slot : keccakBytes (mapPre curW.toBytes (hashSlot (allowanceSpenderPre owner ctx.caller) 0)) =
          claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256 := by
        rw [hcur]
        unfold claimAllowKey keccakTwoWords allowanceSpenderPre allowanceOwnerPre mapPre hashSlot keccakN
          wordOf addrWord
        simp only [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]
        rfl
      rw [hallow_slot] at hz
      have hmax : claimStoredState ctx ws (claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256) = U256.max :=
        u256_sub_eq_zero_iff_eq.mp hz
      exact burn_c6_c5_spine hown hcur (fun hnz => mem_extend_list (mem_extend_list (mem_extend_list (hdel hnz))))
        hex_mono (fun _ _ hne => (hne hmax).elim) hs hc hst hm
    · intro nd _ hs hc hst hm _
      let Hallow := H ++ [allowanceOwnerPre owner] ++ [allowanceSpenderPre owner ctx.caller] ++
        [mapPre curW.toBytes (hashSlot (allowanceSpenderPre owner ctx.caller) 0)]
      have hallow_perm : ClaimPermissionSlot Hallow
          (claimAllowKey owner.toU256 ctx.caller.toU256 cur.toU256).toNat := by
        rw [claimAllowKey_toNat]
        refine .allowance owner ctx.caller cur.toU256 ?_ ?_ ?_
        · exact mem_extend_list (mem_extend_list mem_head_last)
        · exact mem_extend_list mem_head_last
        · have hpre3 : mapPre curW.toBytes (hashSlot (allowanceSpenderPre owner ctx.caller) 0) =
              mapPre cur.toU256.toBytes (hashSlot (allowanceSpenderPre owner ctx.caller) 0) := by
            rw [hcur]
          rw [← hpre3]
          exact mem_head_last
      have hexH : burnExtra ctx ws owner cur Hallow := fun _ _ _ => hallow_perm
      dsimp only [t_0459_c4] at hs
      step_clear_spine_all
      norm_stack_runp hst
      refine cpsH_callNext mbQuietMask_checked (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => ∃ val : U256, mid.start.state.stack = val :: amount ::
          (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) :: curW :: rest ∧
          mid.start.state.memory.ByteEq mem) ?_ ?_
      · intro nx g mid hg hs1 hc1 hst1 hm1
        obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[123]? = some t_2fed_c123 from rfl))
        have run123 := hs1.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self _) (fun h => by cases h)
        rw [hc1] at run123
        obtain ⟨_, hst', hm', _⟩ := c123_spec run123 hst1 hm1 rfl
        exact ⟨_, hst', hm'⟩
      · intro _ nd _ _ _ _ _ _ hc ⟨val, hst, hm⟩ hs
        dsimp only [t_0462_c4] at hs
        step_clear_spine_all
        apply cpsH_keccak256 hs hc hst hm
        intro nd hs hc hst hm
        step_clear_spine_all
        apply cpsH_keccak256 hs hc hst hm
        intro nd hs hc hst hm
        step_clear_spine_all
        apply cpsH_keccak256 hs hc hst hm
        intro nd hs hc hst hm
        apply cpsH_sstore_trivial (fun _ _ => trivial) hs hc hst hm
        intro nd hs hc hst hm
        step_clear_spine_all
        apply cpsH_jump hs hc hst hm
        intro nd g hg hs hc hst hm
        obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[6]? = some t_0452_c6 from rfl))
        exact burn_c6_c5_spine hown hcur
          (fun hnz => mem_extend_list (mem_extend_list (mem_extend_list
            (mem_extend_list (mem_extend_list (mem_extend_list (hdel hnz)))))))
          hex_mono (hex_mono _ (hex_mono _ (hex_mono _ hexH))) hs hc hst hm

private theorem c237_burn_spine {nd : Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    {mem : Memory} {ws : State} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0334_c237 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = rest) (hm : nd.start.state.memory.ByteEq mem)
    (hws : nd.start.state.world.state = ws) :
    let owner := (calldataWord ctx.calldata 4).toAddress
    let cur := (calldataWord ctx.calldata 0x24 &&& mask160).toAddress
    let amount := calldataWord ctx.calldata 0x44
    SpineSegH (claimMintBurnOb ctx.caller owner cur amount (burnExtra ctx ws owner cur))
      (fun _ _ => False) H nd none := by
  dsimp only [t_0334_c237] at hs
  step_state_spine_all
  apply cpsHs_branch hs hc hst hm hws
  · intro nd _ hs hc hst hm hws
    dsimp only [t_033a_c237] at hs
    step_state_spine_all
    refine cpsHs_callNext mbQuietMask_checked mbNoWorldMask_checked (by decide +kernel) hs hc hst hm hws
      (Qk := fun _ mid =>
        calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 ∧
        mid.start.state.stack = calldataWord ctx.calldata 0x44 :: calldataWord ctx.calldata 0x24 ::
          calldataWord ctx.calldata 4 :: rest ∧
        mid.start.state.memory.ByteEq mem) ?_ ?_
    · intro nx g mid hg hs1 hc1 hst1 hm1
      obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[122]? = some t_2d85_c122 from rfl))
      have run122 := hs1.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self _) (fun h => by cases h)
      rw [hc1] at run122
      obtain ⟨clean, hst', hm', _⟩ := c122_claim_decode run122 hst1 hm1 rfl
      exact ⟨clean, hst', hm'⟩
    · intro _ nd _ _ _ _ _ _ hc hws ⟨hown, hst, hm⟩ hs
      have hown' : calldataWord ctx.calldata 4 = (calldataWord ctx.calldata 4).toAddress.toU256 :=
        hown.trans (mask160_and_toAddress_toU256 _)
      dsimp only [t_0342_c237] at hs
      step_state_spine_all
      apply cpsHs_tload hs hc hst hm hws
      intro nd _ hs hc hst hm hws
      step_state_spine_all
      apply cpsHs_branch hs hc hst hm hws
      · intro nd _ hs hc hst hm hws
        dsimp only [t_036a_c237] at hs
        step_state_spine_all
        norm_stack_runp hst
        have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
        have hand : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
        rw [hmask, hand] at hst
        refine cpsHs_callNext mbQuietMask_checked mbNoWorldMask_checked (by decide +kernel) hs hc hst hm hws
          (Qk := fun _ mid =>
            (calldataWord ctx.calldata 0x44).toNat < 2 ^ 127 ∧
            mid.start.state.stack = U256.signextend 15 (calldataWord ctx.calldata 0x44) ::
              Bytes.toU256 [3, 187] :: calldataWord ctx.calldata 4 :: mask160 ::
              Bytes.toU256 [3, 237] ::
              Bytes.toU256 [0x1b, 0x3d, 0x7e, 0xdb, 0x2e, 0x9c, 0x0b, 0x0e, 0x7c, 0x52, 0x5b, 0x20,
                0xaa, 0xae, 0xf0, 0xf5, 0x94, 0x0d, 0x2e, 0xd7, 0x16, 0x63, 0xc7, 0xd3, 0x92, 0x66,
                0xec, 0xaf, 0xac, 0x72, 0x88, 0x59] ::
              calldataWord ctx.calldata 0x44 :: Bytes.toU256 [] ::
              (calldataWord ctx.calldata 0x24 &&& mask160) :: rest ∧
            mid.start.state.memory.ByteEq mem) ?_ ?_
        · intro nx g mid hg hs1 hc1 hst1 hm1
          obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[128]? = some t_30aa_c128 from rfl))
          have run128 := hs1.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self _) (fun h => by cases h)
          rw [hc1] at run128
          obtain ⟨fits, hst', hm', _⟩ := c128_spec run128 hst1 hm1 rfl
          exact ⟨fits, hst', hm'⟩
        · intro _ nd _ _ _ _ _ _ hc hws ⟨fits, hst, hm⟩ hs
          dsimp only [t_03b3_c237] at hs
          step_state_spine_all
          rw [clear_amount_signextend fits] at hst
          have hcaller : ctx.caller.toU256 = ctx.caller.toU256.toAddress.toU256 := by
            rw [toAddress_toU256]
          have hcur_addr : calldataWord ctx.calldata 0x24 &&& mask160 =
              (calldataWord ctx.calldata 0x24 &&& mask160).toAddress.toU256 := by
            rw [mask160_and_toAddress_toU256, toAddress_toU256]
          refine cpsH_callNext_c129 (fun _ _ => trivial) (fun _ _ => trivial) hcur_addr hcaller
            hs hc hst hm hws fun Hm nd _ hdel hs hc hst _ hws => ?_
          have hm : nd.start.state.memory.ByteEq nd.start.state.memory := Memory.ByteEq.refl _
          have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
          have hdel' : calldataWord ctx.calldata 0x44 ≠ 0 →
              deltaPre ctx.caller (calldataWord ctx.calldata 0x24 &&& mask160).toAddress ∈ Hm := by
            intro hanz
            have hne' : (Bytes.toU256 [0x0f]).signextend (calldataWord ctx.calldata 0x44) ≠ 0 := by
              rw [h0f, clear_amount_signextend fits]
              exact hanz
            have := hdel hne'
            rwa [toAddress_toU256] at this
          dsimp only [t_03bb_c237] at hs
          step_state_spine_all
          norm_stack_runp hst
          have hown_and : (calldataWord ctx.calldata 4).and mask160 = calldataWord ctx.calldata 4 :=
            hown.symm
          have h3ed : Bytes.toU256 [0x03, 0xed] = Nat.toU256 0x3ed := rfl
          have h0_eq : Bytes.toU256 [] = (0 : U256) := rfl
          rw [hown_and, h3ed, h0_eq] at hst
          apply cpsHs_branch hs hc hst hm hws
          · intro nd hz hs hc hst hm hws
            refine burn_c4_spine hown' hcur_addr hdel' ?_ hs hc hst hm hws
            intro _ ⟨hns, _⟩
            apply hns
            have heq := U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz)
            rw [hown'] at heq
            have ha := congrArg U256.toAddress heq
            rw [toAddress_toU256, toAddress_toU256] at ha
            exact ha.symm
          · intro nd _ hs hc hst hm hws
            dsimp only [t_04a0_c237] at hs
            step_state_spine_all
            have hcaller_and : ctx.caller.toU256.and mask160 = ctx.caller.toU256 := by
              change ctx.caller.toU256 &&& mask160 = ctx.caller.toU256
              exact (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
            have h3 : Bytes.toU256 [0x03] = (3 : U256) := by decide
            rw [h3, claim_read_two_zero, hcaller_and, claim_read_two_zero] at hst
            apply cpsHs_keccak256 hs hc hst hm hws
            intro nd hs hc hst hm hws
            simp only [U256.toNat_zero, permissionZeroIndex, permissionWordIndex, permissionHashSize,
              permission_map_preimage] at hst ⊢
            step_state_spine_all
            apply cpsHs_keccak256 hs hc hst hm hws
            intro nd hs hc hst hm hws
            simp only [U256.toNat_zero, permissionZeroIndex, permissionWordIndex, permissionHashSize,
              permission_map_preimage] at hst ⊢
            apply cpsHs_sload hs hc hst hm hws
            intro nd hs hc hst hm hws
            step_state_spine_all
            apply cpsHs_jump hs hc hst hm hws
            intro nd g hg hs hc hst hm hws
            obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[4]? = some t_03c7_c4 from rfl))
            refine burn_c4_spine hown' hcur_addr
              (fun hnz' => mem_extend_list (mem_extend_list (hdel' hnz'))) ?_ hs hc hst hm hws
            intro hz ⟨_, hop⟩
            have hff : Bytes.toU256 [0xff] = (0xff : U256) := by decide
            have h3' : (Bytes.toU256 [0x03]).toNat = 3 := rfl
            rw [hff, hown', h3'] at hz
            have hop_eq : claimStoredState ctx ws
                (keccakBytes (mapPre ctx.caller.toU256.toBytes
                  (keccakBytes (mapPre (calldataWord ctx.calldata 4).toAddress.toU256.toBytes 3)).toNat)) =
                claimStoredState ctx ws
                  (claimOperatorKey (calldataWord ctx.calldata 4).toAddress.toU256 ctx.caller.toU256) := by
              unfold claimOperatorKey
              rfl
            rw [hop_eq] at hz
            exact U256.eqCheck_eq_zero_iff.mp hz hop
      · intro nd _ hs hc hst hm _
        dsimp only [t_04d7_c237] at hs
        step_clear_spine_all
        exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm _
    dsimp only [t_0330_c237] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

/-- Top-level spine invariant for a stopping deployed `burn` frame (`0xf5298aca`). -/
theorem burn_frame_spine {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (hlen : 4 ≤ F.start.context.calldata.length ∧ F.start.context.calldata.length < 2 ^ 128)
    (selector : calldataSelector F.start.context.calldata = 0xf5298aca) :
    let ctx := F.start.context
    let owner := (calldataWord ctx.calldata 4).toAddress
    let cur := (calldataWord ctx.calldata 0x24 &&& mask160).toAddress
    let amount := calldataWord ctx.calldata 0x44
    SpineHist (claimMintBurnOb ctx.caller owner cur amount
      (burnExtra ctx (nodeWorldN F).state owner cur)) [] F := by
  have word := calldataWord_shr_of_selector selector (by decide : 0xf5298aca < 2 ^ 32)
  have route : (findSelector (Nat.toU256 0xf5298aca) 32 c0_dispatch_head).map Subtype.val = some 237 := by
    decide +kernel
  rcases F with ⟨r, exit, run⟩
  dsimp only at exitEq
  subst exit
  obtain ⟨f, found, hspine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  obtain ⟨_, hhist, _⟩ := manager_dispatch_spineS (H := []) word (by decide) route hspine rfl
    entered.stack hm rfl fun nx g hg hs hc hst hm hws => by
      obtain ⟨rfl⟩ := Option.some.inj (hg.symm.trans (show cert.prog[237]? = some t_0334_c237 from rfl))
      exact c237_burn_spine (H := []) hs hc hst hm hws
  exact hhist (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.DonateBeforePacket
import Blanc.Lift.UniswapV4.PoolManager.DonateBodyGrowth
import Blanc.Lift.UniswapV4.PoolManager.ClearDelta
import Blanc.Lift.UniswapV4.PoolManager.HookBoundarySlice
import Blanc.Lift.UniswapV4.PoolManager.ClearSpine
import Blanc.Chain.DoneCallFacts
import Blanc.Uniswap.V4.Proof.SolvencyInterface
import Blanc.Uniswap.V4.Exec.Hook

/-!
# Certified spine and segment execution for `PoolManager.donate`

Connects outer dispatch (`c0`), `donate` entry (`c213`), optional `beforeDonate` (`c137`/`c138`/`c139`),
the checked donation body (`donate_body_checked_delta`), `c157` (`_accountPoolBalanceDelta`), and
optional `afterDonate` (`t_28a5_c39` + `c137`/`c138`/`c139`) to `t_288d_c40` (`RETURN`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain Blanc.V4.Proof

/-! ### 1. Checked transient balance-delta updates (`c173`, `c193`, `c129`, `c157`) -/

private theorem u256_toInt_add_of_bounds {a b : U256}
    (hge : -2 ^ 255 ≤ a.toInt + b.toInt) (hlt : a.toInt + b.toInt < 2 ^ 255) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [WordBits.U256.toInt_add]
  exact bmod_eq_self (k := 256) (by decide) hge hlt

private theorem donate_u256_zero_add (x : U256) : (0 : U256) + x = x := by
  rw [U256.add_comm, U256.add_zero]

private theorem donate_u256_sub_one_add (x : U256) : (0 - (1 : U256)) + x = x - 1 := by
  apply U256.toInt_inj
  rw [WordBits.U256.toInt_add, WordBits.U256.toInt_sub, WordBits.U256.toInt_sub]
  have h1 : ((0 : U256).toInt - (1 : U256).toInt) = -1 := by decide
  have h1_bmod : ((-1 : Int).bmod (2 ^ 256)) = -1 :=
    bmod_eq_self (k := 256) (by decide) (by decide) (by decide)
  have h : (-1 + x.toInt) = (x.toInt - (1 : U256).toInt) := by
    change -1 + x.toInt = x.toInt - 1
    omega
  rw [h1, h1_bmod, h]

private theorem donate_u256_add_sub_cancel (x y : U256) : x + y - y = x := by
  apply U256.toInt_inj
  rw [WordBits.U256.toInt_sub, WordBits.U256.toInt_add, Int.bmod_sub_bmod]
  have h : (x.toInt + y.toInt - y.toInt) = x.toInt := by omega
  rw [h]
  exact bmod_eq_self (k := 256) (by decide) (U256.le_toInt x) (U256.toInt_lt x)

private theorem donate_sltCheck_eq (x y : U256) :
    x.sltCheck y = if x.toInt < y.toInt then 1 else 0 := by
  unfold U256.sltCheck
  by_cases h : x.toInt < y.toInt
  · rw [ite_eq_left h, ite_eq_left (U256.signedLt_iff_toInt_lt.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hs => h (U256.signedLt_iff_toInt_lt.mp hs))]

private theorem donate_eqCheck_zero_eq (x : U256) :
    x.eqCheck 0 = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · subst h; rw [ite_eq_left rfl]; decide
  · rw [ite_eq_right h]
    exact not_not.mp (fun hne => h (U256.eqCheck_ne_zero_iff.mp hne))

private theorem donate_and_mask160_idem (x : U256) :
    (x &&& mask160) &&& mask160 = x &&& mask160 := by
  apply U256.toNat_inj
  change (U256.and (U256.and x mask160) mask160).toNat = (U256.and x mask160).toNat
  rw [U256.toNat_and, U256.toNat_and, Nat.and_assoc, Nat.and_self]

private theorem donate_deltaSlot_keccak (m : Memory) (target tok : U256) :
    (((m.write 0 (target &&& mask160).toBytes).write 0x20
        (tok &&& mask160).toBytes).read 0 0x40).1.keccak =
      deltaSlotU256 target tok := by
  rw [clear_delta_preimage]
  unfold deltaSlotU256
  rfl

/-- Effect of a single `_accountDelta` transient update (`c129`/`c193`) on `before -> after`. -/
structure DonateTStoreStep (recipient : Address) (slot delta : U256) (before after : World) : Prop where
  state : after.state = before.state
  otherAcct : ∀ a, a ≠ recipient →
    after.transientStorage.getD a .empty = before.transientStorage.getD a .empty
  slotVal : (after.transientStorage.getD recipient .empty).get slot =
    (before.transientStorage.getD recipient .empty).get slot + delta
  intAdd : ((before.transientStorage.getD recipient .empty).get slot + delta).toInt =
    ((before.transientStorage.getD recipient .empty).get slot).toInt + delta.toInt
  countVal : (after.transientStorage.getD recipient .empty).get countSlotU256 =
    (before.transientStorage.getD recipient .empty).get countSlotU256 +
      (if (before.transientStorage.getD recipient .empty).get slot + delta ≠ 0 then 1 else 0) -
      (if (before.transientStorage.getD recipient .empty).get slot ≠ 0 then 1 else 0)
  otherSlot : ∀ k, k ≠ slot → k ≠ countSlotU256 →
    (after.transientStorage.getD recipient .empty).get k =
      (before.transientStorage.getD recipient .empty).get k

private theorem donate_spine_zero_div {L : U256} (hL : L ≠ 0) : ((0 : U256) <<< 128) / L = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_div hL, U256.toNat_shiftLeft]
  exact Nat.zero_div _

private theorem donate_spine_offset_one_ne_two {base : U256} : base + 1 ≠ base + 2 := by
  intro h
  have e := congrArg U256.toNat h
  rw [toNat_add_lt, toNat_add_lt,
    show (1 : U256).toNat = 1 by decide, show (2 : U256).toNat = 2 by decide] at e
  have hb := U256.toNat_lt base
  omega

private theorem donate_spine_offset_two_ne_one {base : U256} : base + 2 ≠ base + 1 :=
  donate_spine_offset_one_ne_two.symm

private theorem donate_tstore_step_refl (recipient : Address) (sl : U256) (w : World) :
    DonateTStoreStep recipient sl 0 w w :=
  ⟨rfl, fun _ _ => rfl, (U256.add_zero _).symm,
    by rw [U256.add_zero, show (0 : U256).toInt = 0 from rfl, Int.add_zero],
    by rw [U256.add_zero]
       by_cases h : (w.transientStorage.getD recipient .empty).get sl = 0
       · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, U256.add_zero, U256.sub_zero]
       · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, donate_u256_add_sub_cancel],
    fun _ _ _ => rfl⟩

/-! ### 2. `QuietChain`, `donateOb`, and `SpineC` combinators over `SFunc.RunSpine` -/

/-- A spine node neither calls out nor finishes its frame. -/
def NoCF (w : Frame.Run.Node) : Prop := (IsCallNode w || IsFinishNode w) = false

private theorem noCF_of_op {w : Frame.Run.Node} {op : Op}
    (hop : w.start.context.code.getOp w.start.pc = some op)
    (hm : ∀ x, op ≠ .next (.message x)) (hl : ∀ l, op ≠ .halt l) : NoCF w := by
  have hcall : IsCallNode w = false := by
    cases hc : IsCallNode w
    · rfl
    · obtain ⟨x, hx⟩ := isCallNode_getOp hc
      exact False.elim (hm x (Option.some.inj (hop.symm.trans hx)))
  have hfin : IsFinishNode w = false := by
    cases hf : IsFinishNode w
    · rfl
    · obtain ⟨l, hl'⟩ := isFinishNode_getOp hf
      exact False.elim (hl l (Option.some.inj (hop.symm.trans hl')))
  simp only [NoCF, hcall, hfin, Bool.or_false]

private theorem noCF_of_jump {w : Frame.Run.Node} {j : JumpOp}
    (hop : w.start.context.code.getOp w.start.pc = some (.jump j)) : NoCF w :=
  noCF_of_op hop (fun _ h => by cases h) (fun _ h => by cases h)

private theorem noCF_of_next {w : Frame.Run.Node} {n : NextOp}
    (hop : w.start.context.code.getOp w.start.pc = some (.next n))
    (hm : ∀ x, n ≠ .message x) : NoCF w :=
  noCF_of_op hop (fun x h => hm x (by cases h; rfl)) (fun _ h => by cases h)

/-- `a` reaches `b` along `parentNext` with `NoCF` at every step strictly before `b`. -/
inductive QuietChain : Frame.Run.Node → Frame.Run.Node → Prop
  | here (a : Frame.Run.Node) : QuietChain a a
  | step {a nx b : Frame.Run.Node} :
      NoCF a → a.parentNext = some nx → QuietChain nx b → QuietChain a b

theorem QuietChain.trans {a b c : Frame.Run.Node}
    (h1 : QuietChain a b) (hb : NoCF b) (h2 : QuietChain b c) : QuietChain a c := by
  induction h1 with
  | here _ => exact h2
  | step hno hpn _ ih => exact .step hno hpn (ih hb h2)

theorem QuietChain.join {a b c : Frame.Run.Node}
    (h1 : QuietChain a b) (h2 : QuietChain b c) : QuietChain a c := by
  cases h2 with
  | here _ => exact h1
  | step hno hpn hrest => exact h1.trans hno (.step hno hpn hrest)

theorem QuietChain.step_last {a b c : Frame.Run.Node}
    (h1 : QuietChain a b) (hb : NoCF b) (hpn : b.parentNext = some c) : QuietChain a c :=
  h1.trans hb (.step hb hpn (.here c))

theorem QuietChain.mem {a b : Frame.Run.Node} (h : QuietChain a b) : b ∈ Frame.Run.spine a.run := by
  induction h with
  | here a => exact spine_self_mem a
  | step _ hpn _ ih =>
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ ih

private theorem mem_spine_antisymm {a b : Frame.Run.Node}
    (ha : a ∈ Frame.Run.spine b.run) (hb : b ∈ Frame.Run.spine a.run) : a = b := by
  obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hb
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem ha
  have hlen1 := Blanc.Chain.spine_drop_length a.run (by rw [List.getElem?_eq_getElem hi, hid])
  have hlen2 := Blanc.Chain.spine_drop_length b.run (by rw [List.getElem?_eq_getElem hj, hjd])
  have hi0 : i = 0 := by omega
  subst hi0
  have hhead : (Frame.Run.spine a.run).head? = some a := by
    cases hpn : a.parentNext with
    | none => rw [spine_of_parentNext_none hpn]; rfl
    | some nx => rw [spine_of_parentNext_some hpn]; rfl
  rw [List.head?_eq_getElem?] at hhead
  have hhead' : (Frame.Run.spine a.run)[0]? = some b := by
    rw [List.getElem?_eq_getElem hi, hid]
  exact Option.some.inj (hhead.symm.trans hhead')

private theorem QuietChain.noCF_before {n m : Frame.Run.Node} (hc : QuietChain n m) :
    ∀ x ∈ Frame.Run.spine n.run, m ∈ Frame.Run.spine x.run → x ≠ m → NoCF x := by
  induction hc with
  | here a =>
    intro x hx hm hxm
    exact False.elim (hxm (mem_spine_antisymm hx hm))
  | step hno hpn _ ih =>
    intro x hx hm hxm
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hno
    · exact ih x hx hm hxm

theorem QuietChain.segEndN {n m : Frame.Run.Node} (hc : QuietChain n m)
    (hcf : (IsCallNode m || IsFinishNode m) = true) (hdiff : m = n → IsDoneCall m = false) :
    SegEndN n m :=
  ⟨hc.mem, hcf, hdiff, fun x hx hm hxm => Or.inl (hc.noCF_before x hx hm hxm)⟩

theorem QuietChain.segEndN_done {c nx m : Frame.Run.Node}
    (hd : IsDoneCall c = true) (hpn : c.parentNext = some nx) (hc : QuietChain nx m)
    (hcf : (IsCallNode m || IsFinishNode m) = true) : SegEndN c m := by
  have hm_mem : m ∈ Frame.Run.spine c.run := by
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ hc.mem
  refine ⟨hm_mem, hcf, fun h => ?_, ?_⟩
  · subst h
    obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hc.mem
    have hlen := Blanc.Chain.spine_drop_length nx.run (by rw [List.getElem?_eq_getElem hj, hjd])
    rw [spine_of_parentNext_some hpn, List.length_cons] at hlen
    omega
  intro x hx hm hxm
  rw [spine_of_parentNext_some hpn, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Or.inr ⟨rfl, hd⟩
  · exact Or.inl (hc.noCF_before x hx hm hxm)

theorem QuietChain.firstCallNode {F c : Frame.Run.Node} (hc : QuietChain F c)
    (hcall : IsCallNode c = true) : V4.Proof.firstCallNode F = some c := by
  unfold V4.Proof.firstCallNode
  induction hc with
  | here a =>
    cases hpn : a.parentNext with
    | none => rw [spine_of_parentNext_none hpn]; simp only [List.find?_cons, hcall]
    | some nx => rw [spine_of_parentNext_some hpn]; simp only [List.find?_cons, hcall]
  | @step a _ _ hno hpn _ ih =>
    have hnc : IsCallNode a = false := by
      cases hc1 : IsCallNode a
      · rfl
      · simp only [NoCF, hc1, Bool.true_or] at hno; cases hno
    rw [spine_of_parentNext_some hpn, List.find?_cons, hnc]
    exact ih hcall

/-- Obligation profile for `PoolManager.donate`:
when `needPoolPre = true`, every `SSTORE`, `CALL`, and finish comes after both pool preimages;
every `CALL` is non-static, zero-value `CALL` to `beforeDonate` or `afterDonate`; and at `afterDonate`
or finish, every nonzero currency delta preimage has already been hashed in `H`. -/
def donateOb (ctx : CallContext) (needPoolPre : Bool := true) : NodeOb where
  sstore := fun H _ => needPoolPre = true →
    (V4.calldataKey ctx.calldata 0).idPre ∈ H ∧ V4.poolPre (V4.calldataKey ctx.calldata 0) ∈ H
  call := fun H w => ∃ sp, nodeSpawn w = some sp ∧
    sp.child.message.kind = .call ∧
    sp.child.message.context.value = 0 ∧
    (calldataSelector sp.child.message.context.calldata = V4.selBeforeDonate ∨
     calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate) ∧
    (needPoolPre = true → V4.poolPre (V4.calldataKey ctx.calldata 0) ∈ H) ∧
    (calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate →
      (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ H) ∧
      (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ H))
  finish := fun H w =>
    (needPoolPre = true →
      (V4.calldataKey ctx.calldata 0).idPre ∈ H ∧ V4.poolPre (V4.calldataKey ctx.calldata 0) ∈ H) ∧
    (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
      V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ H) ∧
    (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
      V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ H) ∧
    IsFinishNode w = true

/-- Decides conservatively that every path of `f` executes no message calls and only reverts
if it halts, through entries in `mask`. -/
def noCallFin (mask : List Bool) : SFunc → Bool
  | .next (.message _) _ => false
  | .next _ f => noCallFin mask f
  | .pcAt _ f => noCallFin mask f
  | .dest f => noCallFin mask f
  | .branch f g => noCallFin mask f && noCallFin mask g
  | .branchTo f k => noCallFin mask f && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && noCallFin mask f
  | .last l => l == .revert
  | .ret => true
  | .undefined => true

def entriesNoCallFin (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (noCallFin mask))

private theorem entry_noCallFin_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoCallFin fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : noCallFin mask g = true := by
  unfold entriesNoCallFin at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

private theorem noCallFin_nextOp {n : NextOp} {f : SFunc} {mask : List Bool}
    (h : noCallFin mask (.next n f) = true) : (∀ x, n ≠ .message x) ∧ noCallFin mask f = true := by
  cases n with
  | message x => simp only [noCallFin] at h; cases h
  | push bs hb => exact ⟨fun _ hc => by simp only [reduceCtorEq] at hc, h⟩
  | dupn i => exact ⟨fun _ hc => by simp only [reduceCtorEq] at hc, h⟩
  | swapn i => exact ⟨fun _ hc => by simp only [reduceCtorEq] at hc, h⟩
  | exchange i => exact ⟨fun _ hc => by simp only [reduceCtorEq] at hc, h⟩
  | plain op => exact ⟨fun _ hc => by simp only [reduceCtorEq] at hc, h⟩

theorem SFunc.RunSpine.noCallFin_of_tree {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesNoCallFin c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : noCallFin mask f = true) :
    QuietChain nd mid := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ hop hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact .step (noCF_of_jump hop) hpn (ih hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact .step (noCF_of_jump hop) hpn (ih hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact .step (noCF_of_jump hop) hpn (ih hf.1 hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact .step (noCF_of_jump hop) hpn (ih (entry_noCallFin_of_mask hent hf.2 hg) hend)
  | last => cases hend
  | next hop _ hpn _ _ ih =>
    obtain ⟨hm, hf'⟩ := noCallFin_nextOp hf
    exact .step (noCF_of_next hop hm) hpn (ih hf' hend)
  | dest hop hpn _ _ ih =>
    exact .step (noCF_of_jump hop) hpn (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [noCallFin] at hf
    exact .step (noCF_of_jump hop) hpn (ih (entry_noCallFin_of_mask hent hf hg) hend)
  | ret _ hop hpn _ =>
    cases hend
    exact .step (noCF_of_jump hop) hpn (.here _)
  | callHalt => cases hend
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact .step (noCF_of_jump hop) hpn
      ((ih1 (entry_noCallFin_of_mask hent hf.1 hg) rfl).join (ih2 hf.2 hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact .step (noCF_of_next hAt (fun _ hc => by cases hc)) hpn (ih hf hend)

theorem SFunc.RunSpine.noCallFin_halt_false {c : Cert} {mask : List Bool}
    {nd : Frame.Run.Node} {f : SFunc} {out : Bytes} {sf : Frame.State}
    (hent : entriesNoCallFin c.prog mask = true)
    (hs : SFunc.RunSpine c nd f none) (hf : noCallFin mask f = true)
    (hfin : nd.exit = .ok (.finished out sf)) : False := by
  generalize hend : (none : Option Frame.Run.Node) = endN at hs
  induction hs with
  | zero _ _ hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact ih hf.1 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | succ _ _ _ _ hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact ih hf.2 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | toZero _ _ hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact ih hf.1 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | toSucc _ _ _ hg _ hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact ih (entry_noCallFin_of_mask hent hf.2 hg)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | @last nd l _ _ hrun _ hex =>
    cases l with
    | revert =>
      rw [hfin, Except.ok.injEq] at hex
      subst hex
      exact haltRun_revert_ne_finished hrun
    | stop => simp only [noCallFin] at hf; cases hf
    | return_ => simp only [noCallFin] at hf; cases hf
    | selfdestruct => simp only [noCallFin] at hf; cases hf
  | next _ _ hpn _ _ ih =>
    exact ih (noCallFin_nextOp hf).2 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | dest _ hpn _ _ ih => exact ih hf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | jump _ hg _ hpn _ _ ih =>
    simp only [noCallFin] at hf
    exact ih (entry_noCallFin_of_mask hent hf hg)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | ret => cases hend
  | callHalt _ hg _ hpn _ _ ih =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    exact ih (entry_noCallFin_of_mask hent hf.1 hg)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) rfl
  | callRet _ _ _ _ hpn _ hs1 _ _ _ ih2 =>
    simp only [noCallFin, Bool.and_eq_true] at hf
    have hex_mid := hs1.end_context.2.trans ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    exact ih2 hf.2 hex_mid hend
  | pcAt _ _ hpn _ _ _ ih =>
    exact ih hf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend

def donateQuietEntries : List Nat := [44, 62, 128, 133, 134, 135, 136, 137, 138, 153, 173, 194, 195]

def donateQuietMask : List Bool := maskOfList cert.prog.length donateQuietEntries

theorem donateQuiet_quiet_ok : entriesQuietH cert.prog donateQuietMask = true := by decide +kernel
theorem donateQuiet_noWorld_ok : entriesNoWorldWrite cert.prog donateQuietMask = true := by decide +kernel
theorem donateQuiet_noCallFin_ok : entriesNoCallFin cert.prog donateQuietMask = true := by decide +kernel

def donateNoCFEntries : List Nat :=
  [44, 62, 128, 129, 133, 134, 135, 136, 137, 138, 153, 157, 173, 193, 194, 195]
def donateNoCFMask : List Bool := maskOfList cert.prog.length donateNoCFEntries
theorem donateNoCF_noCallFin_ok : entriesNoCallFin cert.prog donateNoCFMask = true := by decide +kernel

/-- Decides conservatively that no path of `f` executes `STOP`, `RETURN`, or `SELFDESTRUCT`
(allowing message calls), through entries in `mask`. -/
def noFin (mask : List Bool) : SFunc → Bool
  | .next _ f => noFin mask f
  | .pcAt _ f => noFin mask f
  | .dest f => noFin mask f
  | .branch f g => noFin mask f && noFin mask g
  | .branchTo f k => noFin mask f && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && noFin mask f
  | .last l => l == .revert
  | .ret => true
  | .undefined => true

def entriesNoFin (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (noFin mask))

private theorem entry_noFin_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoFin fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : noFin mask g = true := by
  unfold entriesNoFin at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.noFin_halt_false {c : Cert} {mask : List Bool}
    {nd : Frame.Run.Node} {f : SFunc} {out : Bytes} {sf : Frame.State}
    (hent : entriesNoFin c.prog mask = true)
    (hs : SFunc.RunSpine c nd f none) (hf : noFin mask f = true)
    (hfin : nd.exit = .ok (.finished out sf)) : False := by
  generalize hend : (none : Option Frame.Run.Node) = endN at hs
  induction hs with
  | zero _ _ hpn _ _ ih =>
    simp only [noFin, Bool.and_eq_true] at hf
    exact ih hf.1 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | succ _ _ _ _ hpn _ _ ih =>
    simp only [noFin, Bool.and_eq_true] at hf
    exact ih hf.2 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | toZero _ _ hpn _ _ ih =>
    simp only [noFin, Bool.and_eq_true] at hf
    exact ih hf.1 ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | toSucc _ _ _ hg _ hpn _ _ ih =>
    simp only [noFin, Bool.and_eq_true] at hf
    exact ih (entry_noFin_of_mask hent hf.2 hg)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | @last nd l _ _ hrun _ hex =>
    cases l with
    | revert =>
      rw [hfin, Except.ok.injEq] at hex
      subst hex
      exact haltRun_revert_ne_finished hrun
    | stop => simp only [noFin] at hf; cases hf
    | return_ => simp only [noFin] at hf; cases hf
    | selfdestruct => simp only [noFin] at hf; cases hf
  | next _ _ hpn _ _ ih =>
    exact ih hf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | dest _ hpn _ _ ih => exact ih hf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | jump _ hg _ hpn _ _ ih =>
    simp only [noFin] at hf
    exact ih (entry_noFin_of_mask hent hf hg)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend
  | ret => cases hend
  | callHalt _ hg _ hpn _ _ ih =>
    simp only [noFin, Bool.and_eq_true] at hf
    exact ih (entry_noFin_of_mask hent hf.1 hg)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) rfl
  | callRet _ _ _ _ hpn _ hs1 _ _ _ ih2 =>
    simp only [noFin, Bool.and_eq_true] at hf
    have hex_mid := hs1.end_context.2.trans ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    exact ih2 hf.2 hex_mid hend
  | pcAt _ _ hpn _ _ _ ih =>
    exact ih hf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hend

def donateNoFinEntries : List Nat := [62, 139, 195]
def donateNoFinMask : List Bool := maskOfList cert.prog.length donateNoFinEntries
theorem donateNoFin_ok : entriesNoFin cert.prog donateNoFinMask = true := by decide +kernel

/-- Decides conservatively that no path of `f` executes `RET` (through entries in `mask`). -/
def noRet (mask : List Bool) : SFunc → Bool
  | .next _ f => noRet mask f
  | .pcAt _ f => noRet mask f
  | .dest f => noRet mask f
  | .branch f g => noRet mask f && noRet mask g
  | .branchTo f k => noRet mask f && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext _ f => noRet mask f
  | .last _ => true
  | .ret => false
  | .undefined => true

def entriesNoRet (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (noRet mask))

private theorem entry_noRet_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoRet fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : noRet mask g = true := by
  unfold entriesNoRet at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.noRet_some_false {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesNoRet c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : noRet mask f = true) : False := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs with
  | zero _ _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf; exact ih hf.1 hend
  | succ _ _ _ _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf; exact ih hf.2 hend
  | toZero _ _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf; exact ih hf.1 hend
  | toSucc _ _ _ hg _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf
    exact ih (entry_noRet_of_mask hent hf.2 hg) hend
  | last => cases hend
  | next _ _ _ _ _ ih => exact ih hf hend
  | dest _ _ _ _ ih => exact ih hf hend
  | jump _ hg _ _ _ _ ih =>
    simp only [noRet] at hf; exact ih (entry_noRet_of_mask hent hf hg) hend
  | ret => simp only [noRet] at hf; cases hf
  | callHalt => cases hend
  | callRet _ _ _ _ _ _ _ _ _ _ ih2 => exact ih2 hf hend
  | pcAt _ _ _ _ _ _ ih => exact ih hf hend

def donateRevertMask : List Bool := maskOfList cert.prog.length [195]
theorem donateRevert_noRet_ok : entriesNoRet cert.prog donateRevertMask = true := by decide +kernel

private theorem dq_ok_mem {k : Nat} (hk : donateQuietMask.getD k false = true) :
    donateQuietMask.getD k false = true := hk

/-- Backward closure under `NoCF` + `parentNext`, used to thread milestone existence down `SpineC`. -/
class BackwardNoCF (P : Frame.Run.Node → Prop) : Prop where
  step : ∀ {a nx}, NoCF a → a.parentNext = some nx → P nx → P a

instance : BackwardNoCF (fun _ => True) where
  step _ _ _ := trivial

instance : BackwardNoCF (fun _ => False) where
  step _ _ h := h

instance {T : Frame.Run.Node → Prop} : BackwardNoCF (fun a => ∃ m, QuietChain a m ∧ T m) where
  step hno hpn := fun ⟨m, hq, hm⟩ => ⟨m, .step hno hpn hq, hm⟩

private theorem BackwardNoCF.chain {P : Frame.Run.Node → Prop} [BackwardNoCF P]
    {a b : Frame.Run.Node} (hq : QuietChain a b) (hb : P b) : P a := by
  induction hq with
  | here _ => exact hb
  | step hno hpn _ ih => exact BackwardNoCF.step hno hpn (ih hb)

/-- Combined CPS goal for `SFunc.RunSpine`: records `SpineSegH` obligations, builds `QuietChain`
to `mid` when returning, and propagates `P` backward across non-call non-finish steps when
reaching the end (`endN = none`). -/
def SpineC (O : NodeOb) (P : Frame.Run.Node → Prop) (Q : List Bytes → Frame.Run.Node → Prop)
    (H : List Bytes) (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  SpineSegH O Q H nd endN ∧ (endN = none → P nd) ∧ (∀ mid, endN = some mid → QuietChain nd mid)

section CpsC

variable {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {O : NodeOb} {P : Frame.Run.Node → Prop} {Q : List Bytes → Frame.Run.Node → Prop}
  {H : List Bytes} {ctx : CallContext} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}

private theorem byteEq_of_eq {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

private theorem byteEq_write_of_eq {m₁ m₂ m₃ : Memory} {k : Nat} {bs : Bytes}
    (h : m₁ = m₂.write k bs) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq (m₃.write k bs) := fun j => by
  subst h
  rw [Memory.byteAt_write, Memory.byteAt_write]
  split
  · rfl
  · exact h' j

private theorem wordAt_byteEq {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) :
    m₁.wordAt i = m₂.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (h.agreeOn i (i + 32))

private theorem cpsC_step_next [BackwardNoCF P] {nx : Frame.Run.Node} {n : NextOp}
    (hop : NextOp.At nd.start.context.code nd.start.pc n) (hm : ∀ x, n ≠ .message x)
    (hq : OpQuietH (some (.next n)) = true) (hpn : nd.parentNext = some nx)
    (hrest : SpineC O P Q H nx endN) : SpineC O P Q H nd endN :=
  ⟨SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; exact hq)
      hpn hrest.1,
    fun hend => BackwardNoCF.step (noCF_of_next hop hm) hpn (hrest.2.1 hend),
    fun mid hmid => .step (noCF_of_next hop hm) hpn (hrest.2.2 mid hmid)⟩

private theorem cpsC_step_jump [BackwardNoCF P] {nx : Frame.Run.Node} {j : JumpOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.jump j))
    (hpn : nd.parentNext = some nx) (hrest : SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN :=
  ⟨SpineSegH.step_quiet (quietH_jump hop) hpn hrest.1,
    fun hend => BackwardNoCF.step (noCF_of_jump hop) hpn (hrest.2.1 hend),
    fun mid hmid => .step (noCF_of_jump hop) hpn (hrest.2.2 mid hmid)⟩

private theorem cpsC_push [BackwardNoCF P] {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_dup [BackwardNoCF P] {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hm', hw'⟩ := step_dup hv' hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_swap [BackwardNoCF P] {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_pop [BackwardNoCF P] {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_unary [BackwardNoCF P] {op : PlainOp} {fn : U256 → U256} {cost : Nat}
    {x : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) hq hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_binary [BackwardNoCF P] {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    {x y : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) hq hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_binary_shift [BackwardNoCF P] {op : PlainOp} {fn : U256 → U256 → U256}
    {cost : Nat} {x y : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary_shift hf hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) hq hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_mload [BackwardNoCF P] {i : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mload hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [wordAt_byteEq hmem i.toNat] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (hm'.trans hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_mstore [BackwardNoCF P] {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_write_of_eq hm' hmem)
        (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_sload [BackwardNoCF P] {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (W.state.get ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_sload hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hctx, hw] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_tload [BackwardNoCF P] {tkey : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .tload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = tkey :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (W.transientStorage.getD ctx.recipient .empty).get tkey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_tload hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hctx, hw] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_caller [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .caller) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_caller hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst, hctx] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_address [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .address) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.recipient.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_address hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst, hctx] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_callvalue [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .callvalue) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_callvalue hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst, hctx] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_calldatasize [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldatasize) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldatasize hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst, hctx] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_calldataload [BackwardNoCF P] {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldataload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldataload hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hctx] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_dest [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_jump hop hpn
      (k _ hs' (hce.1.trans hctx) ((Burn.stack_eq hb).trans hst)
        (byteEq_of_eq (Burn.memory_eq hb) hmem) ((Burn.world_eq hb).trans hw) (hce.2.trans hfin))

private theorem cpsC_jump [BackwardNoCF P] {jIdx : Nat} {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx g, cert.prog[jIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    exact cpsC_step_jump hop hpn
      (k _ _ hg hs' (hce.1.trans hctx) (List.cons.inj hpb).2.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw)
        (hce.2.trans hfin))

private theorem cpsC_branch [BackwardNoCF P] {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    exact cpsC_step_jump hop hpn
      (kz _ hw0 hs' (hce.1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw)
        (hce.2.trans hfin))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact cpsC_step_jump hop hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' (hce.1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw)
        (hce.2.trans hfin))

private theorem cpsC_ret {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd .ret (some mid)) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq mem → mid.start.state.world = W → Q H mid) :
    SpineC O P Q H nd (some mid) := by
  cases hs with
  | ret d' hop hpn pb =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst' := (List.cons.inj hpb).2.symm
    have hm' := byteEq_of_eq (PopBurn.memory_eq pb) hmem
    have hw' := (PopBurn.world_eq pb).trans hw
    refine ⟨⟨H, fun hend => spineHist_cons_quiet hpn (quietH_jump hop) (hend _ rfl),
      fun m hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact k (hce.1.trans hctx) hst' hm' hw'⟩,
      (fun h => by cases h),
      (fun m hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact QuietChain.step (noCF_of_jump hop) hpn (.here _))⟩

private theorem cpsC_last_revert
    (hs : SFunc.RunSpine cert nd (.last .revert) endN)
    (hfin : nd.exit = .ok (.finished out sf)) : SpineC O P Q H nd endN := by
  cases hs with
  | last hop hrun hpn hex =>
    rw [hfin, Except.ok.injEq] at hex
    subst hex
    exact False.elim (haltRun_revert_ne_finished hrun)

private theorem cpsC_sstore [BackwardNoCF P] {slot val : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = slot :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hsst : O.sstore H nd)
    (k : ∀ nx (W' : World), SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W' →
      nx.exit = .ok (.finished out sf) →
      W'.transientStorage = W.transientStorage →
      (W'.state.get ctx.recipient).storage.get slot = val →
      (∀ k', k' ≠ slot → (W'.state.get ctx.recipient).storage.get k' =
        (W.state.get ctx.recipient).storage.get k') →
      (∀ a', a' ≠ ctx.recipient → W'.state.get a' = W.state.get a') →
      (∀ a', (W'.state.get a').balance = (W.state.get a').balance) →
      SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', htr, hget, hother, hacc, hbal⟩ := step_sstore_world hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hw] at htr hother hacc hbal
    rw [hctx] at hget hother hacc
    have hnext := k _ _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) rfl (hce.2.trans hfin)
      htr hget hother hacc hbal
    have hAt : O.At H nd := by
      refine ⟨fun _ => hsst, fun ht => ?_, fun hcl => ?_, fun hf => ?_⟩
      · exact False.elim (by unfold IsTStoreNode at ht; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at ht; cases ht)
      · exact False.elim (by obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hx; cases hx)
      · exact False.elim (by have hnc := noCF_of_next hop (fun _ hc => by cases hc); simp only [NoCF, hf, Bool.or_true] at hnc; cases hnc)
    exact ⟨SpineSegH.cons hpn hAt (by
        rw [nodeHash_of_ne (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; intro h; cases h),
          List.append_nil]
        exact hnext.1),
      fun hend => BackwardNoCF.step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.1 hend),
      fun mid hmid => .step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.2 mid hmid)⟩

private theorem cpsC_tstore [BackwardNoCF P] {slot val : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .tstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = slot :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (htst : O.tstore H nd)
    (k : ∀ nx (W' : World), SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W' →
      nx.exit = .ok (.finished out sf) →
      W'.state = W.state →
      (W'.transientStorage.getD ctx.recipient .empty).get slot = val →
      (∀ k', k' ≠ slot → (W'.transientStorage.getD ctx.recipient .empty).get k' =
        (W.transientStorage.getD ctx.recipient .empty).get k') →
      (∀ a', a' ≠ ctx.recipient →
        W'.transientStorage.getD a' .empty = W.transientStorage.getD a' .empty) →
      SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hst_w, hget, hother, hacc⟩ := step_tstore_world hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hw] at hst_w hother hacc
    rw [hctx] at hget hother hacc
    have hnext := k _ _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) rfl (hce.2.trans hfin)
      hst_w hget hother hacc
    have hAt : O.At H nd := by
      refine ⟨fun hs0 => ?_, fun _ => htst, fun hcl => ?_, fun hf => ?_⟩
      · exact False.elim (by unfold IsSStoreNode at hs0; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hs0; cases hs0.1)
      · exact False.elim (by obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hx; cases hx)
      · exact False.elim (by have hnc := noCF_of_next hop (fun _ hc => by cases hc); simp only [NoCF, hf, Bool.or_true] at hnc; cases hnc)
    exact ⟨SpineSegH.cons hpn hAt (by
        rw [nodeHash_of_ne (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; intro h; cases h),
          List.append_nil]
        exact hnext.1),
      fun hend => BackwardNoCF.step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.1 hend),
      fun mid hmid => .step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.2 mid hmid)⟩

private theorem cpsC_keccak256 [BackwardNoCF P] {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) →
      SpineC O P Q (H ++ [(mem.read i.toNat sz.toNat).1]) nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_keccak256 hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    have hrd : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)
    rw [hrd] at hst'
    have hnext := k _ hs' (hce.1.trans hctx) hst' (hm'.trans hmem) (hw'.trans hw) (hce.2.trans hfin)
    have hAt := O.at_of_free H (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl)
    refine ⟨SpineSegH.cons hpn hAt ?_,
      fun hend => BackwardNoCF.step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.1 hend),
      fun mid hmid => .step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.2 mid hmid)⟩
    rw [nodeHash_keccak hop hst, hrd]
    exact hnext.1

private theorem cpsC_keccak256_rec [BackwardNoCF P] {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) →
      QuietChain nd nx → nd.parentNext = some nx →
      hashedAt? (bare nd) = some (mem.read i.toNat sz.toNat).1 →
      SpineC O P Q (H ++ [(mem.read i.toNat sz.toNat).1]) nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_keccak256 hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    have hrd : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)
    rw [hrd] at hst'
    have hhash : hashedAt? (bare nd) = some (mem.read i.toNat sz.toNat).1 := by
      have hnh := nodeHash_keccak hop hst
      rw [hrd] at hnh
      unfold nodeHash at hnh
      cases hh : hashedAt? (bare nd) <;> rw [hh] at hnh
      · simp only [Option.toList_none, reduceCtorEq] at hnh
      · simp only [Option.toList_some, List.cons.injEq, and_true] at hnh
        exact congrArg some hnh
    have hqnx : QuietChain nd _ := .step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (.here _)
    have hnext := k _ hs' (hce.1.trans hctx) hst' (hm'.trans hmem) (hw'.trans hw) (hce.2.trans hfin)
      hqnx hpn hhash
    have hAt := O.at_of_free H (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl)
    refine ⟨SpineSegH.cons hpn hAt ?_,
      fun hend => BackwardNoCF.step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.1 hend),
      fun mid hmid => .step (noCF_of_next hop (fun _ hc => by cases hc)) hpn (hnext.2.2 mid hmid)⟩
    rw [nodeHash_keccak hop hst, hrd]
    exact hnext.1

private theorem cpsC_branchTo [BackwardNoCF P] {kIdx : Nat} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.branchTo f kIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN)
    (knz : ∀ nx g, w ≠ 0 → cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    exact cpsC_step_jump hop hpn
      (kz _ hw0 hs' (hce.1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw)
        (hce.2.trans hfin))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact cpsC_step_jump hop hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' (hce.1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw)
        (hce.2.trans hfin))

private theorem cpsC_callNext_ret [BackwardNoCF P] {kIdx : Nat}
    {Qk : List Bytes → Frame.Run.Node → Frame.Run.Node → Prop} {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hcallee : ∀ nx g endK, cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      SpineC O (fun _ => False) (fun Hm mid => Qk Hm nx mid) H nx endK)
    (hcont : ∀ nx mid Hm e, cert.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk Hm nx mid →
      mid.exit = .ok (.finished out sf) →
      SFunc.RunSpine cert mid f endN → SpineC O P Q Hm mid endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hc := hcallee _ _ none hg hs' (hce.1.trans hctx) (List.cons.inj hpb).2.symm
      (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw) (hce.2.trans hfin)
    exact False.elim (hc.2.1 rfl)
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq (PopBurn.memory_eq pb) hmem
    have hw1 := (PopBurn.world_eq pb).trans hw
    have hex1 := hce.2.trans hfin
    have hc := hcallee _ _ (some mid) hg hs1 (hce.1.trans hctx) hst1 hm1 hw1 hex1
    obtain ⟨Hm, hcHist, hcQ⟩ := hc.1
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans (hce.1.trans hctx)
    have hmexit := hs1.end_context.2.trans hex1
    have hnext := hcont _ mid Hm e he (hce.1.trans hctx) hst1 hm1 hstk' hmctx (hcQ _ rfl) hmexit hs2
    obtain ⟨H₂, hHist2, hQ2⟩ := hnext.1
    refine ⟨⟨H₂, fun hend => spineHist_cons_quiet hpn (quietH_jump hop) (hcHist fun _ h => by
        obtain ⟨rfl⟩ := Option.some.inj h; exact hHist2 hend), hQ2⟩,
      fun hend => BackwardNoCF.step (noCF_of_jump hop) hpn
        (BackwardNoCF.chain (hc.2.2 mid rfl) (hnext.2.1 hend)),
      fun m hm => .step (noCF_of_jump hop) hpn ((hc.2.2 mid rfl).join (hnext.2.2 m hm))⟩

private theorem cpsC_callNext_quiet [BackwardNoCF P] {kIdx : Nat} {d : U256} {rest : List U256}
    (hmk : donateQuietMask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hcont : ∀ mid e, cert.entries[kIdx]? = some e →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → mid.start.state.world = W → mid.exit = .ok (.finished out sf) →
      SFunc.RunSpine cert mid f endN → SpineC O P Q H mid endN) :
    SpineC O P Q H nd endN := by
  apply cpsC_callNext_ret (Qk := fun Hm _ mid => Hm = H ∧ mid.start.state.world = W)
    hs hctx hst hmem hw hfin
  · intro nx g endK hg hs' _ _ _ hnw hex
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs'
        (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg) hex)
    | some mid =>
      exact ⟨cpsH_quiet_entry donateQuiet_quiet_ok hmk hg hs' (fun _ hm => by
          obtain ⟨rfl⟩ := Option.some.inj hm
          exact ⟨rfl, (hs'.world_eq_of_entry donateQuiet_noWorld_ok hmk hg).trans hnw⟩),
        (fun h => by cases h),
        (fun m hm => by
          obtain ⟨rfl⟩ := Option.some.inj hm
          exact SFunc.RunSpine.noCallFin_of_tree donateQuiet_noCallFin_ok hs'
            (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg))⟩
  · intro _ mid Hm e he _ _ _ hstk hmctx hq hmexit hs2
    obtain ⟨hHm, hmw⟩ := hq
    subst hHm
    exact hcont mid e he hstk hmctx hmw hmexit hs2

private theorem cpsC_callNext_quiet_noMem [BackwardNoCF P] {kIdx : Nat} {d : U256}
    {rest : List U256}
    (hmk : donateQuietMask.getD kIdx false = true)
    (hnmm : noMemWriteOnRetMask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hcont : ∀ mid e, cert.entries[kIdx]? = some e →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      mid.exit = .ok (.finished out sf) → SFunc.RunSpine cert mid f endN →
      SpineC O P Q H mid endN) :
    SpineC O P Q H nd endN := by
  apply cpsC_callNext_ret (Qk := fun Hm nx mid =>
      Hm = H ∧ mid.start.state.memory.ByteEq mem ∧ mid.start.state.world = W)
    hs hctx hst hmem hw hfin
  · intro nx g endK hg hs' _ _ hm1 hnw hex
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs'
        (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg) hex)
    | some mid =>
      have hmm : mid.start.state.memory.ByteEq mem :=
        fun j => (mem_byteEq_of_noMemWriteOnRetEntry hnmm hg hs' j).trans (hm1 j)
      exact ⟨cpsH_quiet_entry donateQuiet_quiet_ok hmk hg hs' (fun _ hm => by
          obtain ⟨rfl⟩ := Option.some.inj hm
          exact ⟨rfl, hmm, (hs'.world_eq_of_entry donateQuiet_noWorld_ok hmk hg).trans hnw⟩),
        (fun h => by cases h),
        (fun m hm => by
          obtain ⟨rfl⟩ := Option.some.inj hm
          exact SFunc.RunSpine.noCallFin_of_tree donateQuiet_noCallFin_ok hs'
            (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg))⟩
  · intro _ mid Hm e he _ _ _ hstk hmctx hq hmexit hs2
    obtain ⟨hHm, hmm, hmw⟩ := hq
    subst hHm
    exact hcont mid e he hstk hmctx hmm hmw hmexit hs2

private theorem cpsC_log3 [BackwardNoCF P] {off sz t0 t1 t2 : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.log 3)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: t0 :: t1 :: t2 :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hst' : nd.start.state.stack = off :: sz :: [t0, t1, t2] ++ rest := by rw [hst]; rfl
    obtain ⟨hst1, hm1, hw1⟩ := step_log hst' rfl hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst1 (hm1.trans hmem) (hw1.trans hw) (hce.2.trans hfin))

private theorem cpsC_calldatacopy [BackwardNoCF P] {d o sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldatacopy) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: o :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write d.toNat (ctx.calldata.sliceD o.toNat sz.toNat 0)) →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst1, hm1, hw1⟩ := step_calldatacopy hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hctx] at hm1
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst1 (byteEq_write_of_eq hm1 hmem)
        (hw1.trans hw) (hce.2.trans hfin))

private theorem cpsC_last_return
    (hs : SFunc.RunSpine cert nd (.last .return_) none) (hctx : nd.start.context = ctx)
    (hst : ∃ oi os rest, nd.start.state.stack = oi :: os :: rest)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hO : IsFinishNode nd = true → O.finish H nd)
    (hP : IsFinishNode nd = true → nd.parentNext = none → nd.start.context = ctx →
      nd.start.state.world = W → sf.world = W → P nd) :
    SpineC O P Q H nd none := by
  cases hs with
  | last hop hrun hpn hex =>
    have hfinNode : IsFinishNode nd = true := by
      rcases nd with ⟨r, out', t⟩
      cases t with
      | halt _ =>
        change out' = .ok (.finished out sf) at hfin
        simp only [IsFinishNode, Frame.Run.Node.head, hfin]
      | next _ _ | callDone _ _ _ _ | callRan _ _ _ _ _ =>
        simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
      | callDoneEnd hs' he' hr' =>
        exfalso
        have hc : IsCallNode ⟨r, out', .callDoneEnd hs' he' hr'⟩ = true := by
          simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some]
        obtain ⟨x, hx⟩ := isCallNode_getOp hc
        rw [show r.context.code.getOp r.pc = _ from hop] at hx
        cases hx
      | callRanEnd hs' he' hr' hp' =>
        exfalso
        have hc : IsCallNode ⟨r, out', .callRanEnd hs' he' hr' hp'⟩ = true := by
          simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some]
        obtain ⟨x, hx⟩ := isCallNode_getOp hc
        rw [show r.context.code.getOp r.pc = _ from hop] at hx
        cases hx
    have hsfW : sf.world = W := by
      rw [hfin, Except.ok.injEq] at hex
      rw [← hex] at hrun
      obtain ⟨oi, os, rest, hstk⟩ := hst
      exact (HaltOp.run_return_finished hstk hrun).2.trans hw
    have hAt : O.At H nd := by
      refine ⟨fun hs0 => ?_, fun ht0 => ?_, fun hc0 => ?_, fun _ => hO hfinNode⟩
      · exact False.elim (by unfold IsSStoreNode at hs0; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hs0; cases hs0.1)
      · exact False.elim (by unfold IsTStoreNode at ht0; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at ht0; cases ht0)
      · exact False.elim (by obtain ⟨x, hx⟩ := isCallNode_getOp hc0; rw [show nd.start.context.code.getOp nd.start.pc = _ from hop] at hx; cases hx)
    refine ⟨⟨H, fun _ => ?_, fun _ h => by cases h⟩,
      fun _ => hP hfinNode hpn hctx hw hsfW, fun _ h => by cases h⟩
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    exact ⟨hAt, trivial⟩

syntax "step_c" : tactic

open Lean in
macro_rules
  | `(tactic| step_c) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let hfin := mkIdent `hfin
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsC_dest $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_push $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_dup $hs $hc $hst rfl $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_swap $hs $hc $hst rfl $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_pop $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_unary (by decide) rfl $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_binary (by decide) rfl $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_binary_shift (by decide) rfl $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_mload $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_mstore $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_sload $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_tload $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_caller $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_address $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_callvalue $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_calldatasize $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_calldataload $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsC_calldatacopy $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin))

macro "step_c_all" : tactic => `(tactic| repeat step_c)

end CpsC

/-! ### 3. `segPreN` helper, `c128`, `c173`/`c193`/`c129`/`c157`, and donation body over `SpineC` -/

theorem segPreN_of_chain {n k nx m : Frame.Run.Node} {pre : Bytes}
    (hnk : QuietChain n k) (hpn : k.parentNext = some nx) (hkm : QuietChain nx m)
    (hhash : hashedAt? (bare k) = some pre) : pre ∈ V4.Proof.segPreN n m := by
  have hk_mem : k ∈ Frame.Run.spine n.run := hnk.mem
  obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hk_mem
  have hm_mem : m ∈ Frame.Run.spine nx.run := hkm.mem
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hm_mem
  have hlen_k := Blanc.Chain.spine_drop_length n.run (by rw [List.getElem?_eq_getElem hi, hid])
  have hlen_nx := Blanc.Chain.spine_drop_length nx.run (by rw [List.getElem?_eq_getElem hj, hjd])
  rw [spine_of_parentNext_some hpn, List.length_cons] at hlen_k
  have hi_lt : i < (Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1 := by omega
  have hnode : k ∈ V4.Proof.segNodes n m := by
    unfold V4.Proof.segNodes
    rw [List.mem_take_iff_getElem]
    exact ⟨i, Nat.lt_min.mpr ⟨hi_lt, hi⟩, hid⟩
  unfold V4.Proof.segPreN
  rw [List.mem_filterMap]
  exact ⟨k, hnode, hhash⟩

private theorem norm_stack_set_fin {α : Type*} (x : α) (xs : List α) :
    xs.set (0 : Fin 16).val x = xs.set 0 x := rfl

private theorem c128_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {x retAddr : U256} {rest : List U256} {mem : Memory} {W : World} {out : Bytes}
    {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_30aa_c128 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf)) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ x.toNat < 2 ^ 127 ∧ m.start.context = ctx ∧ m.start.state.stack = x :: rest ∧
        m.start.state.memory.ByteEq mem ∧ m.start.state.world = W) H nd (some mid) := by
  dsimp only [t_30aa_c128] at hs
  step_c_all
  have hpow127 : Bytes.toU256 [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00] = Nat.toU256 (2 ^ 127) := by decide
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx h0 hs hc hst hm hw hfin
    have hx_lt : x.toNat < 2 ^ 127 := by
      rw [U256.eqCheck_eq_zero_iff, U256.ltCheck_ne_zero_iff] at h0
      rw [hpow127, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by norm_num only)] at h0
      exact h0
    dsimp only [t_30c3_c128] at hs
    step_c_all
    apply cpsC_ret hs hc hst hm hw
    intro hcm hstm hmm hwm
    have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
    have hse : (Bytes.toU256 [0x0f]).signextend x = x := by
      rw [h0f]
      exact clear_amount_signextend hx_lt
    rw [hse] at hstm
    exact ⟨rfl, hx_lt, hcm, hstm, hmm, hwm⟩
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_30c8_c128] at hs
    step_c_all
    exact cpsC_last_revert hs hfin

private theorem c173_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {a b retAddr : U256} {rest : List U256} {mem : Memory} {W : World} {out : Bytes}
    {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_3b29_c173 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf)) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ m.start.context = ctx ∧ m.start.state.stack = (a + b) :: rest ∧
        m.start.state.memory.ByteEq mem ∧ m.start.state.world = W ∧
        (a + b).toInt = a.toInt + b.toInt) H nd (some mid) := by
  dsimp only [t_3b29_c173] at hs
  step_c_all
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx hcnd hs hc hst hm hw _
    dsimp only [t_3b43_c173] at hs
    apply cpsC_ret hs hc hst hm hw
    intro hcm hstm hmm hwm
    simp only [List.set] at hstm
    refine ⟨rfl, hcm, hstm, hmm, hwm, ?_⟩
    have h0 : (Bytes.toU256 [] : U256) = 0 := rfl
    have h0int : (0 : U256).toInt = 0 := rfl
    rw [h0, donate_sltCheck_eq, donate_sltCheck_eq, h0int] at hcnd
    change (((if a.toInt < 0 then (1 : U256) else 0).eqCheck 0).and
          (if (a + b).toInt < b.toInt then (1 : U256) else 0)).or
        ((if a.toInt < 0 then (1 : U256) else 0).and
          ((if (a + b).toInt < b.toInt then (1 : U256) else 0).eqCheck 0)) = 0 at hcnd
    have ha_lo : (-((2 ^ 255 : Nat) : Int)) ≤ a.toInt := U256.le_toInt a
    have ha_hi : a.toInt < ((2 ^ 255 : Nat) : Int) := U256.toInt_lt a
    have hb_lo : (-((2 ^ 255 : Nat) : Int)) ≤ b.toInt := U256.le_toInt b
    have hb_hi : b.toInt < ((2 ^ 255 : Nat) : Int) := U256.toInt_lt b
    have hmod : (a + b).toInt = Int.bmod (a.toInt + b.toInt) (2 ^ 256) := WordBits.U256.toInt_add a b
    have hdef : Int.bmod (a.toInt + b.toInt) (2 ^ 256) =
        let m := (a.toInt + b.toInt) % ((2 ^ 256 : Nat) : Int)
        if m < (((2 ^ 256 : Nat) : Int) + 1) / 2 then m else m - ((2 ^ 256 : Nat) : Int) :=
      Int.bmod_def _ _
    have h255_half : (((2 ^ 256 : Nat) : Int) + 1) / 2 = ((2 ^ 255 : Nat) : Int) := by decide
    have h255_pos : ((2 ^ 255 : Nat) : Int) < ((2 ^ 256 : Nat) : Int) := by decide
    have h255_dbl : (2 : Int) * ((2 ^ 255 : Nat) : Int) = ((2 ^ 256 : Nat) : Int) := by decide
    by_cases ha : a.toInt < 0
    · have hlt : (a + b).toInt < b.toInt := by
        by_contra hnot
        rw [ite_eq_left ha, ite_eq_right hnot] at hcnd
        have hbad : (((1 : U256).eqCheck 0).and 0).or ((1 : U256).and ((0 : U256).eqCheck 0)) = 1 := by decide
        rw [hbad] at hcnd
        exact U256.one_ne_zero hcnd
      have hsum_ge : -((2 ^ 255 : Nat) : Int) ≤ a.toInt + b.toInt := by
        by_contra hlt_lo
        have hk_nn : 0 ≤ a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) := by omega
        have hk_lt : a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) < ((2 ^ 255 : Nat) : Int) := by omega
        have hm' : (a.toInt + b.toInt) % ((2 ^ 256 : Nat) : Int) =
            a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) := by
          rw [← Int.add_emod_right _ ((2 ^ 256 : Nat) : Int)]
          exact Int.emod_eq_of_lt hk_nn (lt_trans hk_lt h255_pos)
        have hab : (a + b).toInt = a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) := by
          rw [hmod, hdef, hm', h255_half, ite_eq_left hk_lt]
        omega
      exact u256_toInt_add_of_bounds hsum_ge (by omega)
    · have hge : b.toInt ≤ (a + b).toInt := by
        by_contra hnot
        have hlt : (a + b).toInt < b.toInt := by omega
        rw [ite_eq_right ha, ite_eq_left hlt] at hcnd
        have hbad : (((0 : U256).eqCheck 0).and 1).or ((0 : U256).and ((1 : U256).eqCheck 0)) = 1 := by decide
        rw [hbad] at hcnd
        exact U256.one_ne_zero hcnd
      have hsum_lt : a.toInt + b.toInt < ((2 ^ 255 : Nat) : Int) := by
        by_contra hlt_hi
        have hk_lt : a.toInt + b.toInt < ((2 ^ 256 : Nat) : Int) := by omega
        have hm' : (a.toInt + b.toInt) % ((2 ^ 256 : Nat) : Int) = a.toInt + b.toInt :=
          Int.emod_eq_of_lt (by omega) hk_lt
        have hab : (a + b).toInt = a.toInt + b.toInt - ((2 ^ 256 : Nat) : Int) := by
          rw [hmod, hdef, hm', h255_half, ite_eq_right (by omega)]
        omega
      exact u256_toInt_add_of_bounds (by omega) hsum_lt
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_1d94_c173] at hs
    step_c_all
    exact cpsC_last_revert hs hfin

private theorem c193_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {slot delta retAddr : U256} {rest : List U256} {mem : Memory} {W : World} {out : Bytes}
    {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hdelta : delta ≠ 0)
    (hs : SFunc.RunSpine cert nd t_3126_c193 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = slot :: delta :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (htst : ∀ H' w, O.tstore H' w) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ m.start.context = ctx ∧ m.start.state.stack = rest ∧ m.start.state.memory.ByteEq mem ∧
        m.start.state.world.state = W.state ∧
        (slot ≠ countSlotU256 → DonateTStoreStep ctx.recipient slot delta W m.start.state.world))
      H nd (some mid) := by
  dsimp only [t_3126_c193] at hs
  step_c_all
  simp only [List.set] at hst
  have hcert173 : cert.prog[173]? = some t_3b29_c173 := rfl
  refine cpsC_callNext_ret (Qk := fun Hm _ m =>
    Hm = H ∧ m.start.context = ctx ∧
      m.start.state.stack = ((W.transientStorage.getD ctx.recipient .empty).get slot + delta) ::
        slot :: (W.transientStorage.getD ctx.recipient .empty).get slot :: retAddr :: rest ∧
      m.start.state.memory.ByteEq mem ∧ m.start.state.world = W ∧
      ((W.transientStorage.getD ctx.recipient .empty).get slot + delta).toInt =
        ((W.transientStorage.getD ctx.recipient .empty).get slot).toInt + delta.toInt)
    hs hc hst hm hw hfin ?_ ?_
  · intro nx g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
    rw [hcert173] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs1
        (entry_noCallFin_of_mask donateQuiet_noCallFin_ok (by decide +kernel) hcert173) hfin1)
    | some mid1 =>
      have h173 := c173_spine (O := O) (H := H) hs1 hc1 hst1 hm1 hw1 hfin1
      refine ⟨?_, h173.2⟩
      obtain ⟨Hm, hHist, hQ⟩ := h173.1
      refine ⟨Hm, hHist, fun m hm => ?_⟩
      obtain ⟨rfl⟩ := Option.some.inj hm
      exact hQ _ rfl
  · intro nx mid1 Hm e he _ _ _ _ _ ⟨hHm, hcm, hstm, hmm, hwm, hint⟩ hmexit hs2
    subst hHm
    set old := (W.transientStorage.getD ctx.recipient .empty).get slot
    set newVal := old + delta
    dsimp only [t_3132_c193] at hs2
    have hs := hs2
    have hc := hcm
    have hst := hstm
    have hm := hmm
    have hw := hwm
    have hfin := hmexit
    step_c_all
    simp only [List.set] at hst
    apply cpsC_tstore hs hc hst hm hw hfin (htst _ _)
    intro nx W1 hs hc hst hm hw hfin hwst_t hself_t hotherk_t hothera_t
    step_c_all
    apply cpsC_branch hs hc hst hm hw hfin
    · intro nx hnew hs hc hst hm hw hfin
      have hold_ne : old ≠ 0 := by
        intro h0
        apply hdelta
        dsimp only [newVal] at hnew
        rw [h0, donate_u256_zero_add] at hnew
        exact hnew
      dsimp only [t_313a_c193] at hs
      step_c_all
      apply cpsC_tstore hs hc hst hm hw hfin (htst _ _)
      intro nx W2 hs hc hst hm hw hfin hwst_c hself_c hotherk_c hothera_c
      dsimp only [t_31a1_c193] at hs
      step_c_all
      apply cpsC_ret hs hc hst hm hw
      intro hcm hstm hmm hwm
      have hm1 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = 0 - (1 : U256) := by decide
      have hcnt_slot : Bytes.toU256 [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8,
          0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51,
          0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b] = countSlotU256 := rfl
      rw [hcnt_slot] at hself_c
      refine ⟨rfl, hcm, hstm, hmm, (by rw [hwm, hwst_c, hwst_t]),
        fun hslot_cnt => ⟨?_, fun a ha => ?_, ?_, hint, ?_, fun k hk1 hk2 => ?_⟩⟩
      · rw [hwm, hwst_c, hwst_t]
      · rw [hwm, hothera_c a ha, hothera_t a ha]
      · rw [hwm, hotherk_c slot hslot_cnt, hself_t]
      · rw [hwm, hself_c, hotherk_t countSlotU256 hslot_cnt.symm,
          ite_eq_right (not_not.mpr hnew), ite_eq_left hold_ne, U256.add_zero, hm1,
          U256.add_comm, donate_u256_sub_one_add]
      · rw [hwm, hotherk_c k hk2, hotherk_t k hk1]
    · intro nx hnew_ne hs hc hst hm hw hfin
      dsimp only [t_31a3_c193] at hs
      step_c_all
      apply cpsC_branch hs hc hst hm hw hfin
      · intro nx hold_nz hs hc hst hm hw _
        have hold_ne : old ≠ 0 := U256.eqCheck_eq_zero_iff.mp hold_nz
        dsimp only [t_31a9_c193] at hs
        apply cpsC_ret hs hc hst hm hw
        intro hcm hstm hmm hwm
        refine ⟨rfl, hcm, hstm, hmm, (by rw [hwm, hwst_t]),
          fun hslot_cnt => ⟨?_, fun a ha => ?_, ?_, hint, ?_, fun k hk1 _ => ?_⟩⟩
        · rw [hwm, hwst_t]
        · rw [hwm, hothera_t a ha]
        · rw [hwm, hself_t]
        · rw [hwm, hotherk_t countSlotU256 hslot_cnt.symm, ite_eq_left hnew_ne,
            ite_eq_left hold_ne, donate_u256_add_sub_cancel]
        · rw [hwm, hotherk_t k hk1]
      · intro nx hold_z hs hc hst hm hw hfin
        have hold0 : old = 0 := U256.eqCheck_ne_zero_iff.mp hold_z
        dsimp only [t_31aa_c193] at hs
        step_c_all
        apply cpsC_tstore hs hc hst hm hw hfin (htst _ _)
        intro nx W2 hs hc hst hm hw hfin hwst_c hself_c hotherk_c hothera_c
        apply cpsC_ret hs hc hst hm hw
        intro hcm hstm hmm hwm
        have h1 : Bytes.toU256 [0x01] = (1 : U256) := by decide
        have hcnt_slot : Bytes.toU256 [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8,
            0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51,
            0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b] = countSlotU256 := rfl
        rw [hcnt_slot] at hself_c
        refine ⟨rfl, hcm, hstm, hmm, (by rw [hwm, hwst_c, hwst_t]),
          fun hslot_cnt => ⟨?_, fun a ha => ?_, ?_, hint, ?_, fun k hk1 hk2 => ?_⟩⟩
        · rw [hwm, hwst_c, hwst_t]
        · rw [hwm, hothera_c a ha, hothera_t a ha]
        · rw [hwm, hotherk_c slot hslot_cnt, hself_t]
        · rw [hwm, hself_c, hotherk_t countSlotU256 hslot_cnt.symm,
            ite_eq_left hnew_ne, ite_eq_right (not_not.mpr hold0), U256.sub_zero, h1, U256.add_comm]
        · rw [hwm, hotherk_c k hk2, hotherk_t k hk1]

private theorem donate_deltaPre_eq (m : Memory) (target tok : U256) :
    (((m.write 0 (target &&& mask160).toBytes).write 0x20
        (tok &&& mask160).toBytes).read 0 0x40).1 =
      V4.deltaPre target.toAddress tok.toAddress := by
  rw [clear_delta_preimage]
  unfold V4.deltaPre Blanc.Chain.addrWord
  rw [← mask160_and_toAddress_toU256, ← mask160_and_toAddress_toU256]

private theorem c129_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {tok delta target retAddr : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_30f0_c129 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: delta :: target :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (htst : ∀ H' w, O.tstore H' w) :
    SpineC O (fun _ => False) (fun Hm m =>
      m.start.context = ctx ∧ m.start.state.stack = rest ∧
        (∀ j, 0x40 ≤ j → m.start.state.memory.byteAt j = mem.byteAt j) ∧
        m.start.state.world.state = W.state ∧
        (((Bytes.toU256 [0x0f]).signextend delta ≠ 0 → deltaSlotU256 target tok ≠ countSlotU256) →
          DonateTStoreStep ctx.recipient (deltaSlotU256 target tok)
            ((Bytes.toU256 [0x0f]).signextend delta) W m.start.state.world) ∧
        (∀ x ∈ H, x ∈ Hm) ∧
        ((Bytes.toU256 [0x0f]).signextend delta ≠ 0 →
          V4.deltaPre target.toAddress tok.toAddress ∈ Hm))
      H nd (some mid) := by
  dsimp only [t_30f0_c129] at hs
  step_c_all
  simp only [List.set] at hst
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx hse_nz hs hc hst hm hw hfin
    have hse_ne : (Bytes.toU256 [0x0f]).signextend delta ≠ 0 := U256.eqCheck_eq_zero_iff.mp hse_nz
    dsimp only [t_30fd_c129] at hs
    step_c_all
    have h0 : (Bytes.toU256 []).toNat = 0 := by decide
    have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
    have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
    simp only [List.set] at hst
    apply cpsC_keccak256 hs hc hst hm hw hfin
    intro nx hs hc hst hm hw hfin
    have hkeccak_eq : ∀ b : Bytes, keccakBytes b = b.keccak := fun _ => rfl
    rw [h0, h20, h40, hmask, hand_eq target mask160, hand_eq tok mask160,
      hkeccak_eq, donate_deltaSlot_keccak] at hst
    rw [h0, h20, hmask, hand_eq target mask160, hand_eq tok mask160] at hm
    have hpre_eq :
        (((mem.write 0 (target &&& mask160).toBytes).write 0x20
            (tok &&& mask160).toBytes).read 0 0x40).1 =
          V4.deltaPre target.toAddress tok.toAddress :=
      donate_deltaPre_eq mem target tok
    rw [h0, h20, h40, hmask, hand_eq target mask160, hand_eq tok mask160, hpre_eq]
    step_c_all
    apply cpsC_jump hs hc hst hm hw hfin
    intro nx g hg hs hc hst hm hw hfin
    have hcert193 : cert.prog[193]? = some t_3126_c193 := rfl
    rw [hcert193] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have h193 := c193_spine (O := O) (H := H ++ [V4.deltaPre target.toAddress tok.toAddress])
      hse_ne hs hc hst hm hw hfin htst
    refine ⟨?_, h193.2.1, h193.2.2⟩
    obtain ⟨Hm, hHist, hQ⟩ := h193.1
    refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
    obtain ⟨rfl⟩ := Option.some.inj hm_eq
    obtain ⟨rfl, hcm, hstm, hmm, hwst, hstep⟩ := hQ _ rfl
    refine ⟨hcm, hstm, fun j hj => ?_, hwst, fun h => hstep (h hse_ne),
      fun x hx => List.mem_append_left _ hx,
      fun _ => List.mem_append_right _ (by simp only [List.mem_singleton])⟩
    rw [hmm j]
    have hj2 : 0x20 + 32 ≤ j := by omega
    have hj1 : 0 + 32 ≤ j := by omega
    exact (Memory.byteAt_write_of_ge hj2).trans (Memory.byteAt_write_of_ge hj1)
  · intro nx hwz hs hc hst hm hw hfin
    have hse0 : (Bytes.toU256 [0x0f]).signextend delta = 0 := U256.eqCheck_ne_zero_iff.mp hwz
    dsimp only [t_31f3_c129] at hs
    step_c_all
    apply cpsC_ret hs hc hst hm hw
    intro hcm hstm hmm hwm
    refine ⟨hcm, hstm, fun j _ => hmm j, congrArg World.state hwm, fun _ => ?_,
      fun _ hx => hx, fun hne => absurd hse0 hne⟩
    rw [hwm, hse0]
    exact donate_tstore_step_refl _ _ _

private theorem c157_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {keyPtr a₀ a₁ target retAddr : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (ha₀ : a₀.toNat < 2 ^ 127) (ha₁ : a₁.toNat < 2 ^ 127)
    (hkey40 : 0x40 ≤ keyPtr.toNat ∧ keyPtr.toNat + 0x40 < 2 ^ 64)
    (hs : SFunc.RunSpine cert nd t_3652_c157 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = keyPtr :: donatePackedDelta a₀ a₁ :: target :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (htst : ∀ H' w, O.tstore H' w) :
    SpineC O (fun _ => False) (fun Hm m =>
      let c0 := mem.wordAt keyPtr.toNat
      let c1 := mem.wordAt (keyPtr.toNat + 0x20)
      m.start.context = ctx ∧ m.start.state.stack = rest ∧
        (∀ j, 0x40 ≤ j → m.start.state.memory.byteAt j = mem.byteAt j) ∧
        m.start.state.world.state = W.state ∧
        ((0 - a₀ ≠ 0 → deltaSlotU256 target c0 ≠ countSlotU256) →
          (0 - a₁ ≠ 0 → deltaSlotU256 target c1 ≠ countSlotU256) →
          ∃ w1 : World,
            DonateTStoreStep ctx.recipient (deltaSlotU256 target c0) (0 - a₀) W w1 ∧
            DonateTStoreStep ctx.recipient (deltaSlotU256 target c1) (0 - a₁) w1 m.start.state.world) ∧
        (∀ x ∈ H, x ∈ Hm) ∧
        (0 - a₀ ≠ 0 → V4.deltaPre target.toAddress c0.toAddress ∈ Hm) ∧
        (0 - a₁ ≠ 0 → V4.deltaPre target.toAddress c1.toAddress ∈ Hm))
      H nd (some mid) := by
  have hpow64 : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have h20_n : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
  have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  have hslot0_mask :
      deltaSlotU256 target (mem.wordAt keyPtr.toNat &&& mask160) =
        deltaSlotU256 target (mem.wordAt keyPtr.toNat) := by
    unfold deltaSlotU256; rw [donate_and_mask160_idem]
  have hslot1_mask :
      deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20) &&& mask160) =
        deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20)) := by
    unfold deltaSlotU256; rw [donate_and_mask160_idem]
  have htoAddr_mask : ∀ x : U256, (x &&& mask160).toAddress = x.toAddress := fun x => by
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  have hse_sar :
      (Bytes.toU256 [0x0f]).signextend
          ((donatePackedDelta a₀ a₁).arithmeticShiftRight (Bytes.toU256 [0x80]).toNat) = 0 - a₀ := by
    rw [donate_packed_delta_sar ha₀ ha₁, h0f, clear_neg_signextend ha₀]
  have hse_se :
      (Bytes.toU256 [0x0f]).signextend
          ((Bytes.toU256 [0x0f]).signextend (donatePackedDelta a₀ a₁)) = 0 - a₁ := by
    rw [donate_packed_delta_low ha₀ ha₁, h0f, clear_neg_signextend ha₁]
  dsimp only [t_3652_c157] at hs
  step_c_all
  simp only [List.set] at hst
  rw [hmask, hand_eq] at hst
  have hcert129 : cert.prog[129]? = some t_30f0_c129 := rfl
  apply cpsC_callNext_ret (Qk := fun Hm _ mid1 =>
    mid1.start.context = ctx ∧
      mid1.start.state.stack = (keyPtr :: Bytes.toU256 [0x20] :: mask160 ::
        donatePackedDelta a₀ a₁ :: target :: Bytes.toU256 [0x31, 0xa1] :: retAddr :: rest) ∧
      (∀ j, 0x40 ≤ j → mid1.start.state.memory.byteAt j = mem.byteAt j) ∧
      mid1.start.state.world.state = W.state ∧
      ((0 - a₀ ≠ 0 → deltaSlotU256 target (mem.wordAt keyPtr.toNat) ≠ countSlotU256) →
        DonateTStoreStep ctx.recipient (deltaSlotU256 target (mem.wordAt keyPtr.toNat)) (0 - a₀)
          W mid1.start.state.world) ∧
      (∀ x ∈ H, x ∈ Hm) ∧
      (0 - a₀ ≠ 0 → V4.deltaPre target.toAddress (mem.wordAt keyPtr.toNat).toAddress ∈ Hm))
    hs hc hst hm hw hfin
  · intro nx1 g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
    rw [hcert129] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateNoCF_noCallFin_ok hs1
        (entry_noCallFin_of_mask donateNoCF_noCallFin_ok (by decide +kernel) hcert129) hfin1)
    | some mid1 =>
      have h129 := c129_spine (O := O) (H := H) hs1 hc1 hst1 hm1 hw1 hfin1 htst
      refine ⟨?_, h129.2.1, h129.2.2⟩
      obtain ⟨Hm, hHist, hQ⟩ := h129.1
      refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
      obtain ⟨rfl⟩ := Option.some.inj hm_eq
      obtain ⟨hcm, hstm, hmm, hwst, hstep, hsub, hpre⟩ := hQ _ rfl
      rw [hslot0_mask, hse_sar] at hstep
      rw [hse_sar, htoAddr_mask] at hpre
      exact ⟨hcm, hstm, hmm, hwst, hstep, hsub, hpre⟩
  · intro _ mid1 Hm e he _ _ _ hstk hmctx ⟨hcm, hstm, hmm₁, hwst1, hstep0, hsub1, hpre0⟩ hmexit hs2
    dsimp only [t_3681_c157] at hs2
    have hs := hs2
    have hc := hcm
    have hst := hstm
    have hm : mid1.start.state.memory.ByteEq mid1.start.state.memory := Memory.byteEq_refl _
    have hw : mid1.start.state.world = mid1.start.state.world := rfl
    have hfin := hmexit
    step_c_all
    simp only [List.set] at hst
    have hkey20_nat : (keyPtr + Bytes.toU256 [0x20]).toNat = keyPtr.toNat + 0x20 := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h20_n]; omega), h20_n]
    have hk20_eq : mid1.start.state.memory.wordAt (keyPtr.toNat + 0x20) =
        mem.wordAt (keyPtr.toNat + 0x20) :=
      Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => hmm₁ j (by omega))
    rw [hkey20_nat, hk20_eq, hand_eq] at hst
    apply cpsC_callNext_ret (Qk := fun Hm2 _ mid2 =>
      mid2.start.context = ctx ∧
        mid2.start.state.stack = (retAddr :: rest) ∧
        (∀ j, 0x40 ≤ j → mid2.start.state.memory.byteAt j = mem.byteAt j) ∧
        mid2.start.state.world.state = mid1.start.state.world.state ∧
        ((0 - a₁ ≠ 0 → deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256) →
          DonateTStoreStep ctx.recipient (deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20)))
            (0 - a₁) mid1.start.state.world mid2.start.state.world) ∧
        (∀ x ∈ Hm, x ∈ Hm2) ∧
        (0 - a₁ ≠ 0 →
          V4.deltaPre target.toAddress (mem.wordAt (keyPtr.toNat + 0x20)).toAddress ∈ Hm2))
      hs hc hst hm hw hfin
    · intro nx2 g endK hg hs3 hc3 hst3 hm3 hw3 hfin3
      rw [hcert129] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      cases endK with
      | none =>
        exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateNoCF_noCallFin_ok hs3
          (entry_noCallFin_of_mask donateNoCF_noCallFin_ok (by decide +kernel) hcert129) hfin3)
      | some mid2 =>
        have h129 := c129_spine (O := O) (H := Hm) hs3 hc3 hst3 hm3 hw3 hfin3 htst
        refine ⟨?_, h129.2.1, h129.2.2⟩
        obtain ⟨Hm2, hHist2, hQ2⟩ := h129.1
        refine ⟨Hm2, hHist2, fun m hm_eq => ?_⟩
        obtain ⟨rfl⟩ := Option.some.inj hm_eq
        obtain ⟨hcm2, hstm2, hmm2, hwst2, hstep1, hsub2, hpre1⟩ := hQ2 _ rfl
        rw [hslot1_mask, hse_se] at hstep1
        rw [hse_se, htoAddr_mask] at hpre1
        exact ⟨hcm2, hstm2, fun j hj => (hmm2 j hj).trans (hmm₁ j hj), hwst2, hstep1, hsub2, hpre1⟩
    · intro _ mid2 Hm2 e2 he2 _ _ _ hstk2 hmctx2 ⟨hcm2, hstm2, hmm₂, hwst2, hstep1, hsub2, hpre1⟩ hmexit2 hs4
      dsimp only [t_31a1_c157] at hs4
      have hs := hs4
      have hc := hcm2
      have hst := hstm2
      have hm : mid2.start.state.memory.ByteEq mid2.start.state.memory := Memory.byteEq_refl _
      have hw : mid2.start.state.world = mid2.start.state.world := rfl
      have hfin := hmexit2
      step_c_all
      apply cpsC_ret hs hc hst hm hw
      intro hcm3 hstm3 hmm3 hwm3
      exact ⟨hcm3, hstm3, fun j hj => (hmm3 j).trans (hmm₂ j hj),
        (congrArg World.state hwm3).trans (hwst2.trans hwst1),
        fun hs0 hs1 => ⟨mid1.start.state.world, hstep0 hs0, by rw [hwm3]; exact hstep1 hs1⟩,
        fun x hx => hsub2 x (hsub1 x hx), fun h0 => hsub2 _ (hpre0 h0), hpre1⟩

private theorem donate_body_step1 [BackwardNoCF P] {nd : Frame.Run.Node} {ctx : CallContext}
    {base L x₆ x₂ x₃ x₄ a₁ a₀ x₅ dlt c20 x₇ : U256} {rest : List U256}
    {mem : Memory} {W W1 : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    (hsst : ∀ w, O.sstore H w) (hL : L ≠ 0)
    (hs : SFunc.RunSpine cert nd t_2826_c38 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = base :: L :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ ::
      dlt :: c20 :: x₇ :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W1)
    (hfin : nd.exit = .ok (.finished out sf))
    (hg1 : sget W1 ctx.recipient (base + 1) = sget W ctx.recipient (base + 1) + (a₀ <<< 128) / L)
    (hother0 : ∀ x, x ≠ base + 1 → sget W1 ctx.recipient x = sget W ctx.recipient x)
    (htr0 : W1.transientStorage = W.transientStorage)
    (hacct0 : ∀ a, a ≠ ctx.recipient → W1.state.get a = W.state.get a)
    (hbal0 : ∀ a, (W1.state.get a).balance = (W.state.get a).balance)
    (k : ∀ nx d₀ d₁ (W2 : World), SFunc.RunSpine cert nx t_282c_c39 none →
      nx.start.context = ctx →
      nx.start.state.stack = d₀ :: d₁ :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ ::
        dlt :: c20 :: x₇ :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W2 →
      nx.exit = .ok (.finished out sf) →
      DonationGrowth ctx.recipient base a₀ a₁ L W W2 → SpineC O P Q H nx none) :
    SpineC O P Q H nd none := by
  have hgrowth_of : ∀ (W2 : World),
      sget W2 ctx.recipient (base + 2) = sget W1 ctx.recipient (base + 2) + (a₁ <<< 128) / L →
      (∀ x, x ≠ base + 2 → sget W2 ctx.recipient x = sget W1 ctx.recipient x) →
      W2.transientStorage = W1.transientStorage →
      (∀ a, a ≠ ctx.recipient → W2.state.get a = W1.state.get a) →
      (∀ a, (W2.state.get a).balance = (W1.state.get a).balance) →
      DonationGrowth ctx.recipient base a₀ a₁ L W W2 := by
    intro W2 h2 ho2 htr2 hacct2 hbal2
    refine ⟨?_, ?_, ?_, htr2.trans htr0, fun a ha => (hacct2 a ha).trans (hacct0 a ha),
      fun a => (hbal2 a).trans (hbal0 a)⟩
    · rw [ho2 (base + 1) donate_spine_offset_one_ne_two]; exact hg1
    · rw [h2, hother0 (base + 2) donate_spine_offset_two_ne_one]
    · intro x hx1 hx2
      rw [ho2 x hx2, hother0 x hx1]
  dsimp only [t_2826_c38] at hs
  step_c_all
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx ha₁0 hs hc hst hm hw hfin
    dsimp only [t_282c_c39] at hs
    have hg := hgrowth_of W1 (by rw [ha₁0, donate_spine_zero_div hL, U256.add_zero])
      (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ => rfl)
    exact k nx base L W1 hs hc hst hm hw hfin hg
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_28f2_c38] at hs
    step_c_all
    simp only [List.set] at hst
    apply cpsC_sstore hs hc hst hm hw hfin (hsst _)
    intro nx W2 hs hc hst hm hw hfin htr2 hval2 ho2 hacct2 hbal2
    rw [show Bytes.toU256 [0x02] = 2 from rfl, @U256.add_comm 2 base] at hval2 ho2
    rw [show (Bytes.toU256 [0x80]).toNat = 128 by decide] at hval2
    step_c_all
    apply cpsC_jump hs hc hst hm hw hfin
    intro nx g hg_j hs hc hst hm hw hfin
    have hcert39 : cert.prog[39]? = some t_282c_c39 := rfl
    rw [hcert39] at hg_j
    obtain ⟨rfl⟩ := Option.some.inj hg_j
    exact k nx x₇ x₇ W2 hs hc hst hm hw hfin (hgrowth_of W2 hval2 ho2 htr2 hacct2 hbal2)

private theorem donate_body_spine [BackwardNoCF P] {nd : Frame.Run.Node} {ctx : CallContext}
    {x₀ x₁ x₂ x₃ x₄ a₁ a₀ x₅ base x₆ x₇ : U256} {rest : List U256}
    {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    (hsst : ∀ w, O.sstore H w)
    (hs : SFunc.RunSpine cert nd t_27cf_c37 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
      x₆ :: x₇ :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx d₀ d₁ (W' : World), SFunc.RunSpine cert nx t_282c_c39 none →
      nx.start.context = ctx →
      nx.start.state.stack = d₀ :: d₁ :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ ::
        donatePackedDelta a₀ a₁ :: Bytes.toU256 [0x20] :: x₇ :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W' →
      nx.exit = .ok (.finished out sf) →
      let L := (sget W ctx.recipient (base + 3)).and mask128W
      L ≠ 0 → a₀.toNat < 2 ^ 127 → a₁.toNat < 2 ^ 127 →
      DonationGrowth ctx.recipient base a₀ a₁ L W W' → SpineC O P Q H nx none) :
    SpineC O P Q H nd none := by
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask128W := rfl
  have hcert128 : cert.prog[128]? = some t_30aa_c128 := rfl
  dsimp only [t_27cf_c37] at hs
  step_c_all
  simp only [List.set] at hst
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx hL_nz hs hc hst hm hw hfin
    set L := (sget W ctx.recipient (base + 3)).and mask128W
    have hL : L ≠ 0 := by
      rw [hmask, show base + Bytes.toU256 [0x03] = base + 3 from rfl] at hL_nz
      exact U256.eqCheck_eq_zero_iff.mp hL_nz
    dsimp only [t_27f0_c37] at hs
    step_c_all
    simp only [List.set] at hst
    rw [hmask, show base + Bytes.toU256 [0x03] = base + 3 from rfl] at hst
    apply cpsC_callNext_ret (Qk := fun Hm _ m =>
      Hm = H ∧ a₀.toNat < 2 ^ 127 ∧ m.start.context = ctx ∧
        m.start.state.stack = a₀ :: L :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
          Bytes.toU256 [0x20] :: x₇ :: rest ∧
        m.start.state.memory.ByteEq mem ∧ m.start.state.world = W)
      hs hc hst hm hw hfin
    · intro nx1 g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
      rw [hcert128] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      cases endK with
      | none =>
        exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs1
          (entry_noCallFin_of_mask donateQuiet_noCallFin_ok (by decide +kernel) hcert128) hfin1)
      | some mid1 =>
        have h128 := c128_spine (O := O) (H := H) hs1 hc1 hst1 hm1 hw1 hfin1
        refine ⟨?_, h128.2.1, h128.2.2⟩
        obtain ⟨Hm, hHist, hQ⟩ := h128.1
        refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
        obtain ⟨rfl⟩ := Option.some.inj hm_eq
        exact hQ _ rfl
    · intro _ mid1 Hm1 e1 _ _ _ _ _ hmctx1 ⟨hHm1, ha₀, hcm1, hstm1, hmm1, hwm1⟩ hmexit1 hs2
      rw [hHm1]
      dsimp only [t_27fb_c37] at hs2
      have hs := hs2
      have hc := hcm1
      have hst := hstm1
      have hm := hmm1
      have hw := hwm1
      have hfin := hmexit1
      step_c_all
      have h0_u : Bytes.toU256 [] = (0 : U256) := rfl
      rw [h0_u] at hst
      apply cpsC_callNext_ret (Qk := fun Hm2 _ m =>
        Hm2 = H ∧ a₁.toNat < 2 ^ 127 ∧ m.start.context = ctx ∧
          m.start.state.stack = a₁ :: (0 - a₀) :: L :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ ::
            x₅ :: base :: Bytes.toU256 [0x20] :: x₇ :: rest ∧
          m.start.state.memory.ByteEq mem ∧ m.start.state.world = W)
        hs hc hst hm hw hfin
      · intro nx2 g endK hg hs3 hc3 hst3 hm3 hw3 hfin3
        rw [hcert128] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        cases endK with
        | none =>
          exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs3
            (entry_noCallFin_of_mask donateQuiet_noCallFin_ok (by decide +kernel) hcert128) hfin3)
        | some mid2 =>
          have h128 := c128_spine (O := O) (H := H) hs3 hc3 hst3 hm3 hw3 hfin3
          refine ⟨?_, h128.2.1, h128.2.2⟩
          obtain ⟨Hm2, hHist2, hQ2⟩ := h128.1
          refine ⟨Hm2, hHist2, fun m hm_eq => ?_⟩
          obtain ⟨rfl⟩ := Option.some.inj hm_eq
          exact hQ2 _ rfl
      · intro _ mid2 Hm2 e2 _ _ _ _ _ hmctx2 ⟨hHm2, ha₁, hcm2, hstm2, hmm2, hwm2⟩ hmexit2 hs4
        rw [hHm2]
        dsimp only [t_2806_c37] at hs4
        have hs := hs4
        have hc := hcm2
        have hst := hstm2
        have hm := hmm2
        have hw := hwm2
        have hfin := hmexit2
        step_c_all
        simp only [List.set] at hst
        have h0_eq : Bytes.toU256 [] = (0 : U256) := rfl
        have hmask128 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask128W := rfl
        have hpkt : ((0 - a₀) <<< (Bytes.toU256 [0x80]).toNat).or
            (mask128W.and (0 - a₁)) = donatePackedDelta a₀ a₁ := rfl
        rw [h0_eq, hmask128, hpkt] at hst
        apply cpsC_branch hs hc hst hm hw hfin
        · intro nx ha₀0 hs hc hst hm hw hfin
          exact donate_body_step1 hsst hL hs hc hst hm hw hfin
            (by rw [ha₀0, donate_spine_zero_div hL, U256.add_zero])
            (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ => rfl)
            fun nx d₀ d₁ W2 hs' hc' hst' hm' hw' hfin' hg =>
              k nx d₀ d₁ W2 hs' hc' hst' hm' hw' hfin' hL ha₀ ha₁ hg
        · intro nx _ hs hc hst hm hw hfin
          dsimp only [t_2907_c37] at hs
          step_c_all
          simp only [List.set] at hst
          apply cpsC_sstore hs hc hst hm hw hfin (hsst _)
          intro nx W1 hs hc hst hm hw hfin htr1 hval1 ho1 hacct1 hbal1
          rw [show Bytes.toU256 [0x01] = 1 from rfl] at hval1 ho1
          rw [show (Bytes.toU256 [0x80]).toNat = 128 by decide] at hval1
          step_c_all
          apply cpsC_jump hs hc hst hm hw hfin
          intro nx g hg_j hs hc hst hm hw hfin
          have hcert38 : cert.prog[38]? = some t_2826_c38 := rfl
          rw [hcert38] at hg_j
          obtain ⟨rfl⟩ := Option.some.inj hg_j
          exact donate_body_step1 hsst hL hs hc hst hm hw hfin hval1 ho1 htr1 hacct1 hbal1
            fun nx d₀ d₁ W2 hs' hc' hst' hm' hw' hfin' hg =>
              k nx d₀ d₁ W2 hs' hc' hst' hm' hw' hfin' hL ha₀ ha₁ hg
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_291b_c37] at hs
    step_c_all
    exact cpsC_last_revert hs hfin

/-! ### 3b. Hook helper (`c139`), packet encoders (`c44`/`c194`/`c137`/`c138`), `afterDonate`, `beforeDonate`, entry, and dispatch -/

private theorem hashedAt_of_ne {w : Frame.Run.Node}
    (h : w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .keccak256))) :
    hashedAt? (bare w) = none := by
  have hn := nodeHash_of_ne h
  unfold nodeHash at hn
  cases hh : hashedAt? (bare w) with
  | none => rfl
  | some _ => rw [hh] at hn; cases hn

private theorem nodeSpawn_eq_none_of_finish (w : Frame.Run.Node) (hf : IsFinishNode w = true) :
    nodeSpawn w = none := by
  rcases w with ⟨r, o, run⟩
  cases run with
  | halt _ => rfl
  | next _ _ | callDone _ _ _ _ | callRan _ _ _ _ _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
    simp only [IsFinishNode, Frame.Run.Node.head] at hf; cases hf

private theorem donate_accessDelegation_stack (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.stack = s.stack := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem donate_charge_stack {pre post : Frame.State} {cost : Nat}
    (h : pre.chargeGas cost = .ok post) : post.stack = pre.stack := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at h
  split at h
  · cases h
  · rename_i m hc
    have hs := Except.ok.inj h
    subst hs
    split at hc
    · cases hc
    · have hm := Except.ok.inj hc
      subst hm
      rfl

private theorem donate_call_done_zero {ctx : CallContext} {s s' : Frame.State}
    {g target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = g :: target :: (0 : U256) :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hd : MessageOp.step ctx s .call = .done (.ok s')) :
    s'.stack = (0 : U256) :: rest := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hd
  split at hd
  · cases hd
  · rename_i v charge
    have hsv : v.stack = rest := by
      refine (donate_charge_stack charge).trans ((donate_accessDelegation_stack _ _ _).trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hpush_stk : ∀ {pre post : Frame.State}, pre.push 0 = .ok post →
        post.stack = (0 : U256) :: pre.stack := by
      intro pre post hp
      unfold Frame.State.push Frame.State.liftMachine Machine.push at hp
      by_cases hroom : pre.machine.stack.length < 1024
      · simp only [hroom, ↓reduceIte, Except.ok.injEq] at hp
        subst hp; rfl
      · simp only [hroom, ↓reduceIte, reduceCtorEq] at hp
    split at hd
    · cases hd
    · split at hd
      · simp only [MessageOp.Outcome.ofExcept, pure, Except.pure] at hd
        split at hd
        · cases hd
        · rename_i hp
          split at hp
          · cases hp
          · rename_i pushed hpush
            cases hp; cases hd
            exact (hpush_stk hpush).trans (congrArg (0 :: ·) hsv)
      · simp only [prepareCall.step] at hd
        split at hd
        · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at hd
          split at hd
          · cases hd
          · rename_i hp
            split at hp
            · cases hp
            · rename_i pushed hpush
              cases hp; cases hd
              exact (hpush_stk hpush).trans (congrArg (0 :: ·) hsv)
        · cases hd

private theorem donate_call_step_cases {nd nx : Frame.Run.Node} {ctx : CallContext}
    {g target ii sz : U256} {rest : List U256} {mem : Memory} {W : World}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)))
    (hrun : NextOp.Run ctx nd.start.state (.message .call) nx.start.state)
    (hpn : nd.parentNext = some nx) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = g :: target :: (0 : U256) :: ii :: sz :: (0 : U256) :: (0 : U256) :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hn : ctx.block.rules.stateGas = none) (hsz : sz.toNat < 2 ^ 160) :
    nx.start.state.stack = (0 : U256) :: rest ∨
      ∃ sp out gasLeft sg w' sub trail,
        IsCallNode nd = true ∧ nodeSpawn nd = some sp ∧
        sp.child.message.kind = .call ∧
        sp.child.message.context.value = 0 ∧
        sp.child.message.context.recipient = target.toAddress ∧
        sp.child.message.context.calldata = (mem.read ii.toNat sz.toNat).1 ∧
        sp.child.enteredWorld = W ∧
        sp.result = .ok (.success out gasLeft sg w' sub trail) ∧
        out.length < 2 ^ 160 ∧
        nx.start.state.stack = (1 : U256) :: rest ∧
        nx.start.state.world = w' ∧
        nx.start.state.machine.returnData = out ∧
        nx.start.state.memory.ByteEq mem := by
  rcases hsp_opt : nodeSpawn nd with _ | sp
  · left
    rcases nd with ⟨r, outNd, runNd⟩
    cases runNd with
    | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
      simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
    | callDone _ _ _ _ | callRan _ _ _ _ _ =>
      simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp_opt
    | next hstep_nd rest_nd =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
      subst hpn
      simp only at hop hst hc
      rw [step_of_next hop] at hstep_nd
      have hout := Except.ok.inj hstep_nd
      dsimp only [NextOp.step] at hout
      cases hmo : MessageOp.step r.context r.state .call with
      | spawn _ _ => rw [hmo] at hout; cases hout
      | done ex =>
        rw [hmo] at hout
        cases ex with
        | error _ => cases hout
        | ok st' =>
          simp only [MessageOp.Outcome.toStep, Step.ofHalt, Step.next.injEq] at hout
          obtain ⟨_, hst_eq⟩ := hout
          rw [hst_eq] at hmo
          exact donate_call_done_zero hst (hc ▸ hn) hmo
  · have hcall_nd : IsCallNode nd = true := by
      rcases nd with ⟨r, outNd, runNd⟩
      cases runNd <;> simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp_opt
      all_goals rfl
    obtain ⟨pending, hres, hk, htgt, hcp_stk, hcp_w⟩ :
        ∃ pending : Pending,
          resumeCaller nd.start.context.block.rules sp.child pending sp.result = .ok nx.start.state ∧
          sp.child.message.kind = .call ∧
          pending.target = .call 0 0 ∧
          sp.child.checkpoint.stack = rest ∧
          sp.child.checkpoint.world = nd.start.state.world := by
      rcases nd with ⟨r, outNd, runNd⟩
      have extract_msg : ∀ {child pend pc},
          step r = .ok (.spawn child pend pc) →
          child.message.kind = .call ∧ pend.target = .call 0 0 ∧
            child.checkpoint.stack = rest ∧ child.checkpoint.world = r.state.world := by
        intro child pend pc hs_step
        rw [step_of_next hop] at hs_step
        have hout := Except.ok.inj hs_step
        dsimp only [NextOp.step] at hout
        have hcall : MessageOp.step r.context r.state .call = .spawn child pend := by
          cases h : MessageOp.step r.context r.state .call with
          | done ex =>
            rw [h] at hout
            cases ex with
            | error e => cases e; cases hout
            | ok post => cases hout
          | spawn ch pe =>
            rw [h] at hout
            cases hout
            rfl
        obtain ⟨hk, _, _, _, _, _, _, hcpw, hcps, _, htgt⟩ :=
          message_step_spawn_eq_of_call hst (hc ▸ hn) hcall
        exact ⟨hk, htgt, hcps, hcpw⟩
      cases runNd with
      | halt _ | next _ _ =>
        simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp_opt
      | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
        simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
      | callDone hs_d _ hr_d _ =>
        simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp_opt
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
        obtain ⟨rfl⟩ := hsp_opt; obtain ⟨rfl⟩ := hpn
        obtain ⟨hk, htgt, hcp_stk, hcp_w⟩ := extract_msg hs_d
        exact ⟨_, hr_d, hk, htgt, hcp_stk, hcp_w⟩
      | callRan hs_r _ _ hr_r _ =>
        simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp_opt
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
        obtain ⟨rfl⟩ := hsp_opt; obtain ⟨rfl⟩ := hpn
        obtain ⟨hk, htgt, hcp_stk, hcp_w⟩ := extract_msg hs_r
        exact ⟨_, hr_r, hk, htgt, hcp_stk, hcp_w⟩
    obtain ⟨hrec, hval, hcd, hew⟩ := donate_hook_child hop hst hm (hc ▸ hn) hsp_opt
    obtain ⟨v, hsp_res, hres'⟩ := Blanc.Lift.resumeCaller_ok hres
    have hroom : sp.child.checkpoint.machine.stack.length < 1024 := by
      by_contra hlt
      unfold resume at hres'
      simp only [absorbMeters_stack, hlt, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hres'
      repeat' split at hres'
      all_goals simp only [Except.ok.injEq, reduceCtorEq] at hres'
    have hno_sg : nd.start.context.block.rules.stateGas = none := hc ▸ hn
    cases v with
    | revert rvOut rvGas rvSg rvTr =>
      left
      rw [Jaune.resume_failed _ _ _ _ rfl hroom (fun h => by rw [hno_sg] at h; cases h)] at hres'
      have hrm := Jaune.returnedMachine_failed_call nd.start.context.block.rules pending
        sp.child.checkpoint.machine (.revert rvOut rvGas rvSg rvTr) htgt rfl
      injection hres' with h1
      injection h1 with hs'
      rw [← hs']
      change (Jaune.returnedMachine _ _ _ _).stack = _
      rw [hrm]
      simp only [hno_sg]
      exact congrArg ((0 : U256) :: ·) hcp_stk
    | halt hReason hSg hTr =>
      left
      rw [Jaune.resume_failed _ _ _ _ rfl hroom (fun h => by rw [hno_sg] at h; cases h)] at hres'
      have hrm := Jaune.returnedMachine_failed_call nd.start.context.block.rules pending
        sp.child.checkpoint.machine (.halt hReason hSg hTr) htgt rfl
      injection hres' with h1
      injection h1 with hs'
      rw [← hs']
      change (Jaune.returnedMachine _ _ _ _).stack = _
      rw [hrm]
      simp only [hno_sg]
      exact congrArg ((0 : U256) :: ·) hcp_stk
    | success out gasLeft sg w' sub trail =>
      right
      rw [Jaune.resume_success _ _ _ _ _ _ _ _ _ hroom (fun h => by rw [hno_sg] at h; cases h)] at hres'
      injection hres' with h1
      injection h1 with hs'
      have hstk' : nx.start.state.stack = (1 : U256) :: rest := by
        rw [← hs']
        change (Jaune.returnedMachine _ pending sp.child.checkpoint.machine _).stack = _
        simp only [Jaune.returnedMachine, Jaune.finishTarget, htgt,
          Jaune.ReturnTarget.status, Jaune.absorbMeters_stack, hcp_stk]
      have hw' : nx.start.state.world = w' := by rw [← hs']
      have hrd' : nx.start.state.machine.returnData = out := by
        rw [← hs']
        change (Jaune.returnedMachine _ pending sp.child.checkpoint.machine _).returnData = _
        simp only [Jaune.returnedMachine, Jaune.finishTarget, htgt,
          Jaune.absorbMeters, hno_sg, Jaune.Frame.Result.output]
      have hout_lt : out.length < 2 ^ 160 := by
        rw [← hrd']
        exact step_call_returnData_lt hst (hc ▸ hn) hsz hrun
      have hm' : nx.start.state.memory.ByteEq mem := (step_call_zero_os hst hrun).2.trans hm
      exact ⟨sp, out, gasLeft, sg, w', sub, trail, hcall_nd, rfl, hk, hval, hrec, hcd,
        hw ▸ hew, hsp_res, hout_lt, hstk', hw', hrd', hm'⟩

section CpsCRd

variable {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {O : NodeOb} {P : Frame.Run.Node → Prop} {Q : List Bytes → Frame.Run.Node → Prop}
  {H : List Bytes} {ctx : CallContext} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
  {rd : Bytes}

private theorem word_rd {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : WordRow}
    (hf : PlainOp.family op = .word row) (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.run, PlainOp.runCore, hf, Family.run] at h
  obtain ⟨_, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, _, _, _, _, _, _, hrd⟩ := WordRow.step_ok hm
  exact hrd

private theorem memory_rd {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : MemoryRow}
    (hf : PlainOp.family op = .memory row) (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.run, PlainOp.runCore, hf, Family.run] at h
  obtain ⟨_, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, _, _, _, _, _, _, _, hrd⟩ := MemoryRow.step_ok hm
  exact hrd

private theorem shuffle_rd {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {sh : ShuffleRow}
    (hf : PlainOp.family op = .shuffle sh) (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.run, PlainOp.runCore, hf, Family.run] at h
  obtain ⟨_, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := ShuffleRow.step_ok hm
  rfl

private theorem push_rd {ctx : CallContext} {s s' : Frame.State} {bs : Bytes} {hb : bs.length ≤ 32}
    (hrun : NextOp.Run ctx s (.push bs hb) s') :
    s'.machine.returnData = s.machine.returnData := by
  cases NodeRun.of_nextOpRun hrun with
  | next _ h =>
    obtain ⟨_, hm, hst_eq⟩ := liftMachine_ok (ofHalt_next h).1
    obtain ⟨_, _, _, _, _, _, _, _, hrd⟩ := WordRow.step_ok hm
    rw [hst_eq]
    exact hrd
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

private theorem cpsC_gas [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx g, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_gas hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsC_push_rd [BackwardNoCF P] {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((push_rd hrun).trans hrd))

private theorem cpsC_dup_rd [BackwardNoCF P] {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf)) (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hm', hw'⟩ := step_dup hv' hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((shuffle_rd (op := .dup i) rfl hrun).trans hrd))

private theorem cpsC_swap_rd [BackwardNoCF P] {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf)) (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((shuffle_rd (op := .swap i) rfl hrun).trans hrd))

private theorem cpsC_pop_rd [BackwardNoCF P] {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((word_rd (op := .pop) rfl hrun).trans hrd))

private theorem cpsC_binary_rd [BackwardNoCF P] {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    {x y : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) hq hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((word_rd hf hrun).trans hrd))

private theorem cpsC_mload_rd [BackwardNoCF P] {i : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mload hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [wordAt_byteEq hmem i.toNat] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (hm'.trans hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((memory_rd (op := .mload) rfl hrun).trans hrd))

private theorem cpsC_mstore_rd [BackwardNoCF P] {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_write_of_eq hm' hmem)
        (hw'.trans hw) (hce.2.trans hfin) ((memory_rd (op := .mstore) rfl hrun).trans hrd))

private theorem cpsC_returndatasize_rd [BackwardNoCF P] {st : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .returndatasize) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf)) (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rd.length.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_returndatasize hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst, hrd] at hst'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((word_rd (op := .returndatasize) rfl hrun).trans hrd))

private theorem cpsC_returndatacopy [BackwardNoCF P] {d o sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .returndatacopy) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = d :: o :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf)) (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write d.toNat (rd.sliceD o.toNat sz.toNat 0)) →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_returndatacopy hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hrd] at hm'
    exact cpsC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_write_of_eq hm' hmem)
        (hw'.trans hw) (hce.2.trans hfin))

syntax "step_c_rd" : tactic

open Lean in
macro_rules
  | `(tactic| step_c_rd) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let hfin := mkIdent `hfin
    let hrd := mkIdent `hrd
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsC_push_rd $hs $hc $hst $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_dup_rd $hs $hc $hst rfl $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_swap_rd $hs $hc $hst rfl $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_pop_rd $hs $hc $hst $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_binary_rd (by decide) rfl $hs $hc $hst $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_mload_rd $hs $hc $hst $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_mstore_rd $hs $hc $hst $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd)
      | (apply cpsC_returndatasize_rd $hs $hc $hst $hm $hw $hfin $hrd; intro $nx $hs $hc $hst $hm $hw $hfin $hrd))

macro "step_c_rd_all" : tactic => `(tactic| repeat step_c_rd)

end CpsCRd

private theorem c44_donate_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {off len dPtr retAddr : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_306c_c44 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: dPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hdhi : dPtr.toNat < 2 ^ 210) (hlen : len.toNat < 2 ^ 100) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ ∃ endPtr : U256,
        m.start.context = ctx ∧ m.start.state.stack = endPtr :: rest ∧
        dPtr.toNat ≤ endPtr.toNat ∧ endPtr.toNat ≤ dPtr.toNat + len.toNat + 0x40 ∧
        m.start.state.memory.AgreeOn 0 dPtr.toNat mem ∧ m.start.state.world = W) H nd (some mid) := by
  dsimp only [t_306c_c44] at hs
  step_c_all
  apply cpsC_ret hs hc hst hm hw
  intro hcm hstm hmm hwm
  have hpow : (2 : Nat) ^ 210 + 2 ^ 100 + 0x40 < 2 ^ 256 := by decide
  have heq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by decide
  have h1f : Bytes.toU256 [0x1f] = (0x1f : U256) := by decide
  have h20 : Bytes.toU256 [0x20] = (0x20 : U256) := by decide
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  have hr : ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ len.toNat + 0x1f :=
    toNat_round32_lt (by omega)
  have hd20 : (dPtr + 0x20).toNat = dPtr.toNat + 0x20 := by
    rw [show (0x20 : U256) = Nat.toU256 0x20 from rfl]
    exact U256.toNat_add_toU256_of_lt (by omega)
  have hdlen1 : (dPtr + len).toNat = dPtr.toNat + len.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hdlen : (dPtr + len + Bytes.toU256 [0x20]).toNat = dPtr.toNat + len.toNat + 0x20 := by
    rw [h20, show (0x20 : U256) = Nat.toU256 0x20 from rfl,
      U256.toNat_add_toU256_of_lt (by rw [hdlen1]; omega), hdlen1]
  have hr1 : (((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + Nat.toU256 0x20).toNat =
      ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + 0x20 :=
    U256.toNat_add_toU256_of_lt (by omega)
  have hlt2 : (((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr).toNat =
      ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hr2 : (((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr + 0x20).toNat =
      ((len + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat + 0x20 := by
    rw [show (0x20 : U256) = Nat.toU256 0x20 from rfl, U256.toNat_add_toU256_of_lt (by rw [hlt2]; omega),
      hlt2]
  have hag : mid.start.state.memory.AgreeOn 0 dPtr.toNat mem := by
    refine Memory.agreeOn_of_byteEq_left hmm ?_
    refine Memory.AgreeOn.trans
      (Memory.agreeOn_write_of_ge _ 0 dPtr.toNat _ _ (by rw [hdlen]; omega)) ?_
    refine Memory.AgreeOn.trans
      (Memory.agreeOn_write_of_ge _ 0 dPtr.toNat _ _ (by rw [h20, hd20]; omega)) ?_
    exact Memory.agreeOn_write_of_ge _ 0 dPtr.toNat _ _ (le_refl _)
  refine ⟨rfl, _, hcm, hstm, ?_, ?_, hag, hwm⟩
  · rw [hand_eq, heq, h1f, h20, hr2]; omega
  · rw [hand_eq, heq, h1f, h20, hr2]; omega

private theorem c194_donate_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {a₀ a₁ dst hlen hoff ret : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_3637_c194 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a₀ :: a₁ :: dst :: Nat.toU256 0x120 :: hlen :: hoff :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hdst : dst.toNat < 2 ^ 205) (hlen_lt : hlen.toNat < 2 ^ 90) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ ∃ endPtr : U256,
        m.start.context = ctx ∧ m.start.state.stack = endPtr :: rest ∧
        dst.toNat + 0x120 ≤ endPtr.toNat ∧ endPtr.toNat ≤ dst.toNat + hlen.toNat + 0x160 ∧
        m.start.state.memory.AgreeOn 0 dst.toNat mem ∧ m.start.state.world = W) H nd (some mid) := by
  have hpow : (2 : Nat) ^ 205 + 0x200 < 2 ^ 210 := by decide
  have hpow2 : (2 : Nat) ^ 210 < 2 ^ 256 := by decide
  have hc0 : (dst + Bytes.toU256 [0xc0]).toNat = dst.toNat + 0xc0 := by
    rw [show Bytes.toU256 [0xc0] = Nat.toU256 0xc0 from rfl, U256.toNat_add_toU256_of_lt (by omega)]
  have he0 : (dst + Bytes.toU256 [0xe0]).toNat = dst.toNat + 0xe0 := by
    rw [show Bytes.toU256 [0xe0] = Nat.toU256 0xe0 from rfl, U256.toNat_add_toU256_of_lt (by omega)]
  have h100 : (dst + Bytes.toU256 [0x01, 0x00]).toNat = dst.toNat + 0x100 := by
    rw [show Bytes.toU256 [0x01, 0x00] = Nat.toU256 0x100 by decide, U256.toNat_add_toU256_of_lt (by omega)]
  have h120 : (Nat.toU256 0x120 + dst).toNat = dst.toNat + 0x120 := by
    rw [U256.add_comm, U256.toNat_add_toU256_of_lt (by omega)]
  dsimp only [t_3637_c194] at hs
  step_c_all
  simp only [List.set] at hst
  apply cpsC_jump hs hc hst hm hw hfin
  intro nx g hg hs hc hst hm hw hfin
  rw [show cert.prog[44]? = some t_306c_c44 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have h44 := c44_donate_spine (O := O) (H := H) hs hc hst hm hw hfin
    (by rw [U256.add_comm, h120]; omega) (by omega)
  refine ⟨?_, h44.2.1, h44.2.2⟩
  obtain ⟨Hm, hHist, hQ⟩ := h44.1
  refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
  obtain ⟨rfl⟩ := Option.some.inj hm_eq
  obtain ⟨rfl, endPtr, hcm, hstm, hlo, hhi, hag, hwm⟩ := hQ _ rfl
  refine ⟨rfl, endPtr, hcm, hstm, by rw [U256.add_comm, h120] at hlo; exact hlo,
    by rw [U256.add_comm, h120] at hhi; omega,
    fun j hj1 hj2 => ?_, hwm⟩
  rw [hag j hj1 (by rw [U256.add_comm, h120]; omega)]
  rw [Memory.byteAt_write_of_lt (by rw [h100]; omega),
    Memory.byteAt_write_of_lt (by rw [he0]; omega),
    Memory.byteAt_write_of_lt (by rw [hc0]; omega)]

private theorem c137_donate_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {dst caller key a₀ a₁ hoff hlen ret : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_35bc_c137 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dst :: caller :: key :: a₀ :: a₁ :: hoff :: hlen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hdst : dst.toNat < 2 ^ 205) (hlen_lt : hlen.toNat < 2 ^ 90) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ ∃ endPtr : U256,
        m.start.context = ctx ∧ m.start.state.stack = endPtr :: rest ∧
        dst.toNat + 0x120 ≤ endPtr.toNat ∧ endPtr.toNat ≤ dst.toNat + hlen.toNat + 0x160 ∧
        m.start.state.memory.AgreeOn 0 dst.toNat mem ∧ m.start.state.world = W) H nd (some mid) := by
  have hpow : (2 : Nat) ^ 205 + 0x200 < 2 ^ 256 := by decide
  have hadd_u : ∀ (base off : U256), base.toNat < 2 ^ 206 → off.toNat < 2 ^ 10 →
      (base + off).toNat = base.toNat + off.toNat := fun base off h1 h2 => by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hd20 : (dst + Bytes.toU256 [0x20]).toNat = dst.toNat + 0x20 :=
    hadd_u dst (Bytes.toU256 [0x20]) (by omega) (by decide)
  have hd40 : (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x20]).toNat = dst.toNat + 0x40 := by
    rw [hadd_u _ _ (by rw [hd20]; omega) (by decide), hd20, show (Bytes.toU256 [0x20]).toNat = 0x20 by decide]
  have hd60 : (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x40]).toNat = dst.toNat + 0x60 := by
    rw [hadd_u _ _ (by rw [hd20]; omega) (by decide), hd20, show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]
  have hd80 : (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x60]).toNat = dst.toNat + 0x80 := by
    rw [hadd_u _ _ (by rw [hd20]; omega) (by decide), hd20, show (Bytes.toU256 [0x60]).toNat = 0x60 by decide]
  have hda0 : (dst + Bytes.toU256 [0x20] + Bytes.toU256 [0x80]).toNat = dst.toNat + 0xa0 := by
    rw [hadd_u _ _ (by rw [hd20]; omega) (by decide), hd20, show (Bytes.toU256 [0x80]).toNat = 0x80 by decide]
  dsimp only [t_35bc_c137] at hs
  step_c_all
  simp only [List.set] at hst
  have h120_u : Bytes.toU256 [0x01, 0x20] = Nat.toU256 0x120 := by decide
  rw [h120_u] at hst
  have hcert194 : cert.prog[194]? = some t_3637_c194 := rfl
  apply cpsC_callNext_ret (Qk := fun Hm _ m =>
    Hm = H ∧ ∃ endPtr : U256,
      m.start.context = ctx ∧ m.start.state.stack = endPtr :: ret :: rest ∧
      dst.toNat + 0x120 ≤ endPtr.toNat ∧ endPtr.toNat ≤ dst.toNat + hlen.toNat + 0x160 ∧
      m.start.state.memory.AgreeOn 0 dst.toNat mem ∧ m.start.state.world = W)
    hs hc hst hm hw hfin
  · intro nx1 g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
    rw [hcert194] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs1
        (entry_noCallFin_of_mask donateQuiet_noCallFin_ok (by decide +kernel) hcert194) hfin1)
    | some mid1 =>
      have h194 := c194_donate_spine (O := O) (H := H) hs1 hc1 hst1 hm1 hw1 hfin1 hdst hlen_lt
      refine ⟨?_, h194.2.1, h194.2.2⟩
      obtain ⟨Hm, hHist, hQ⟩ := h194.1
      refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
      obtain ⟨rfl⟩ := Option.some.inj hm_eq
      obtain ⟨rfl, endPtr, hcm, hstm, hlo, hhi, hag, hwm⟩ := hQ _ rfl
      refine ⟨rfl, endPtr, hcm, hstm, hlo, hhi, fun j hj1 hj2 => ?_, hwm⟩
      rw [hag j hj1 hj2]
      rw [Memory.byteAt_write_of_lt (by rw [hda0]; omega),
        Memory.byteAt_write_of_lt (by rw [hd80]; omega),
        Memory.byteAt_write_of_lt (by rw [hd60]; omega),
        Memory.byteAt_write_of_lt (by rw [hd40]; omega),
        Memory.byteAt_write_of_lt (by rw [hd20]; omega),
        Memory.byteAt_write_of_lt (by omega)]
  · intro _ mid1 Hm1 e1 he1 _ _ _ hstk1 hmctx1 ⟨hHm1, endPtr, hcm1, hstm1, hlo, hhi, hag1, hwm1⟩
      hmexit1 hs2
    rw [hHm1]
    have he1' : cert.entries[194]? = some ⟨0x3637, [.unk, .unk, .unk, .unk, .unk, .unk, .ret], 1⟩ := rfl
    rw [he1'] at he1
    obtain ⟨rfl⟩ := Option.some.inj he1
    obtain ⟨ws, hws, hstm1'⟩ := hstk1
    rw [hstm1] at hstm1'
    have hcons : ws = [endPtr] := by
      cases ws with
      | nil => cases hws
      | cons a bs =>
        cases bs with
        | nil => simp only [List.singleton_append, List.cons.injEq] at hstm1'; exact congrArg (· :: []) hstm1'.1.symm
        | cons _ _ => simp only [List.length_cons] at hws; omega
    subst hcons
    dsimp only [t_364f_c137] at hs2
    have hs := hs2
    have hc := hcm1
    have hst : mid1.start.state.stack = endPtr :: ret :: rest := hstm1
    have hm := Memory.byteEq_refl mid1.start.state.memory
    have hw := hwm1
    have hfin := hmexit1
    step_c_all
    apply cpsC_ret hs hc hst hm hw
    intro hcm2 hstm2 hmm2 hwm2
    exact ⟨rfl, endPtr, hcm2, hstm2, hlo, hhi, fun j hj1 hj2 => (hmm2 j).trans (hag1 j hj1 hj2), hwm2⟩

private theorem c138_donate_spine [BackwardNoCF P]
    (hmk : donateQuietMask.getD 138 false = true := by decide +kernel)
    {nd : Frame.Run.Node} {ctx : CallContext} {ptr sz retAddr : U256} {rest : List U256}
    {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd (.callNext 138 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2e, 0x2e] :: ptr :: sz :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ mid,
      let newPtr := ptr + ((sz + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
      SFunc.RunSpine cert mid f endN →
      mid.start.context = ctx →
      mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (mem.write 0x40 newPtr.toBytes) →
      mid.start.state.world = W →
      mid.exit = .ok (.finished out sf) →
      ptr.toNat ≤ newPtr.toNat → newPtr.toNat < 2 ^ 64 →
      SpineC O P Q H mid endN) :
    SpineC O P Q H nd endN := by
  let newPtr := ptr + ((sz + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
  apply cpsC_callNext_ret (Qk := fun Hm _ mid =>
    Hm = H ∧ mid.start.context = ctx ∧ mid.start.state.stack = rest ∧
    mid.start.state.memory.ByteEq (mem.write 0x40 newPtr.toBytes) ∧
    mid.start.state.world = W ∧ ptr.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64)
    hs hc hst hm hw hfin
  · intro nx g endK hg hs' hcx' hst' hm' hw' hex'
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs'
        (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg) hex')
    | some mid =>
      have hcert138 : cert.prog[138]? = some t_2e2e_c138 := rfl
      rw [hcert138] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have h138 := (c138_spec (P := fun _ => True) hs' hcx' hst' hm').2 mid rfl
      refine ⟨cpsH_quiet_entry donateQuiet_quiet_ok hmk hcert138 hs' (fun _ hm_eq => by
          obtain ⟨rfl⟩ := Option.some.inj hm_eq
          exact ⟨rfl, hs'.end_context.1.trans hcx', h138.1, h138.2.1,
            (hs'.world_eq_of_entry donateQuiet_noWorld_ok hmk hcert138).trans hw',
            h138.2.2.1, h138.2.2.2⟩),
        (fun h => by cases h),
        (fun m hm_eq => by
          obtain ⟨rfl⟩ := Option.some.inj hm_eq
          exact SFunc.RunSpine.noCallFin_of_tree donateQuiet_noCallFin_ok hs'
            (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hcert138))⟩
  · intro _ mid Hm e he _ _ _ _ _ ⟨hHm, hcm, hstm, hmm, hwm, hlo, hhi⟩ hmexit hs2
    subst hHm
    exact k mid hs2 hcm hstm hmm hwm hmexit hlo hhi

private theorem c139_hook_halt_false {nd : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 none) (hfin : nd.exit = .ok (.finished out sf)) :
    False :=
  SFunc.RunSpine.noFin_halt_false donateNoFin_ok hs (by decide +kernel) hfin

private theorem c62_donate_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {a b cond retAddr rv : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_3f87_c62 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: cond :: retAddr :: rv :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf)) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ m.start.context = ctx ∧ m.start.state.stack = rv :: rest ∧
      m.start.state.memory.ByteEq mem ∧ m.start.state.world = W) H nd (some mid) := by
  dsimp only [t_3f87_c62] at hs
  step_c_all
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_3f8e_c62] at hs
    apply cpsC_ret hs hc hst hm hw
    intro hcm hstm hmm hwm
    exact ⟨rfl, hcm, hstm, hmm, hwm⟩
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_3d05_c62] at hs
    step_c_all
    exact cpsC_last_revert hs hfin

private theorem c139_success_c_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {a0 a1 retAddr ptr20 : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes} {rd : Bytes}
    (hs : SFunc.RunSpine cert nd t_3f3d_c139 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a0 :: a1 :: retAddr :: ptr20 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf)) (hrd : nd.start.state.machine.returnData = rd)
    (hrdlt : rd.length < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 64) :
    SpineC O (fun _ => False) (fun Hm m =>
      Hm = H ∧ m.start.context = ctx ∧ (∃ rv : U256, m.start.state.stack = rv :: rest) ∧
      m.start.state.memory.AgreeOn 0x60 (mem.wordAt 0x40).toNat mem ∧
      0x1c0 ≤ (m.start.state.memory.wordAt 0x40).toNat ∧
      (m.start.state.memory.wordAt 0x40).toNat < 2 ^ 200 ∧
      m.start.state.world = W) H nd (some mid) := by
  set fmp := mem.wordAt 0x40
  have hpow160 : (2 : Nat) ^ 160 + 0x40 < 2 ^ 200 := by decide
  have hpow200 : (2 : Nat) ^ 64 + 2 ^ 160 + 0x40 < 2 ^ 200 := by decide
  have hpow256 : (2 : Nat) ^ 200 < 2 ^ 256 := by decide
  have heq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by decide
  have h3f : Bytes.toU256 [0x3f] = (0x3f : U256) := by decide
  have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := rfl
  have h0_n : (Bytes.toU256 []).toNat = 0 := rfl
  have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
  have hrl : rd.length.toU256.toNat = rd.length := U256.toNat_toU256_of_lt (by omega)
  have hr63 : ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ rd.length + 0x3f := by
    have hle := toNat_round63_le (x := rd.length.toU256) (by rw [hrl]; omega)
    rw [hrl] at hle
    exact hle
  have hadd_fmp : (fmp + ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32))).toNat =
      fmp.toNat + ((rd.length.toU256 + 0x3f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  have hfmp20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [h20]; exact U256.toNat_add_toU256_of_lt (by omega)
  dsimp only [t_3f3d_c139] at hs
  step_c_rd_all
  simp only [List.set] at hst
  rw [h40_n] at hst hm
  apply cpsC_returndatacopy hs hc hst hm hw hfin hrd
  intro nx hs hc hst hm hw hfin
  step_c_all
  simp only [List.set] at hst
  have hag_ret : ∀ (m : Memory),
      m.ByteEq
        ((((mem.write 0x40 (fmp + (rd.length.toU256 + Bytes.toU256 [0x3f]).and
            (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0])).toBytes).write
          fmp.toNat rd.length.toU256.toBytes).write
          (fmp + Bytes.toU256 [0x20]).toNat (rd.sliceD (Bytes.toU256 []).toNat
            rd.length.toU256.toNat 0))) →
      m.AgreeOn 0x60 fmp.toNat mem ∧ 0x1c0 ≤ (m.wordAt 0x40).toNat ∧
        (m.wordAt 0x40).toNat < 2 ^ 200 := by
    intro m hm_eq
    have hag1 : m.AgreeOn 0x60 fmp.toNat mem := by
      refine Memory.agreeOn_of_byteEq_left hm_eq ?_
      refine Memory.AgreeOn.trans
        (Memory.agreeOn_write_of_ge _ 0x60 fmp.toNat _ _ (by rw [hfmp20]; omega)) ?_
      refine Memory.AgreeOn.trans
        (Memory.agreeOn_write_of_ge _ 0x60 fmp.toNat _ _ (le_refl _)) ?_
      exact Memory.agreeOn_write_of_lt _ 0x60 fmp.toNat _ _ (by rw [U256.length_toBytes])
    have hw40 : m.wordAt 0x40 =
        (fmp + (rd.length.toU256 + Bytes.toU256 [0x3f]).and
          (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0])) := by
      rw [Memory.wordAt_eq_of_byteEq hm_eq 0x40]
      rw [Memory.wordAt_write_disjoint _ 0x40 _ _ (Or.inr (by rw [hfmp20]; omega))]
      rw [Memory.wordAt_write_disjoint _ 0x40 _ _ (Or.inr (by omega))]
      exact Memory.wordAt_write_self _ 0x40 _
    rw [hw40, hand_eq, heq, h3f, hadd_fmp]
    exact ⟨hag1, by omega, by omega⟩
  have hcert62 : cert.prog[62]? = some t_3f87_c62 := rfl
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx _ hs hc hst hm hw hfin
    have h62 := c62_donate_spine (O := O) (H := H) hs hc hst hm hw hfin
    refine ⟨?_, h62.2.1, h62.2.2⟩
    obtain ⟨Hm, hHist, hQ⟩ := h62.1
    refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
    obtain ⟨rfl⟩ := Option.some.inj hm_eq
    obtain ⟨rfl, hcm, hstm, hmm, hwm⟩ := hQ _ rfl
    obtain ⟨hag, hlo, hhi⟩ := hag_ret mid.start.state.memory hmm
    exact ⟨rfl, hcm, ⟨fmp, hstm⟩, hag, hlo, hhi, hwm⟩
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_3f8f_c139] at hs
    step_c_all
    simp only [List.set] at hst
    apply cpsC_jump hs hc hst hm hw hfin
    intro nx g hg hs hc hst hm hw hfin
    rw [hcert62] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have h62 := c62_donate_spine (O := O) (H := H) hs hc hst hm hw hfin
    refine ⟨?_, h62.2.1, h62.2.2⟩
    obtain ⟨Hm, hHist, hQ⟩ := h62.1
    refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
    obtain ⟨rfl⟩ := Option.some.inj hm_eq
    obtain ⟨rfl, hcm, hstm, hmm, hwm⟩ := hQ _ rfl
    obtain ⟨hag, hlo, hhi⟩ := hag_ret mid.start.state.memory hmm
    exact ⟨rfl, hcm, ⟨fmp, hstm⟩, hag, hlo, hhi, hwm⟩

private theorem cpsC_branch_rd [BackwardNoCF P] {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hstk⟩ := List.cons.inj hwr
    exact cpsC_step_jump hop hpn
      (kz _ hw0 hs' (hce.1.trans hctx) hstk.symm (byteEq_of_eq (PopBurn.memory_eq pb) hmem)
        ((PopBurn.world_eq pb).trans hw) (hce.2.trans hfin) (pb.machine.returnData.symm.trans hrd))
  | succ d' w' hnz hop hpn pb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw', hstk⟩ := List.cons.inj hwr
    exact cpsC_step_jump hop hpn
      (knz _ (by rw [hw']; exact hnz) hs' (hce.1.trans hctx) hstk.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw)
        (hce.2.trans hfin) (pb.machine.returnData.symm.trans hrd))

private theorem cpsC_unary_rd [BackwardNoCF P] {op : PlainOp} {fn : U256 → U256} {cost : Nat}
    {x : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hrd : nd.start.state.machine.returnData = rd)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) →
      nx.start.state.machine.returnData = rd → SpineC O P Q H nx endN) :
    SpineC O P Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsC_step_next hop (fun _ hc => by cases hc) hq hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin)
        ((word_rd hf hrun).trans hrd))

private def HookC (O : NodeOb) (Pcall : Frame.Run.Node → Prop)
    (H : List Bytes) (nd : Frame.Run.Node) : Prop :=
  ∃ callNd, QuietChain nd callNd ∧ Pcall callNd ∧ (SpineHist O H callNd → SpineHist O H nd)

private theorem cpsHC_step_next {nd nx : Frame.Run.Node} {n : NextOp} {O : NodeOb}
    {Pcall : Frame.Run.Node → Prop} {H : List Bytes}
    (hop : NextOp.At nd.start.context.code nd.start.pc n) (hm : ∀ x, n ≠ .message x)
    (hq : OpQuietH (some (.next n)) = true) (hpn : nd.parentNext = some nx)
    (hrest : HookC O Pcall H nx) : HookC O Pcall H nd := by
  obtain ⟨callNd, hq_nx, hp_c, hhist_nx⟩ := hrest
  refine ⟨callNd, .step (noCF_of_next hop hm) hpn hq_nx, hp_c, fun h => ?_⟩
  exact spineHist_cons_quiet hpn
    (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; exact hq) (hhist_nx h)

private theorem cpsHC_dest {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Pcall : Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {st : List U256} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = st →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hce := Blanc.Lift.parentNext_context hpn
    have hno : NoCF nd := noCF_of_jump hop
    obtain ⟨callNd, hq_nx, hp_c, hhist_nx⟩ := k _ hs' (hce.1.trans hctx)
      ((Burn.stack_eq hb).trans hst) (byteEq_of_eq (Burn.memory_eq hb) hmem)
      ((Burn.world_eq hb).trans hw) (hce.2.trans hfin)
    exact ⟨callNd, .step hno hpn hq_nx, hp_c,
      fun h => spineHist_cons_quiet hpn (quietH_jump hop) (hhist_nx h)⟩

private theorem cpsHC_push {nd : Frame.Run.Node} {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Pcall : Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {st : List U256} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsHC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsHC_dup {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Pcall : Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {st : List U256} {v : U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hm', hw'⟩ := step_dup hv' hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsHC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsHC_swap {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Pcall : Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {x y : U256} {xs : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsHC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsHC_mload {nd : Frame.Run.Node} {i : U256} {f : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Pcall : Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mload hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [wordAt_byteEq hmem i.toNat] at hst'
    exact cpsHC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ hs' (hce.1.trans hctx) hst' (hm'.trans hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsHC_binary {nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {O : NodeOb}
    {Pcall : Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {x y : U256} {rest : List U256} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hrun
    have hce := Blanc.Lift.parentNext_context hpn
    exact cpsHC_step_next hop (fun _ hc => by cases hc) hq hpn
      (k _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

private theorem cpsHC_gas {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Pcall : Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {st : List U256} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (k : ∀ nx g, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → nx.exit = .ok (.finished out sf) → HookC O Pcall H nx) :
    HookC O Pcall H nd := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_gas hrun
    have hce := Blanc.Lift.parentNext_context hpn
    rw [hst] at hst'
    exact cpsHC_step_next hop (fun _ hc => by cases hc) rfl hpn
      (k _ _ hs' (hce.1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw) (hce.2.trans hfin))

syntax "step_hc" : tactic

open Lean in
macro_rules
  | `(tactic| step_hc) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let hfin := mkIdent `hfin
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsHC_dest $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsHC_push $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsHC_dup $hs $hc $hst rfl $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsHC_swap $hs $hc $hst rfl $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsHC_binary (by decide) rfl $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin)
      | (apply cpsHC_mload $hs $hc $hst $hm $hw $hfin; intro $nx $hs $hc $hst $hm $hw $hfin))

macro "step_hc_all" : tactic => `(tactic| repeat step_hc)

private theorem QuietChain.exit_eq {a b : Frame.Run.Node} (h : QuietChain a b) : b.exit = a.exit := by
  induction h with
  | here _ => rfl
  | step _ hpn _ ih => exact ih.trans (Blanc.Lift.parentNext_context hpn).2

private theorem c139_hook_spine {nd mid : Frame.Run.Node} {ctx : CallContext}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none)
    (hsz : (mem.wordAt dataPtr.toNat).toNat < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 64)
    (hcall_ob : ∀ callNd sp, IsCallNode callNd = true → nodeSpawn callNd = some sp →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      sp.child.message.context.recipient = target.toAddress →
      sp.child.message.context.calldata =
        (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1 →
      sp.child.enteredWorld = W → callNd.start.state.world = W → O.call H callNd) :
    SpineSegH O (fun Hm m =>
      Hm = H ∧ ∃ callNd nx0 sp hookOut gasLeft sg w' sub trail,
        QuietChain nd callNd ∧
        IsCallNode callNd = true ∧ nodeSpawn callNd = some sp ∧ callNd.parentNext = some nx0 ∧
        sp.child.message.kind = .call ∧ sp.child.message.context.value = 0 ∧
        sp.child.message.context.recipient = target.toAddress ∧
        sp.child.message.context.calldata =
          (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1 ∧
        sp.child.enteredWorld = W ∧ callNd.start.state.world = W ∧
        sp.result = .ok (.success hookOut gasLeft sg w' sub trail) ∧
        nx0.start.state.world = w' ∧ NoCF nx0 ∧ QuietChain nx0 m ∧
        m.start.context = ctx ∧ (∃ rv : U256, m.start.state.stack = rv :: rest) ∧
        m.start.state.memory.AgreeOn 0x60 (mem.wordAt 0x40).toNat mem ∧
        0x1c0 ≤ (m.start.state.memory.wordAt 0x40).toNat ∧
        (m.start.state.memory.wordAt 0x40).toNat < 2 ^ 200 ∧
        m.start.state.world = w' ∧ m.exit = .ok (.finished out sf)) H nd (some mid) := by
  have hpre : HookC O (fun callNd =>
      (SpineHist O H mid → SpineHist O H callNd) ∧
      ∃ nx0 sp hookOut gasLeft sg w' sub trail,
        IsCallNode callNd = true ∧ nodeSpawn callNd = some sp ∧ callNd.parentNext = some nx0 ∧
        sp.child.message.kind = .call ∧ sp.child.message.context.value = 0 ∧
        sp.child.message.context.recipient = target.toAddress ∧
        sp.child.message.context.calldata =
          (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1 ∧
        sp.child.enteredWorld = W ∧ callNd.start.state.world = W ∧
        sp.result = .ok (.success hookOut gasLeft sg w' sub trail) ∧
        nx0.start.state.world = w' ∧ NoCF nx0 ∧ QuietChain nx0 mid ∧
        mid.start.context = ctx ∧ (∃ rv : U256, mid.start.state.stack = rv :: rest) ∧
        mid.start.state.memory.AgreeOn 0x60 (mem.wordAt 0x40).toNat mem ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat ∧
        (mid.start.state.memory.wordAt 0x40).toNat < 2 ^ 200 ∧
        mid.start.state.world = w' ∧ mid.exit = .ok (.finished out sf)) H nd := by
    dsimp only [t_3f25_c139] at hs
    step_hc_all
    simp only [List.set] at hst
    apply cpsHC_gas hs hc hst hm hw hfin
    intro callNd g hs hc hst hm hw hfin
    cases hs with
    | @next _ nx0 _ _ _ hop hrun hpn _ hs' =>
      have hce := Blanc.Lift.parentNext_context hpn
      have h0_eq : Bytes.toU256 [] = (0 : U256) := rfl
      rw [h0_eq] at hst
      rcases donate_call_step_cases hop (hc ▸ hrun) hpn hc hst hm hw hno hsz with
        hzero | ⟨sp, hookOut, gasLeft, sg, w', sub, trail, hcall_nd, hsp, hk, hval, hrec, hcd, hew,
          hres, hout_lt, hstk0, hw0, hrd0, hm0⟩
      · exfalso
        cases hs' with
        | next _ hrun1 _ _ hs1 =>
          obtain ⟨hst1, _, _⟩ := step_unary (op := .iszero) rfl hzero hrun1
          cases hs1 with
          | next _ hrun2 _ _ hs2 =>
            obtain ⟨hst2, _, _⟩ := step_push hrun2
            rw [hst1] at hst2
            cases hs2 with
            | zero _ _ _ pb _ =>
              have hpb := pb.stack_eq; rw [hst2] at hpb
              obtain ⟨_, heq1⟩ := List.cons.inj hpb
              have h01 : (0 : U256).eqCheck 0 = 1 := by decide
              rw [h01] at heq1; cases heq1
            | succ _ _ _ _ _ _ hs_bad =>
              exact SFunc.RunSpine.noRet_some_false donateRevert_noRet_ok hs_bad (by decide +kernel)
      · have hpost : SpineC O (fun _ => False) (fun Hm m =>
            Hm = H ∧ m.start.context = ctx ∧ (∃ rv : U256, m.start.state.stack = rv :: rest) ∧
            m.start.state.memory.AgreeOn 0x60 (mem.wordAt 0x40).toNat mem ∧
            0x1c0 ≤ (m.start.state.memory.wordAt 0x40).toNat ∧
            (m.start.state.memory.wordAt 0x40).toNat < 2 ^ 200 ∧
            m.start.state.world = w') H nx0 (some mid) := by
          have hc0 := hce.1.trans hc
          have hfin0 := hce.2.trans hfin
          have hs := hs'
          have hc := hc0
          have hst := hstk0
          have hm := hm0
          have hw := hw0
          have hfin := hfin0
          have hrd := hrd0
          apply cpsC_unary_rd (by decide) rfl hs hc hst hm hw hfin hrd
          intro nx_p1 hs hc hst hm hw hfin hrd
          apply cpsC_push_rd hs hc hst hm hw hfin hrd
          intro nx_p2 hs hc hst hm hw hfin hrd
          apply cpsC_branch_rd hs hc hst hm hw hfin hrd
          · intro nx1 _ hs hc hst hm hw hfin hrd
            exact c139_success_c_spine hs hc hst hm hw hfin hrd hout_lt hfmp_lo hfmp_hi
          · intro nx1 _ _ _ _ _ _ _ _
            exact False.elim (SFunc.RunSpine.noRet_some_false donateRevert_noRet_ok ‹_› (by decide +kernel))
        obtain ⟨Hm_post, hHist_post, hQ_post⟩ := hpost.1
        obtain ⟨hHm_eq, hcm, hstm, hag, hlo, hhi, hwm⟩ := hQ_post mid rfl
        rw [hHm_eq] at hHist_post
        have hq_nx0 := hpost.2.2 mid rfl
        have hno_nx0 : NoCF nx0 := by
          cases hs' with
          | next hop1 _ _ _ _ => exact noCF_of_next hop1 (fun _ hc => by cases hc)
        have hm_ex : mid.exit = .ok (.finished out sf) := hq_nx0.exit_eq.trans (hce.2.trans hfin)
        have hOb_call : O.At H callNd := by
          refine ⟨fun hs0 => ?_, fun ht0 => ?_, fun _ => hcall_ob callNd sp hcall_nd hsp hk hval hrec hcd hew hw,
            fun hf0 => ?_⟩
          · exact False.elim (by unfold IsSStoreNode at hs0; rw [hop] at hs0; cases hs0.1)
          · exact False.elim (by unfold IsTStoreNode at ht0; rw [hop] at ht0; cases ht0)
          · exact False.elim (by obtain ⟨l, hl⟩ := isFinishNode_getOp hf0; rw [hop] at hl; cases hl)
        have hhash_none : nodeHash callNd = [] := by
          unfold nodeHash; rw [hashedAt_of_ne (by rw [hop]; intro h; cases h)]; rfl
        have hhist_call : SpineHist O H mid → SpineHist O H callNd := by
          intro hmid
          unfold SpineHist
          rw [spine_of_parentNext_some hpn, HistOk, hhash_none, List.append_nil]
          exact ⟨hOb_call, hHist_post (fun _ hm_eq => by obtain ⟨rfl⟩ := Option.some.inj hm_eq; exact hmid)⟩
        exact ⟨callNd, .here callNd,
          ⟨hhist_call, nx0, sp, hookOut, gasLeft, sg, w', sub, trail, hcall_nd, hsp, hpn, hk,
            hval, hrec, hcd, hew, hw, hres, hw0, hno_nx0, hq_nx0, hcm, hstm, hag, hlo, hhi, hwm, hm_ex⟩,
          fun h => h⟩
  obtain ⟨callNd, hq_nd, ⟨hhist_call, nx0, sp, hookOut, gasLeft, sg, w', sub, trail,
    hcall_nd, hsp, hpn, hk, hval, hrec, hcd, hew, hcw, hres, hw0, hno_nx0, hq_nx0, hcm, hstm, hag,
    hlo, hhi, hwm, hm_ex⟩, hhist_nd⟩ := hpre
  refine ⟨H, fun hend => hhist_nd (hhist_call (hend _ rfl)), fun m hm_eq => ?_⟩
  obtain ⟨rfl⟩ := Option.some.inj hm_eq
  exact ⟨rfl, callNd, nx0, sp, hookOut, gasLeft, sg, w', sub, trail, hq_nd, hcall_nd,
    hsp, hpn, hk, hval, hrec, hcd, hew, hcw, hres, hw0, hno_nx0, hq_nx0, hcm, hstm, hag, hlo, hhi, hwm, hm_ex⟩

private theorem cpsC_callNext_hook {nd : Frame.Run.Node} {kIdx : Nat} {f : SFunc}
    {O : NodeOb} {Ppost : World → Frame.Run.Node → Prop} {P : Frame.Run.Node → Prop}
    {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {ctx : CallContext} {d target dataPtr retAddr : U256}
    {rest : List U256} {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    [∀ w', BackwardNoCF (Ppost w')] [BackwardNoCF P]
    (hk139 : kIdx = 139)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none)
    (hsz : (mem.wordAt dataPtr.toNat).toNat < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 64)
    (hcall_ob : ∀ callNd sp, IsCallNode callNd = true → nodeSpawn callNd = some sp →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      sp.child.message.context.recipient = target.toAddress →
      sp.child.message.context.calldata =
        (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1 →
      sp.child.enteredWorld = W → callNd.start.state.world = W → O.call H callNd)
    (hcont : ∀ mid callNd nx0 sp hookOut gasLeft sg w' sub trail,
      IsCallNode callNd = true → nodeSpawn callNd = some sp → callNd.parentNext = some nx0 →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      sp.child.message.context.recipient = target.toAddress →
      sp.child.message.context.calldata =
        (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1 →
      sp.child.enteredWorld = W → callNd.start.state.world = W →
      sp.result = .ok (.success hookOut gasLeft sg w' sub trail) →
      nx0.start.state.world = w' → NoCF nx0 → QuietChain nx0 mid →
      mid.start.context = ctx → (∃ rv : U256, mid.start.state.stack = rv :: rest) →
      mid.start.state.memory.AgreeOn 0x60 (mem.wordAt 0x40).toNat mem →
      0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat →
      (mid.start.state.memory.wordAt 0x40).toNat < 2 ^ 200 →
      mid.start.state.world = w' → mid.exit = .ok (.finished out sf) →
      SFunc.RunSpine cert mid f none → SpineC O (Ppost w') Q H mid none)
    (hP_call : ∀ callNd nx0 sp hookOut gasLeft sg w' sub trail,
      IsCallNode callNd = true → nodeSpawn callNd = some sp → callNd.parentNext = some nx0 →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      sp.child.message.context.recipient = target.toAddress →
      sp.child.message.context.calldata =
        (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1 →
      sp.child.enteredWorld = W → callNd.start.state.world = W →
      sp.result = .ok (.success hookOut gasLeft sg w' sub trail) →
      nx0.start.state.world = w' → NoCF nx0 → Ppost w' nx0 → P callNd) :
    SpineC O P Q H nd none := by
  subst hk139
  have hcert139 : cert.prog[139]? = some t_3f25_c139 := rfl
  cases hs with
  | callHalt d' hg _ hpn pb hs' =>
    rw [hcert139] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have hce := Blanc.Lift.parentNext_context hpn
    exact False.elim (c139_hook_halt_false hs' (hce.2.trans hfin))
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 _ hs2 =>
    rw [hcert139] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have hce := Blanc.Lift.parentNext_context hpn
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq (PopBurn.memory_eq pb) hm
    have hw1 := (PopBurn.world_eq pb).trans hw
    have hex1 := hce.2.trans hfin
    have h139 := c139_hook_spine (O := O) (H := H) hs1 (hce.1.trans hc) hst1 hm1 hw1 hex1
      (hc ▸ hno) hsz hfmp_lo hfmp_hi hcall_ob
    obtain ⟨Hm, hHist1, hQ1⟩ := h139
    obtain ⟨rfl, callNd, nx0, sp, hookOut, gasLeft, sg, w', sub, trail,
      hq_nx1, hcall_nd, hsp, hpn_c, hk, hval, hrec, hcd, hew, hcw, hres, hw0, hno_nx0, hq_nx0,
      hcm, hstm, hag, hlo, hhi, hwm, hm_ex⟩ := hQ1 mid rfl
    have he' : cert.entries[139]? = some ⟨0x3f25, [.unk, .unk, .ret], 1⟩ := rfl
    rw [he'] at he
    obtain ⟨rfl⟩ := Option.some.inj he
    have hnext := hcont mid callNd nx0 sp hookOut gasLeft sg w' sub trail hcall_nd hsp
      hpn_c hk hval hrec hcd hew hcw hres hw0 hno_nx0 hq_nx0 hcm
      hstm hag hlo hhi hwm hm_ex hs2
    obtain ⟨H₂, hHist2, hQ2⟩ := hnext.1
    refine ⟨⟨H₂, fun hend => spineHist_cons_quiet hpn (quietH_jump hop) (hHist1 fun _ h => by
        obtain ⟨rfl⟩ := Option.some.inj h; exact hHist2 hend), hQ2⟩,
      fun hend => BackwardNoCF.step (noCF_of_jump hop) hpn
        (BackwardNoCF.chain hq_nx1 (hP_call callNd nx0 sp hookOut gasLeft sg w' sub trail
          hcall_nd hsp hpn_c hk hval hrec hcd hew hcw hres hw0 hno_nx0
          (BackwardNoCF.chain hq_nx0 (hnext.2.1 hend)))),
      fun _ hm_eq => by cases hm_eq⟩

private theorem mem_agreeOn_mono {m₁ m₂ : Memory} {a b a' b' : Nat}
    (h : m₁.AgreeOn a b m₂) (ha : a ≤ a') (hb : b' ≤ b) : m₁.AgreeOn a' b' m₂ :=
  fun j hj1 hj2 => h j (le_trans ha hj1) (lt_of_lt_of_le hj2 hb)

private theorem calldataWord_eq_chain (cd : Bytes) (off k : Nat) (hoff : off = 4 + 32 * k) :
    (calldataWord cd off).toNat = Blanc.Chain.calldataWord cd k := by
  rw [hoff, calldataWord, Blanc.Chain.calldataWord, List.sliceD]
  congr 2
  refine List.ext_getElem
    (by simp only [List.takeD_length, List.length_take, List.length_append, List.length_replicate]; omega)
    (fun i h1 h2 => ?_)
  rw [Jaune.Keccak.FIPS.takeD_getElem', List.getElem_take, List.getElem_append]
  rw [List.takeD_length] at h1
  split
  · rename_i h; rw [List.getD_eq_getElem _ _ h]
  · rename_i h; rw [List.getElem_replicate, List.getD_eq_default _ _ (by omega)]

private theorem calldataWord_donate_a0 (cd : Bytes) :
    (calldataWord cd 0xa4).toNat = Blanc.Chain.calldataWord cd 5 :=
  calldataWord_eq_chain cd 0xa4 5 (by decide)

private theorem calldataWord_donate_a1 (cd : Bytes) :
    (calldataWord cd 0xc4).toNat = Blanc.Chain.calldataWord cd 6 :=
  calldataWord_eq_chain cd 0xc4 6 (by decide)

private theorem segPreN_cons_parentNext {a nx m : Frame.Run.Node} {pre : Bytes}
    (hpn : a.parentNext = some nx) (hm : m ∈ Frame.Run.spine nx.run)
    (hmem : pre ∈ V4.Proof.segPreN nx m) : pre ∈ V4.Proof.segPreN a m := by
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hm
  have hlen := Blanc.Chain.spine_drop_length nx.run (by rw [List.getElem?_eq_getElem hj, hjd])
  have hle : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine nx.run).length := by omega
  unfold V4.Proof.segPreN V4.Proof.segNodes at hmem ⊢
  rw [spine_of_parentNext_some hpn, List.length_cons, Nat.succ_sub hle, Nat.succ_add,
    List.take_succ_cons, List.filterMap_cons]
  cases hashedAt? (bare a) with
  | none => exact hmem
  | some p => exact List.mem_cons_of_mem p hmem

private theorem toNat_round32_ge {x : U256} (hx : x.toNat + 32 < 2 ^ 256) :
    x.toNat ≤ ((x + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat := by
  have h1f : (0x1f : U256) = Nat.toU256 0x1f := rfl
  have hy_lt : (x + 0x1f).toNat < 2 ^ 256 := by
    rw [h1f, U256.toNat_add_toU256_of_lt (by have := @U256.toNat_lt x; omega)]; omega
  have hy_eq : (x + 0x1f).toNat = x.toNat + 0x1f := by
    rw [h1f, U256.toNat_add_toU256_of_lt (by have := @U256.toNat_lt x; omega)]
  have hand_eq : ∀ a b : U256, a &&& b = a.and b := fun _ _ => rfl
  rw [hand_eq, U256.toNat_and, U256.toNat_toU256_of_lt (by decide)]
  set y := (x + 0x1f).toNat
  have hdiv : y &&& (2 ^ 256 - 32) = (y >>> 5) <<< 5 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      show (2 ^ 256 - 32 : Nat) = 2 ^ 256 - 2 ^ 5 by decide,
      Blanc.CL.mask_gt_testBit (b := 5) (by decide)]
    by_cases h5 : 5 ≤ i
    · rw [show 5 + (i - 5) = i by omega]
      by_cases hi : i < 256
      · simp only [h5, hi, and_self, decide_true, Bool.and_true, Bool.true_and]
      · have h256 : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hy0 : y.testBit i = false := Nat.testBit_lt_two_pow (by omega)
        simp only [h5, hi, hy0, decide_true, Bool.and_false, Bool.false_and]
    · simp only [h5, false_and, decide_false, Bool.and_false, Bool.false_and]
  rw [hdiv, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Post-`c157` outcome of `PoolManager.donate`: either `afterDonate` was skipped (`m_body` is the
frame's `RETURN` node), or `afterDonate` ran (`m_body` is its `CALL` node, resuming quietly to the
frame's `RETURN` node). -/
structure DonateAfterOutcome (m_body : Frame.Run.Node) (W_after157 : World) : Prop where
  isCF : (IsCallNode m_body || IsFinishNode m_body) = true
  branch :
    (IsFinishNode m_body = true ∧ nodeSpawn m_body = none ∧ m_body.start.state.world = W_after157) ∨
    (∃ spA nxA retNd hookOut gasLeft sg w' sub trail,
      IsCallNode m_body = true ∧ nodeSpawn m_body = some spA ∧ m_body.parentNext = some nxA ∧
      spA.child.message.kind = .call ∧ spA.child.message.context.value = 0 ∧
      calldataSelector spA.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate ∧
      spA.child.enteredWorld = W_after157 ∧ m_body.start.state.world = W_after157 ∧
      spA.result = .ok (.success hookOut gasLeft sg w' sub trail) ∧
      nxA.start.state.world = w' ∧
      QuietChain nxA retNd ∧ IsFinishNode retNd = true ∧ retNd.start.state.world = w' ∧
      nodeSpawn retNd = none)

private def AfterP (W_after157 : World) (a : Frame.Run.Node) : Prop :=
  ∃ m_body : Frame.Run.Node, QuietChain a m_body ∧ DonateAfterOutcome m_body W_after157

instance {W_after157 : World} : BackwardNoCF (AfterP W_after157) :=
  inferInstanceAs (BackwardNoCF (fun a => ∃ m_body, QuietChain a m_body ∧ DonateAfterOutcome m_body W_after157))

private theorem donate_after_ret_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : U256} {rest : List U256}
    {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_288d_c40 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hO : ∀ w, IsFinishNode w = true → O.finish H w) :
    SpineC O (fun a => ∃ retNd, QuietChain a retNd ∧ IsFinishNode retNd = true ∧
      retNd.start.state.world = W ∧ nodeSpawn retNd = none) (fun _ _ => False) H nd none := by
  dsimp only [t_288d_c40] at hs
  step_c_all
  simp only [List.set] at hst
  exact cpsC_last_return hs hc ⟨_, _, _, hst⟩ hw hfin (fun hf => hO _ hf)
    (fun hf _ _ hw' _ => ⟨_, .here _, hf, hw', nodeSpawn_eq_none_of_finish _ hf⟩)

private theorem donate_after_jump_ret {nd : Frame.Run.Node} {ctx : CallContext}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : U256} {rest : List U256}
    {mem : Memory} {W : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_289f_c41 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hfin : nd.exit = .ok (.finished out sf))
    (hO : ∀ w, IsFinishNode w = true → O.finish H w) :
    SpineC O (fun a => ∃ retNd, QuietChain a retNd ∧ IsFinishNode retNd = true ∧
      retNd.start.state.world = W ∧ nodeSpawn retNd = none) (fun _ _ => False) H nd none := by
  dsimp only [t_289f_c41] at hs
  step_c_all
  apply cpsC_jump hs hc hst hm hw hfin
  intro nx g hg hs hc hst hm hw hfin
  rw [show cert.prog[40]? = some t_288d_c40 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact donate_after_ret_spine hs hc hst hm hw hfin hO

private theorem donate_after_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {d₀ d₁ x₆ x₃ x₄ a₁ a₀ len pkt c20 x₇ : U256} {rest : List U256}
    {mem : Memory} {W_growth : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_282c_c39 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d₀ :: d₁ :: x₆ :: Nat.toU256 0x120 :: x₃ :: x₄ :: a₁ :: a₀ ::
      len :: pkt :: c20 :: x₇ :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W_growth)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none)
    (hpkt : pkt = donatePackedDelta a₀ a₁)
    (ha₀ : a₀.toNat < 2 ^ 127) (ha₁ : a₁.toNat < 2 ^ 127)
    (hx₃ : x₃ = Nat.toU256 0xa0)
    (hfmp_lo : 0x140 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200)
    (hlen : len.toNat < 2 ^ 90)
    (hc20 : c20 = Bytes.toU256 [0x20])
    (htst : ∀ H' w, O.tstore H' w)
    (hO_fin : ∀ Hm w, (∀ x ∈ H, x ∈ Hm) →
      (0 - a₀ ≠ 0 → V4.deltaPre ctx.caller (mem.wordAt 0xa0).toAddress ∈ Hm) →
      (0 - a₁ ≠ 0 → V4.deltaPre ctx.caller (mem.wordAt 0xc0).toAddress ∈ Hm) →
      IsFinishNode w = true → O.finish Hm w)
    (hO_call : ∀ Hm w sp, (∀ x ∈ H, x ∈ Hm) →
      (0 - a₀ ≠ 0 → V4.deltaPre ctx.caller (mem.wordAt 0xa0).toAddress ∈ Hm) →
      (0 - a₁ ≠ 0 → V4.deltaPre ctx.caller (mem.wordAt 0xc0).toAddress ∈ Hm) →
      IsCallNode w = true → nodeSpawn w = some sp →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate →
      sp.child.enteredWorld = w.start.state.world → O.call Hm w) :
    SpineC O (fun a => ∃ W_after157,
      W_after157.state = W_growth.state ∧
      ((0 - a₀ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0) ≠ countSlotU256) →
        (0 - a₁ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0) ≠ countSlotU256) →
        ∃ W_mid,
          DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0)) (0 - a₀) W_growth W_mid ∧
          DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0)) (0 - a₁) W_mid W_after157) ∧
      AfterP W_after157 a)
      (fun _ _ => False) H nd none := by
  let : BackwardNoCF (fun a => ∃ W_after157,
      W_after157.state = W_growth.state ∧
      ((0 - a₀ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0) ≠ countSlotU256) →
        (0 - a₁ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0) ≠ countSlotU256) →
        ∃ W_mid,
          DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0)) (0 - a₀) W_growth W_mid ∧
          DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0)) (0 - a₁) W_mid W_after157) ∧
      AfterP W_after157 a) :=
    { step := fun hno' hpn ⟨W_a, hst', hs', ha'⟩ => ⟨W_a, hst', hs', BackwardNoCF.step hno' hpn ha'⟩ }
  have hpow200 : (2 : Nat) ^ 200 + 2 ^ 90 + 0x200 < 2 ^ 205 := by decide
  have hpow256 : (2 : Nat) ^ 205 < 2 ^ 256 := by decide
  dsimp only [t_282c_c39] at hs
  step_c_all
  subst hpkt hx₃ hc20
  have hcert157 : cert.prog[157]? = some t_3652_c157 := rfl
  apply cpsC_callNext_ret (Qk := fun Hm _ mid1 =>
    mid1.start.context = ctx ∧
    mid1.start.state.stack = x₆ :: Nat.toU256 0x120 :: Nat.toU256 0xa0 :: x₄ :: a₁ :: a₀ ::
      len :: donatePackedDelta a₀ a₁ :: Bytes.toU256 [0x20] :: x₇ :: rest ∧
    (∀ j, 0x40 ≤ j → mid1.start.state.memory.byteAt j = mem.byteAt j) ∧
    mid1.start.state.world.state = W_growth.state ∧
    ((0 - a₀ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0) ≠ countSlotU256) →
      (0 - a₁ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0) ≠ countSlotU256) →
      ∃ W_mid,
        DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0)) (0 - a₀) W_growth W_mid ∧
        DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0)) (0 - a₁) W_mid mid1.start.state.world) ∧
    (∀ x ∈ H, x ∈ Hm) ∧
    (0 - a₀ ≠ 0 → V4.deltaPre ctx.caller (mem.wordAt 0xa0).toAddress ∈ Hm) ∧
    (0 - a₁ ≠ 0 → V4.deltaPre ctx.caller (mem.wordAt 0xc0).toAddress ∈ Hm))
    hs hc hst hm hw hfin
  · intro nx1 g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
    rw [hcert157] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateNoCF_noCallFin_ok hs1
        (entry_noCallFin_of_mask donateNoCF_noCallFin_ok (by decide +kernel) hcert157) hfin1)
    | some mid1 =>
      have h157 := c157_spine (O := O) (H := H) ha₀ ha₁
        ⟨by decide, by decide⟩ hs1 hc1 hst1 hm1 hw1 hfin1 htst
      refine ⟨?_, h157.2.1, h157.2.2⟩
      obtain ⟨Hm, hHist, hQ⟩ := h157.1
      refine ⟨Hm, hHist, fun m hm_eq => ?_⟩
      obtain ⟨rfl⟩ := Option.some.inj hm_eq
      obtain ⟨hcm, hstm, hmm, hwst, hsteps, hsub, hpre0, hpre1⟩ := hQ _ rfl
      rw [show (Nat.toU256 0xa0).toNat = 160 by decide, show (160 + 32 : Nat) = 192 by decide] at hsteps hpre1
      rw [toAddress_toU256] at hpre0 hpre1
      exact ⟨hcm, hstm, hmm, hwst, hsteps, hsub, hpre0, hpre1⟩
  · intro _ mid1 Hm _ _ _ _ _ _ _ ⟨hcm1, hstm1, hmm1, hwst, hsteps, hsub, hpre0, hpre1⟩ hmexit1 hs2
    set W_after157 := mid1.start.state.world
    let wrap : SpineC O (AfterP W_after157) (fun _ _ => False) Hm mid1 none →
        SpineC O (fun a => ∃ W_after157,
          W_after157.state = W_growth.state ∧
          ((0 - a₀ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0) ≠ countSlotU256) →
            (0 - a₁ ≠ 0 → deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0) ≠ countSlotU256) →
            ∃ W_mid,
              DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xa0)) (0 - a₀) W_growth W_mid ∧
              DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 (mem.wordAt 0xc0)) (0 - a₁) W_mid W_after157) ∧
          AfterP W_after157 a) (fun _ _ => False) Hm mid1 none := fun h =>
      ⟨h.1, fun hend => ⟨W_after157, hwst, hsteps, h.2.1 hend⟩, h.2.2⟩
    apply wrap
    have hm1_be : mid1.start.state.memory.ByteEq mid1.start.state.memory := Memory.byteEq_refl _
    have hm1_40 : mid1.start.state.memory.wordAt 0x40 = mem.wordAt 0x40 :=
      Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => hmm1 j (by omega))
    have hm1_120 : mid1.start.state.memory.wordAt 0x120 = mem.wordAt 0x120 :=
      Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => hmm1 j (by omega))
    set fmp := mem.wordAt 0x40
    set hooks := mem.wordAt 0x120
    have hs := hs2; have hc := hcm1; have hst := hstm1
    have hm := hm1_be; have hw : mid1.start.state.world = W_after157 := rfl; have hfin := hmexit1
    dsimp only [t_2839_c39] at hs
    step_c_all
    simp only [List.set] at hst
    have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have h120_n : (Nat.toU256 0x120).toNat = 0x120 := by decide
    rw [h40_n, hm1_40] at hst hm
    have hfmp20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
      rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 from rfl,
        U256.toNat_add_toU256_of_lt (by omega)]
    rw [hfmp20] at hm
    apply cpsC_log3 hs hc hst hm hw hfin
    intro nx hs hc hst hm hw hfin
    step_c_all
    simp only [List.set] at hst
    have hw40_after : (((mid1.start.state.memory.write fmp.toNat a₀.toBytes).write (fmp.toNat + 0x20)
        a₁.toBytes).wordAt 0x40) = fmp := by
      rw [Memory.wordAt_write_disjoint _ 0x40 _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ 0x40 _ _ (Or.inr (by omega)), hm1_40]
    have hw120_after : (((mid1.start.state.memory.write fmp.toNat a₀.toBytes).write (fmp.toNat + 0x20)
        a₁.toBytes).wordAt 0x120) = hooks := by
      rw [Memory.wordAt_write_disjoint _ 0x120 _ _ (Or.inr (by omega)),
        Memory.wordAt_write_disjoint _ 0x120 _ _ (Or.inr (by omega)), hm1_120]
    rw [h120_n, hw120_after] at hst
    apply cpsC_branch hs hc hst hm hw hfin
    · intro nx _ hs hc hst hm hw hfin
      have hfin_lift := donate_after_ret_spine (O := O) (H := Hm) hs hc hst hm hw hfin
        (fun w hw_f => hO_fin Hm w hsub hpre0 hpre1 hw_f)
      refine ⟨hfin_lift.1, fun hend => ?_, hfin_lift.2.2⟩
      obtain ⟨retNd, hq_ret, hfin_r, hwr, hsp_r⟩ := hfin_lift.2.1 hend
      exact ⟨retNd, hq_ret, (by simp only [hfin_r, Bool.or_true]), Or.inl ⟨hfin_r, hsp_r, hwr⟩⟩
    · intro nx _ hs hc hst hm hw hfin
      dsimp only [t_2897_c39] at hs
      step_c_all
      apply cpsC_branch hs hc hst hm hw hfin
      · intro nx _ hs hc hst hm hw hfin
        have hfin_lift := donate_after_jump_ret (O := O) (H := Hm) hs hc hst hm hw hfin
          (fun w hw_f => hO_fin Hm w hsub hpre0 hpre1 hw_f)
        refine ⟨hfin_lift.1, fun hend => ?_, hfin_lift.2.2⟩
        obtain ⟨retNd, hq_ret, hfin_r, hwr, hsp_r⟩ := hfin_lift.2.1 hend
        exact ⟨retNd, hq_ret, (by simp only [hfin_r, Bool.or_true]), Or.inl ⟨hfin_r, hsp_r, hwr⟩⟩
      · intro nx _ hs hc hst hm hw hfin
        dsimp only [t_28a5_c39] at hs
        step_c_all
        simp only [List.set] at hst
        rw [h40_n, hw40_after] at hst hm
        have hfmp20' : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
          rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 from rfl,
            U256.toNat_add_toU256_of_lt (by omega)]
        have hfmp24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 := by
          rw [show Bytes.toU256 [0x24] = Nat.toU256 0x24 from rfl,
            U256.toNat_add_toU256_of_lt (by omega)]
        rw [hfmp20'] at hm
        set memBefore137 :=
          (((mid1.start.state.memory.write fmp.toNat a₀.toBytes).write (fmp.toNat + 0x20)
            a₁.toBytes).write (fmp.toNat + 0x20)
            (Bytes.toU256 [0xe1, 0xb4, 0xaf, 0x69, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
              0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
              0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes)
        set dst137 := fmp + Bytes.toU256 [0x24]
        have hdst137_nat : dst137.toNat = fmp.toNat + 0x24 := hfmp24
        have hcert137 : cert.prog[137]? = some t_35bc_c137 := rfl
        apply cpsC_callNext_ret (Qk := fun Hm' _ mid137 =>
          Hm' = Hm ∧ ∃ endPtr : U256,
            mid137.start.context = ctx ∧
            mid137.start.state.stack = endPtr :: fmp ::
              Bytes.toU256 [0x12, 0xaa] :: (hooks.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff])) ::
              fmp :: Bytes.toU256 [0x28, 0xe6] :: donatePackedDelta a₀ a₁ ::
              Bytes.toU256 [0x20] :: x₇ :: rest ∧
            dst137.toNat + 0x120 ≤ endPtr.toNat ∧
            endPtr.toNat ≤ dst137.toNat + len.toNat + 0x160 ∧
            mid137.start.state.memory.AgreeOn 0 dst137.toNat memBefore137 ∧
            mid137.start.state.world = W_after157)
          hs hc hst hm hw hfin
        · intro nx1 g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
          rw [hcert137] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          cases endK with
          | none =>
            exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs1
              (entry_noCallFin_of_mask donateQuiet_noCallFin_ok (by decide +kernel) hcert137) hfin1)
          | some mid137 =>
            have h137 := c137_donate_spine (O := O) (H := Hm) hs1 hc1 hst1 hm1 hw1 hfin1
              (by rw [hdst137_nat]; omega) hlen
            refine ⟨?_, h137.2.1, h137.2.2⟩
            obtain ⟨Hm', hHist, hQ⟩ := h137.1
            refine ⟨Hm', hHist, fun m hm_eq => ?_⟩
            obtain ⟨rfl⟩ := Option.some.inj hm_eq
            obtain ⟨rfl, endPtr, hcm, hstm, hlo, hhi, hag, hwm⟩ := hQ _ rfl
            exact ⟨rfl, endPtr, hcm, hstm, hlo, hhi, hag, hwm⟩
        · intro _ mid137 Hm' _ _ _ _ _ _ _ ⟨hHm', endPtr, hcm137, hstm137,
              hlo137, hhi137, hag137, hwm137⟩ hmexit137 hs_1f36
          subst hHm'
          have hbe137 : mid137.start.state.memory.ByteEq mid137.start.state.memory :=
            Memory.byteEq_refl _
          have hs := hs_1f36; have hc := hcm137; have hst := hstm137
          have hm := hbe137; have hw := hwm137; have hfin := hmexit137
          dsimp only [t_1f36_c39] at hs
          step_c_all
          have heq_sub : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] =
              Nat.toU256 (2 ^ 256 - 32) := by decide
          have hend_ge : fmp.toNat + 0x144 ≤ endPtr.toNat := by omega
          have hend_le : endPtr.toNat ≤ fmp.toNat + len.toNat + 0x184 := by omega
          have hdiff_nat : (endPtr - fmp).toNat = endPtr.toNat - fmp.toNat :=
            U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega))
          have hlenWord : ((endPtr - fmp) + Nat.toU256 (2 ^ 256 - 32)).toNat =
              endPtr.toNat - fmp.toNat - 32 := by
            rw [U256.toNat_add, U256.toNat_toU256_of_lt (by decide), hdiff_nat,
              Nat.lowBits_eq, show endPtr.toNat - fmp.toNat + (2 ^ 256 - 32) =
                2 ^ 256 + (endPtr.toNat - fmp.toNat - 32) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          apply c138_donate_spine (by decide +kernel) hs hc hst hm hw hfin
          intro mid138 _newPtr hs_12aa hc138 hst138 hm138 hw138 hfin138 h138_lo h138_hi
          set newPtr := fmp + ((endPtr - fmp + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
          have hround_ge : (endPtr - fmp).toNat ≤
              ((endPtr - fmp + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat :=
            toNat_round32_ge (by omega)
          have hround_le : ((endPtr - fmp + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤
              (endPtr - fmp).toNat + 0x1f :=
            toNat_round32_lt (by omega)
          have hnew_eq : newPtr.toNat = fmp.toNat +
              ((endPtr - fmp + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat := by
            dsimp only [newPtr]
            rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
          have hnew_lo : 0x1c0 ≤ newPtr.toNat := by omega
          set mem138 := (mid137.start.state.memory.write fmp.toNat
            (endPtr - fmp + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toBytes).write 0x40 newPtr.toBytes
          have hm138_40 : (mem138.wordAt 0x40) = newPtr := Memory.wordAt_write_self _ _ _
          have hm138_fmp : mem138.wordAt fmp.toNat =
              endPtr - fmp + Nat.toU256 (2 ^ 256 - 32) := by
            dsimp only [mem138]
            rw [Memory.wordAt_write_disjoint _ fmp.toNat 0x40 _ (Or.inl (by rw [U256.length_toBytes]; omega)),
              Memory.wordAt_write_self, heq_sub]
          have hm138_sel : (mem138.read (fmp + Bytes.toU256 [0x20]).toNat
              (mem138.wordAt fmp.toNat).toNat).1.take 4 =
              [0xe1, 0xb4, 0xaf, 0x69] := by
            rw [hm138_fmp, hfmp20']
            have hag_sel : mem138.AgreeOn (fmp.toNat + 0x20) (fmp.toNat + 0x24) memBefore137 := by
              intro j hj1 hj2
              dsimp only [mem138]
              rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
                Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
              exact hag137 j (by omega) (by rw [hdst137_nat]; exact hj2)
            have htake4 : ((mem138.read (fmp.toNat + 0x20)
                (endPtr - fmp + Nat.toU256 (2 ^ 256 - 32)).toNat).1).take 4 =
                (memBefore137.read (fmp.toNat + 0x20) 4).1 := by
              rw [show (endPtr - fmp + Nat.toU256 (2 ^ 256 - 32)).toNat =
                  4 + ((endPtr - fmp + Nat.toU256 (2 ^ 256 - 32)).toNat - 4) by rw [hlenWord]; omega,
                Memory.read_append, List.take_append_of_le_length (Nat.le_of_eq (Memory.read_length _ _ _).symm),
                List.take_of_length_le (Nat.le_of_eq (Memory.read_length _ _ _))]
              exact Memory.read_eq_of_agreeOn hag_sel
            rw [htake4]
            let b := (Bytes.toU256 [0xe1, 0xb4, 0xaf, 0x69, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
              0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
              0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes
            have hread := Memory.read_write_exact
              ((mid1.start.state.memory.write fmp.toNat a₀.toBytes).write (fmp.toNat + 0x20) a₁.toBytes)
              (fmp.toNat + 0x20) b
            have hlen_b : b.length = 4 + 28 := U256.length_toBytes _
            rw [hlen_b, Memory.read_append] at hread
            have hfirst := congrArg (List.take 4) hread
            have h4 := Memory.read_length memBefore137 (fmp.toNat + 0x20) 4
            rw [List.take_append_of_le_length (Nat.le_of_eq h4.symm),
              List.take_of_length_le (Nat.le_of_eq h4)] at hfirst
            exact hfirst.trans (by decide)
          have hsel_eq : ∀ cd : Bytes, cd.take 4 = [0xe1, 0xb4, 0xaf, 0x69] →
              calldataSelector cd = Blanc.V4.Exec.selAfterDonate := by
            intro cd htake
            unfold calldataSelector
            have hlen4 := congrArg List.length htake
            simp only [List.length_take, List.length_cons, List.length_nil] at hlen4
            rw [List.take_append_of_le_length (by omega), htake]
            decide +kernel
          have hs := hs_12aa; have hc := hc138; have hst := hst138
          have hm := hm138; have hw := hw138; have hfin := hfin138
          try dsimp only [t_12aa_c39] at hs
          step_c_all
          let RetP : World → Frame.Run.Node → Prop := fun w a =>
            ∃ retNd, QuietChain a retNd ∧ IsFinishNode retNd = true ∧
              retNd.start.state.world = w ∧ nodeSpawn retNd = none
          have : ∀ w, BackwardNoCF (RetP w) := fun _ =>
            { step := fun hno' hpn ⟨retNd, hq, hfin_r, hwr, hsp_r⟩ =>
                ⟨retNd, .step hno' hpn hq, hfin_r, hwr, hsp_r⟩ }
          apply cpsC_callNext_hook (O := O) (Ppost := RetP) (P := AfterP W_after157)
            rfl hs hc hst hm hw hfin hno
            (by rw [hm138_fmp, hlenWord]; omega)
            (by rw [hm138_40]; exact hnew_lo)
            (by rw [hm138_40]; exact h138_hi)
          · intro callNd sp hcall_nd hsp hk hval _ hcd hew hcw
            exact hO_call Hm' callNd sp hsub hpre0 hpre1 hcall_nd hsp hk hval
              (hsel_eq _ (by rw [hcd]; exact hm138_sel)) (hew.trans hcw.symm)
          · intro mid139 callNd nx0 sp hookOut gasLeft sg w' sub trail
              hcall_nd hsp hpn_c hk hval _ hcd hew hcw hres hw0 _ _ hcm139 hstm139 _ _ _ hwm139 hmex139 hs_28e6
            obtain ⟨rv, hrv⟩ := hstm139
            have hs := hs_28e6; have hc := hcm139; have hst := hrv
            have hm := Memory.byteEq_refl mid139.start.state.memory
            have hw := hwm139; have hfin := hmex139
            dsimp only [t_28e6_c39] at hs
            step_c_all
            apply cpsC_jump hs hc hst hm hw hfin
            intro nx g hg hs hc hst hm hw hfin
            rw [show cert.prog[41]? = some t_289f_c41 from rfl] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            exact donate_after_jump_ret (O := O) (H := Hm') hs hc hst hm hw hfin
              (fun w hw_f => hO_fin Hm' w hsub hpre0 hpre1 hw_f)
          · intro callNd nx0 sp hookOut gasLeft sg w' sub trail
              hcall_nd hsp hpn_c hk hval _ hcd hew hcw hres hw0 _ ⟨retNd, hq_ret, hfin_r, hwr, hsp_r⟩
            refine ⟨callNd, .here callNd, (by simp only [hcall_nd, Bool.true_or]), Or.inr ⟨sp, nx0, retNd, hookOut,
              gasLeft, sg, w', sub, trail, hcall_nd, hsp, hpn_c, hk, hval,
              hsel_eq _ (by rw [hcd]; exact hm138_sel), hew, hcw, hres, hw0, hq_ret, hfin_r,
              hwr, hsp_r⟩⟩

/-! ### 4. Complete `PoolManager.donate` spine (`beforeDonate`, `c213`, `c0` dispatch) and exports -/

/-- Outcome from `donate_body_spine` (`t_27cf_c37`) onward through `c157` and optional `afterDonate`. -/
structure DonateBodyAndAfterOutcome (m_body : Frame.Run.Node) (ctx : CallContext)
    (W_entry : World) : Prop where
  a₀Eq : (calldataWord ctx.calldata 0xa4).toNat = Blanc.Chain.calldataWord ctx.calldata 5
  a₁Eq : (calldataWord ctx.calldata 0xc4).toNat = Blanc.Chain.calldataWord ctx.calldata 6
  a₀Lt : (calldataWord ctx.calldata 0xa4).toNat < 2 ^ 127
  a₁Lt : (calldataWord ctx.calldata 0xc4).toNat < 2 ^ 127
  L_ne : (sget W_entry ctx.recipient (liftBase (V4.calldataKey ctx.calldata 0) + 3)).and mask128W ≠ 0
  worlds : ∃ wGrowth wAfter157 : World,
    DonationGrowth ctx.recipient (liftBase (V4.calldataKey ctx.calldata 0))
      (calldataWord ctx.calldata 0xa4) (calldataWord ctx.calldata 0xc4)
      ((sget W_entry ctx.recipient (liftBase (V4.calldataKey ctx.calldata 0) + 3)).and mask128W)
      W_entry wGrowth ∧
    wAfter157.state = wGrowth.state ∧
    ((0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
      deltaSlotU256 ctx.caller.toU256 (V4.calldataKey ctx.calldata 0).currency0.toU256 ≠ countSlotU256) →
      (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        deltaSlotU256 ctx.caller.toU256 (V4.calldataKey ctx.calldata 0).currency1.toU256 ≠ countSlotU256) →
      ∃ wMid,
        DonateTStoreStep ctx.recipient
          (deltaSlotU256 ctx.caller.toU256 (V4.calldataKey ctx.calldata 0).currency0.toU256)
          (0 - calldataWord ctx.calldata 0xa4) wGrowth wMid ∧
        DonateTStoreStep ctx.recipient
          (deltaSlotU256 ctx.caller.toU256 (V4.calldataKey ctx.calldata 0).currency1.toU256)
          (0 - calldataWord ctx.calldata 0xc4) wMid wAfter157) ∧
    DonateAfterOutcome m_body wAfter157

private theorem donate_body_and_after_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {x₀ x₁ x₅ off len : U256} {mem : Memory} {W_entry : World} {out : Bytes} {sf : Frame.State}
    {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_27cf_c37 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x₀ :: x₁ :: Nat.toU256 0x120 :: Nat.toU256 0xa0 ::
      off :: calldataWord ctx.calldata 0xc4 :: calldataWord ctx.calldata 0xa4 ::
      len :: liftBase (V4.calldataKey ctx.calldata 0) :: x₅ ::
      Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] :: [])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W_entry)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none)
    (hmem_c0 : (mem.wordAt 0xa0).toAddress = (V4.calldataKey ctx.calldata 0).currency0)
    (hmem_c1 : (mem.wordAt 0xc0).toAddress = (V4.calldataKey ctx.calldata 0).currency1)
    (hmem_c0_u : mem.wordAt 0xa0 = (V4.calldataKey ctx.calldata 0).currency0.toU256)
    (hmem_c1_u : mem.wordAt 0xc0 = (V4.calldataKey ctx.calldata 0).currency1.toU256)
    (hfmp_lo : 0x140 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200)
    (hlen : len.toNat < 2 ^ 90)
    (hsst : ∀ w, O.sstore H w) (htst : ∀ H' w, O.tstore H' w)
    (hO_fin : ∀ Hm w, (∀ x ∈ H, x ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ Hm) →
      IsFinishNode w = true → O.finish Hm w)
    (hO_call : ∀ Hm w sp, (∀ x ∈ H, x ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ Hm) →
      IsCallNode w = true → nodeSpawn w = some sp →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate →
      sp.child.enteredWorld = w.start.state.world → O.call Hm w) :
    SpineC O (fun a => ∃ m_body, QuietChain a m_body ∧
      DonateBodyAndAfterOutcome m_body ctx W_entry) (fun _ _ => False) H nd none := by
  apply donate_body_spine hsst hs hc hst hm hw hfin
  intro nx d₀ d₁ W_growth hs1 hc1 hst1 hm1 hw1 hfin1 L hL ha0 ha1 hgr
  dsimp only [L] at hL hgr
  have haft := donate_after_spine (O := O) (H := H) hs1 hc1 hst1 hm1 hw1 hfin1 hno rfl
    ha0 ha1 rfl hfmp_lo hfmp_hi hlen rfl htst
    (fun Hm w hsub hp0 hp1 hf => by
      rw [hmem_c0] at hp0; rw [hmem_c1] at hp1
      exact hO_fin Hm w hsub hp0 hp1 hf)
    (fun Hm w sp hsub hp0 hp1 hc' hsp hk hv hsel hew => by
      rw [hmem_c0] at hp0; rw [hmem_c1] at hp1
      exact hO_call Hm w sp hsub hp0 hp1 hc' hsp hk hv hsel hew)
  refine ⟨haft.1, fun hend => ?_, haft.2.2⟩
  obtain ⟨W_after157, hwst, htstore, m_body, hq, ha_out⟩ := haft.2.1 hend
  rw [hmem_c0_u, hmem_c1_u] at htstore
  exact ⟨m_body, hq, ⟨calldataWord_donate_a0 _, calldataWord_donate_a1 _,
    ha0, ha1, hL, W_growth, W_after157, hgr, hwst, htstore, ha_out⟩⟩

private theorem donate_before_cont_spine {O : NodeOb} {H : List Bytes}
    {nd : Frame.Run.Node} {ctx : CallContext}
    {rv off len x₅ : U256} {mem : Memory} {W_B : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_2994_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = rv :: Nat.toU256 0x120 :: Nat.toU256 0xa0 :: off ::
      calldataWord ctx.calldata 0xc4 :: calldataWord ctx.calldata 0xa4 :: len ::
      liftBase (V4.calldataKey ctx.calldata 0) :: x₅ ::
      Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] :: [])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W_B)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none)
    (hmem_c0 : (mem.wordAt 0xa0).toAddress = (V4.calldataKey ctx.calldata 0).currency0)
    (hmem_c1 : (mem.wordAt 0xc0).toAddress = (V4.calldataKey ctx.calldata 0).currency1)
    (hmem_c0_u : mem.wordAt 0xa0 = (V4.calldataKey ctx.calldata 0).currency0.toU256)
    (hmem_c1_u : mem.wordAt 0xc0 = (V4.calldataKey ctx.calldata 0).currency1.toU256)
    (hfmp_lo : 0x140 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200)
    (hlen : len.toNat < 2 ^ 90)
    (hsst : ∀ w, O.sstore H w) (htst : ∀ H' w, O.tstore H' w)
    (hO_fin : ∀ Hm w, (∀ x ∈ H, x ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ Hm) →
      IsFinishNode w = true → O.finish Hm w)
    (hO_call : ∀ Hm w sp, (∀ x ∈ H, x ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ Hm) →
      (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ Hm) →
      IsCallNode w = true → nodeSpawn w = some sp →
      sp.child.message.kind = .call → sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate →
      sp.child.enteredWorld = w.start.state.world → O.call Hm w) :
    SpineC O (fun a => ∃ m_body, QuietChain a m_body ∧
      DonateBodyAndAfterOutcome m_body ctx W_B) (fun _ _ => False) H nd none := by
  dsimp only [t_2994_c213] at hs
  step_c_all
  apply cpsC_jump hs hc hst hm hw hfin
  intro nx g hg hs hc hst hm hw hfin
  rw [show cert.prog[42]? = some t_294b_c42 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  dsimp only [t_294b_c42] at hs
  step_c_all
  apply cpsC_jump hs hc hst hm hw hfin
  intro nx g hg hs hc hst hm hw hfin
  rw [show cert.prog[37]? = some t_27cf_c37 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact donate_body_and_after_spine hs hc hst hm hw hfin hno hmem_c0 hmem_c1 hmem_c0_u hmem_c1_u
    hfmp_lo hfmp_hi hlen hsst htst hO_fin hO_call

private theorem donate_deltaPre_of_hist {ctx : CallContext} {need : Bool}
    {nd m : Frame.Run.Node} (h : SpineHist (donateOb ctx need) [] nd)
    (hm : m ∈ Frame.Run.spine nd.run)
    (hkind : IsFinishNode m = true ∨ ∃ sp, nodeSpawn m = some sp ∧
      IsCallNode m = true ∧ calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate) :
    (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
      V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ V4.Proof.segPreN nd m) ∧
    (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
      V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ V4.Proof.segPreN nd m) := by
  obtain ⟨j, hj, hat⟩ := h.mem hm
  have hjl : j < (Frame.Run.spine nd.run).length := (List.getElem?_eq_some_iff.mp hj).1
  have hlen := Blanc.Chain.spine_drop_length nd.run hj
  have hnone_m : hashedAt? (bare m) = none := by
    rcases hkind with hf | ⟨_, _, hc, _⟩
    · obtain ⟨_, hl⟩ := isFinishNode_getOp hf
      exact hashedAt_of_ne (by rw [hl]; intro h0; cases h0)
    · obtain ⟨_, hl⟩ := isCallNode_getOp hc
      exact hashedAt_of_ne (by rw [hl]; intro h0; cases h0)
  have hpref : (((Frame.Run.spine nd.run).take j).filterMap fun x => hashedAt? (bare x)) =
      V4.Proof.segPreN nd m := by
    unfold V4.Proof.segPreN V4.Proof.segNodes
    rw [hlen, show (Frame.Run.spine nd.run).length - ((Frame.Run.spine nd.run).length - j) = j by omega,
      List.take_succ_eq_append_getElem hjl, List.filterMap_append, List.filterMap_cons,
      (List.getElem?_eq_some_iff.mp hj).2, hnone_m]
    simp only [List.filterMap_nil, List.append_nil]
  rw [List.nil_append, hpref] at hat
  rcases hkind with hfin | ⟨sp, hsp, hcall, hsel⟩
  · have hfinOb := hat.2.2.2 hfin
    exact ⟨hfinOb.2.1, hfinOb.2.2.1⟩
  · have hcallOb := hat.2.2.1 hcall
    obtain ⟨sp', hsp', _, _, _, _, hdp⟩ := hcallOb
    rw [hsp] at hsp'
    obtain ⟨rfl⟩ := Option.some.inj hsp'
    exact hdp hsel

/-- Outcome from `t_27a9_c213` (hook check & optional `beforeDonate`) through `donate_body_spine`
and `donate_after_spine`. -/
inductive DonateBeforeAndBodyOutcome (nd : Frame.Run.Node) (ctx : CallContext) (W0 : World) : Prop
  | noBefore (m_body : Frame.Run.Node)
      (hq : QuietChain nd m_body)
      (body : DonateBodyAndAfterOutcome m_body ctx W0)
  | hasBefore (cB : Frame.Run.Node) (spB : Spawn) (nxB : Frame.Run.Node)
      (hookOutB : Bytes) (gasB : Nat) (sgB : StateGasMeter) (W_B : World)
      (subB : Substate) (trailB : Trail) (m_body : Frame.Run.Node)
      (hqB : QuietChain nd cB)
      (hcallB : IsCallNode cB = true) (hspB : nodeSpawn cB = some spB) (hpnB : cB.parentNext = some nxB)
      (hkB : spB.child.message.kind = .call) (hvalB : spB.child.message.context.value = 0)
      (hselB : calldataSelector spB.child.message.context.calldata = V4.selBeforeDonate)
      (hewB : spB.child.enteredWorld = W0) (hwB_c : cB.start.state.world = W0)
      (hresB : spB.result = .ok (.success hookOutB gasB sgB W_B subB trailB))
      (hw_nxB : nxB.start.state.world = W_B) (hno_nxB : NoCF nxB)
      (hq_body : QuietChain nxB m_body)
      (body : DonateBodyAndAfterOutcome m_body ctx W_B)
      (hp0 : 0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ V4.Proof.segPreN nxB m_body)
      (hp1 : 0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
        V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ V4.Proof.segPreN nxB m_body)

instance {ctx : CallContext} {W0 : World} : BackwardNoCF (fun nd => DonateBeforeAndBodyOutcome nd ctx W0) where
  step hno hpn h := by
    cases h with
    | noBefore m_body hq body =>
      exact .noBefore m_body (.step hno hpn hq) body
    | hasBefore cB spB nxB hookOutB gasB sgB W_B subB trailB m_body
        hqB hcallB hspB hpnB hkB hvalB hselB hewB hwB_c hresB hw_nxB hno_nxB hq_body body hp0 hp1 =>
      exact .hasBefore cB spB nxB hookOutB gasB sgB W_B subB trailB m_body
        (.step hno hpn hqB) hcallB hspB hpnB hkB hvalB hselB hewB hwB_c hresB hw_nxB hno_nxB
        hq_body body hp0 hp1

private theorem donate_before_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {off len : U256} {mem : Memory} {W0 : World} {out : Bytes} {sf : Frame.State}
    {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_27a9_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0xa0 :: off ::
      calldataWord ctx.calldata 0xc4 :: calldataWord ctx.calldata 0xa4 :: len ::
      liftBase (V4.calldataKey ctx.calldata 0) ::
      keccakBytes (V4.calldataKey ctx.calldata 0).idPre ::
      Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] :: [])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none)
    (hH_id : (V4.calldataKey ctx.calldata 0).idPre ∈ H)
    (hH_pool : V4.poolPre (V4.calldataKey ctx.calldata 0) ∈ H)
    (hmem_c0 : (mem.wordAt 0xa0).toAddress = (V4.calldataKey ctx.calldata 0).currency0)
    (hmem_c1 : (mem.wordAt 0xc0).toAddress = (V4.calldataKey ctx.calldata 0).currency1)
    (hmem_c0_u : mem.wordAt 0xa0 = (V4.calldataKey ctx.calldata 0).currency0.toU256)
    (hmem_c1_u : mem.wordAt 0xc0 = (V4.calldataKey ctx.calldata 0).currency1.toU256)
    (hfmp_eq : mem.wordAt 0x40 = Nat.toU256 0x140)
    (hlen : len.toNat < 2 ^ 64) :
    SpineC (donateOb ctx true) (fun a => DonateBeforeAndBodyOutcome a ctx W0)
      (fun _ _ => False) H nd none := by
  have hfmp_lo : 0x140 ≤ (mem.wordAt 0x40).toNat := by rw [hfmp_eq]; decide
  have hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200 := by rw [hfmp_eq]; decide
  have hlen90 : len.toNat < 2 ^ 90 := Nat.lt_trans hlen (by decide)
  have h80_a0 : (Nat.toU256 0xa0 + Bytes.toU256 [0x80]) = Nat.toU256 0x120 := by decide
  have h80_a0_n : (Nat.toU256 0x120).toNat = 0x120 := by decide
  have hbody_wrap : ∀ nx x₀ x₁,
      SFunc.RunSpine cert nx t_27cf_c37 none → nx.start.context = ctx →
      nx.start.state.stack = x₀ :: x₁ :: Nat.toU256 0x120 :: Nat.toU256 0xa0 ::
        off :: calldataWord ctx.calldata 0xc4 :: calldataWord ctx.calldata 0xa4 ::
        len :: liftBase (V4.calldataKey ctx.calldata 0) ::
        keccakBytes (V4.calldataKey ctx.calldata 0).idPre ::
        Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] :: [] →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W0 →
      nx.exit = .ok (.finished out sf) →
      SpineC (donateOb ctx true) (fun a => DonateBeforeAndBodyOutcome a ctx W0)
        (fun _ _ => False) H nx none := by
    intro nx x₀ x₁ hs hc hst hm hw hfin
    have hba := donate_body_and_after_spine (O := donateOb ctx true) (H := H)
      hs hc hst hm hw hfin hno hmem_c0 hmem_c1 hmem_c0_u hmem_c1_u hfmp_lo hfmp_hi hlen90
      (fun _ _ => ⟨hH_id, hH_pool⟩) (fun _ _ => trivial)
      (fun Hm w hsub hp0 hp1 hf => ⟨fun _ => ⟨hsub _ hH_id, hsub _ hH_pool⟩, hp0, hp1, hf⟩)
      (fun Hm w sp hsub hp0 hp1 _ hsp hk hv hsel _ =>
        ⟨sp, hsp, hk, hv, Or.inr hsel, fun _ => hsub _ hH_pool, fun _ => ⟨hp0, hp1⟩⟩)
    refine ⟨hba.1, fun hend => ?_, hba.2.2⟩
    obtain ⟨m_body, hq, hbody⟩ := hba.2.1 hend
    exact .noBefore m_body hq hbody
  dsimp only [t_27a9_c213] at hs
  step_c_all
  simp only [List.set] at hst
  rw [h80_a0, h80_a0_n] at hst
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx _ hs hc hst hm hw hfin
    exact hbody_wrap nx _ _ hs hc hst hm hw hfin
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_2943_c213] at hs
    step_c_all
    apply cpsC_branch hs hc hst hm hw hfin
    · intro nx _ hs hc hst hm hw hfin
      dsimp only [t_294b_c42] at hs
      step_c_all
      apply cpsC_jump hs hc hst hm hw hfin
      intro nx g hg hs hc hst hm hw hfin
      rw [show cert.prog[37]? = some t_27cf_c37 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact hbody_wrap nx _ _ hs hc hst hm hw hfin
    · intro nx _ hs hc hst hm hw hfin
      dsimp only [t_2951_c213] at hs
      step_c_all
      simp only [List.set] at hst
      have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
      rw [h40_n, hfmp_eq] at hst hm
      have hfmp20 : (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat = 0x160 := by decide
      have hfmp24 : (Nat.toU256 0x140 + Bytes.toU256 [0x24]).toNat = 0x164 := by decide
      rw [hfmp20] at hm
      set hooks := mem.wordAt 0x120
      set memBefore137 :=
        mem.write 0x160
          (Bytes.toU256 [0xb6, 0xa8, 0xb0, 0xfa, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes
      set dst137 := Nat.toU256 0x140 + Bytes.toU256 [0x24]
      have hdst137_nat : dst137.toNat = 0x164 := hfmp24
      have hcert137 : cert.prog[137]? = some t_35bc_c137 := rfl
      apply cpsC_callNext_ret (Qk := fun Hm' _ mid137 =>
        Hm' = H ∧ ∃ endPtr : U256,
          mid137.start.context = ctx ∧
          mid137.start.state.stack = endPtr :: Nat.toU256 0x140 :: Bytes.toU256 [0x12, 0xaa] ::
            (hooks.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff])) ::
            Nat.toU256 0x140 :: Bytes.toU256 [0x29, 0x94] ::
            Nat.toU256 0x120 :: Nat.toU256 0xa0 :: off ::
            calldataWord ctx.calldata 0xc4 :: calldataWord ctx.calldata 0xa4 :: len ::
            liftBase (V4.calldataKey ctx.calldata 0) ::
            keccakBytes (V4.calldataKey ctx.calldata 0).idPre ::
            Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] :: [] ∧
          dst137.toNat + 0x120 ≤ endPtr.toNat ∧
          endPtr.toNat ≤ dst137.toNat + len.toNat + 0x160 ∧
          mid137.start.state.memory.AgreeOn 0 dst137.toNat memBefore137 ∧
          mid137.start.state.world = W0)
        hs hc hst hm hw hfin
      · intro nx1 g endK hg hs1 hc1 hst1 hm1 hw1 hfin1
        rw [hcert137] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        cases endK with
        | none =>
          exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs1
            (entry_noCallFin_of_mask donateQuiet_noCallFin_ok (by decide +kernel) hcert137) hfin1)
        | some mid137 =>
          have h137 := c137_donate_spine (O := donateOb ctx true) (H := H) hs1 hc1 hst1 hm1 hw1 hfin1
            (by rw [hdst137_nat]; decide) hlen90
          refine ⟨?_, h137.2.1, h137.2.2⟩
          obtain ⟨Hm', hHist, hQ⟩ := h137.1
          refine ⟨Hm', hHist, fun m hm_eq => ?_⟩
          obtain ⟨rfl⟩ := Option.some.inj hm_eq
          obtain ⟨rfl, endPtr, hcm, hstm, hlo, hhi, hag, hwm⟩ := hQ _ rfl
          exact ⟨rfl, endPtr, hcm, hstm, hlo, hhi, hag, hwm⟩
      · intro _ mid137 Hm' _ _ _ _ _ _ _ ⟨hHm', endPtr, hcm137, hstm137,
            hlo137, hhi137, hag137, hwm137⟩ hmexit137 hs_1f36
        subst hHm'
        have hbe137 : mid137.start.state.memory.ByteEq mid137.start.state.memory :=
          Memory.byteEq_refl _
        have hs := hs_1f36; have hc := hcm137; have hst := hstm137
        have hm := hbe137; have hw := hwm137; have hfin := hmexit137
        dsimp only [t_1f36_c213] at hs
        step_c_all
        have heq_sub : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] =
            Nat.toU256 (2 ^ 256 - 32) := by decide
        have hend_ge : 0x284 ≤ endPtr.toNat := by omega
        have hend_le : endPtr.toNat ≤ 0x164 + len.toNat + 0x160 := by omega
        have h140_n : (Nat.toU256 0x140).toNat = 0x140 := by decide
        have hdiff_nat : (endPtr - Nat.toU256 0x140).toNat = endPtr.toNat - 0x140 :=
          U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by rw [h140_n]; omega))
        have hlenWord : ((endPtr - Nat.toU256 0x140) + Nat.toU256 (2 ^ 256 - 32)).toNat =
            endPtr.toNat - 0x140 - 32 := by
          rw [U256.toNat_add, U256.toNat_toU256_of_lt (by decide), hdiff_nat,
            Nat.lowBits_eq, show endPtr.toNat - 0x140 + (2 ^ 256 - 32) =
              2 ^ 256 + (endPtr.toNat - 0x140 - 32) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        apply c138_donate_spine (by decide +kernel) hs hc hst hm hw hfin
        intro mid138 newPtr hs_12aa hc138 hst138 hm138 hw138 hfin138 h138_lo h138_hi
        have hround_ge : (endPtr - Nat.toU256 0x140).toNat ≤
            ((endPtr - Nat.toU256 0x140 + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat :=
          toNat_round32_ge (by omega)
        have hround_le : ((endPtr - Nat.toU256 0x140 + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤
            (endPtr - Nat.toU256 0x140).toNat + 0x1f :=
          toNat_round32_lt (by omega)
        have hnew_eq : newPtr.toNat = 0x140 +
            ((endPtr - Nat.toU256 0x140 + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat := by
          dsimp only [newPtr]
          rw [U256.toNat_add, h140_n, Nat.lowBits_eq_of_lt (by omega)]
        have hnew_lo : 0x1c0 ≤ newPtr.toNat := by omega
        set mem138 := (mid137.start.state.memory.write (Nat.toU256 0x140).toNat
          (endPtr - Nat.toU256 0x140 + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toBytes).write
          0x40 newPtr.toBytes
        have hm138_word : ∀ j, 0x60 ≤ j → j + 32 ≤ 0x140 → mem138.wordAt j = mem.wordAt j := by
          intro j hj1 hj2
          refine Memory.wordAt_eq_of_agreeOn (fun k hk1 hk2 => ?_)
          dsimp only [mem138]
          rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
            Memory.byteAt_write_of_lt (by rw [h140_n]; omega)]
          refine (hag137 k (by omega) (by rw [hdst137_nat]; omega)).trans ?_
          dsimp only [memBefore137]
          exact Memory.byteAt_write_of_lt (by omega)
        have hm138_40 : mem138.wordAt 0x40 = newPtr := Memory.wordAt_write_self _ _ _
        have hm138_140 : mem138.wordAt (Nat.toU256 0x140).toNat =
            endPtr - Nat.toU256 0x140 + Nat.toU256 (2 ^ 256 - 32) := by
          dsimp only [mem138]
          rw [Memory.wordAt_write_disjoint _ _ 0x40 _ (Or.inl (by rw [U256.length_toBytes, h140_n]; decide)),
            Memory.wordAt_write_self, heq_sub]
        have h140_20 : (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat = 0x160 := by decide
        have hm138_sel : (mem138.read (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat
            (mem138.wordAt (Nat.toU256 0x140).toNat).toNat).1.take 4 =
            [0xb6, 0xa8, 0xb0, 0xfa] := by
          rw [hm138_140, h140_20]
          have hag_sel : mem138.AgreeOn 0x160 0x164 memBefore137 := by
            intro j hj1 hj2
            dsimp only [mem138]
            rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
              Memory.byteAt_write_of_ge (by rw [U256.length_toBytes, h140_n]; omega)]
            exact hag137 j (by omega) (by rw [hdst137_nat]; exact hj2)
          have htake4 : ((mem138.read 0x160
              (endPtr - Nat.toU256 0x140 + Nat.toU256 (2 ^ 256 - 32)).toNat).1).take 4 =
              (memBefore137.read 0x160 4).1 := by
            rw [show (endPtr - Nat.toU256 0x140 + Nat.toU256 (2 ^ 256 - 32)).toNat =
                4 + ((endPtr - Nat.toU256 0x140 + Nat.toU256 (2 ^ 256 - 32)).toNat - 4) by rw [hlenWord]; omega,
              Memory.read_append, List.take_append_of_le_length (Nat.le_of_eq (Memory.read_length _ _ _).symm),
              List.take_of_length_le (Nat.le_of_eq (Memory.read_length _ _ _))]
            exact Memory.read_eq_of_agreeOn hag_sel
          rw [htake4]
          let b := (Bytes.toU256 [0xb6, 0xa8, 0xb0, 0xfa, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes
          have hread := Memory.read_write_exact mem 0x160 b
          have hlen_b : b.length = 4 + 28 := U256.length_toBytes _
          rw [hlen_b, Memory.read_append] at hread
          have hfirst := congrArg (List.take 4) hread
          have h4 := Memory.read_length memBefore137 0x160 4
          rw [List.take_append_of_le_length (Nat.le_of_eq h4.symm),
            List.take_of_length_le (Nat.le_of_eq h4)] at hfirst
          exact hfirst.trans (by decide)
        have hsel_eq : ∀ cd : Bytes, cd.take 4 = [0xb6, 0xa8, 0xb0, 0xfa] →
            calldataSelector cd = V4.selBeforeDonate := by
          intro cd htake
          unfold calldataSelector
          have hlen4 := congrArg List.length htake
          simp only [List.length_take, List.length_cons, List.length_nil] at hlen4
          rw [List.take_append_of_le_length (by omega), htake]
          decide +kernel
        have hs := hs_12aa; have hc := hc138; have hst := hst138
        have hm := hm138; have hw := hw138; have hfin := hfin138
        try dsimp only [t_12aa_c213] at hs
        step_c_all
        let ContP := fun W_B a => ∃ m_body, QuietChain a m_body ∧
          DonateBodyAndAfterOutcome m_body ctx W_B ∧
          (0 - calldataWord ctx.calldata 0xa4 ≠ 0 →
            V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency0 ∈ V4.Proof.segPreN a m_body) ∧
          (0 - calldataWord ctx.calldata 0xc4 ≠ 0 →
            V4.deltaPre ctx.caller (V4.calldataKey ctx.calldata 0).currency1 ∈ V4.Proof.segPreN a m_body)
        have : ∀ W_B, BackwardNoCF (ContP W_B) := fun W_B =>
          { step := fun hno hpn ⟨m_body, hq, hbody, hp0, hp1⟩ =>
              ⟨m_body, .step hno hpn hq, hbody,
                fun hne => segPreN_cons_parentNext hpn hq.mem (hp0 hne),
                fun hne => segPreN_cons_parentNext hpn hq.mem (hp1 hne)⟩ }
        apply cpsC_callNext_hook (O := donateOb ctx true) (Ppost := ContP)
          (P := fun a => DonateBeforeAndBodyOutcome a ctx W0) rfl hs hc hst
          hm hw hfin hno
          (by rw [hm138_140, hlenWord]; omega)
          (by rw [hm138_40]; exact hnew_lo)
          (by rw [hm138_40]; exact h138_hi)
        · intro callNd sp hcall_nd hsp hk hval _ hcd hew _
          refine ⟨sp, hsp, hk, hval, Or.inl (hsel_eq _ (by rw [hcd]; exact hm138_sel)),
            fun _ => hH_pool, fun hbad => ?_⟩
          exfalso
          have hselB := hsel_eq sp.child.message.context.calldata (by rw [hcd]; exact hm138_sel)
          rw [hselB] at hbad
          exact absurd hbad (by decide +kernel)
        · intro mid139 callNd nx0 sp hookOut gasLeft sg w' sub trail
            hcall_nd hsp hpn_c hk hval _ hcd hew _ hres hw0 _ _ hcm139 hstm139 hag139 hlo139 hhi139 hwm139 hmex139 hs_2994
          obtain ⟨rv, hrv⟩ := hstm139
          have hmem_word_mid : ∀ j, 0x60 ≤ j → j + 32 ≤ 0x140 →
              mid139.start.state.memory.wordAt j = mem.wordAt j := by
            intro j hj1 hj2
            rw [← hm138_word j hj1 hj2]
            exact Memory.wordAt_eq_of_agreeOn (fun k hk1 hk2 => hag139 k (by omega) (by rw [hm138_40]; omega))
          have h2994_stack : mid139.start.state.stack = rv ::
              Nat.toU256 0x120 :: Nat.toU256 0xa0 :: off ::
              calldataWord ctx.calldata 0xc4 :: calldataWord ctx.calldata 0xa4 :: len ::
              liftBase (V4.calldataKey ctx.calldata 0) ::
              keccakBytes (V4.calldataKey ctx.calldata 0).idPre ::
              Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] :: [] := hrv
          have hc0' : (mid139.start.state.memory.wordAt 0xa0).toAddress = (V4.calldataKey ctx.calldata 0).currency0 := by
            rw [hmem_word_mid 0xa0 (by decide) (by decide)]; exact hmem_c0
          have hc1' : (mid139.start.state.memory.wordAt 0xc0).toAddress = (V4.calldataKey ctx.calldata 0).currency1 := by
            rw [hmem_word_mid 0xc0 (by decide) (by decide)]; exact hmem_c1
          have hc0u' : mid139.start.state.memory.wordAt 0xa0 = (V4.calldataKey ctx.calldata 0).currency0.toU256 := by
            rw [hmem_word_mid 0xa0 (by decide) (by decide)]; exact hmem_c0_u
          have hc1u' : mid139.start.state.memory.wordAt 0xc0 = (V4.calldataKey ctx.calldata 0).currency1.toU256 := by
            rw [hmem_word_mid 0xc0 (by decide) (by decide)]; exact hmem_c1_u
          have hcont_true := donate_before_cont_spine (O := donateOb ctx true) (H := Hm')
            hs_2994 hcm139 h2994_stack (Memory.byteEq_refl _) hwm139 hmex139 hno
            hc0' hc1' hc0u' hc1u' (le_trans (by decide) hlo139) hhi139 hlen90
            (fun _ _ => ⟨hH_id, hH_pool⟩) (fun _ _ => trivial)
            (fun Hm w hsub hp0 hp1 hf => ⟨fun _ => ⟨hsub _ hH_id, hsub _ hH_pool⟩, hp0, hp1, hf⟩)
            (fun Hm w sp hsub hp0 hp1 _ hsp hk hv hsel _ =>
              ⟨sp, hsp, hk, hv, Or.inr hsel, fun _ => hsub _ hH_pool, fun _ => ⟨hp0, hp1⟩⟩)
          have hcont_false := donate_before_cont_spine (O := donateOb ctx false) (H := [])
            hs_2994 hcm139 h2994_stack (Memory.byteEq_refl _) hwm139 hmex139 hno
            hc0' hc1' hc0u' hc1u' (le_trans (by decide) hlo139) hhi139 hlen90
            (fun _ h => by cases h) (fun _ _ => trivial)
            (fun Hm w _ hp0 hp1 hf => ⟨(fun h => by cases h), hp0, hp1, hf⟩)
            (fun Hm w sp _ hp0 hp1 _ hsp hk hv hsel _ =>
              ⟨sp, hsp, hk, hv, Or.inr hsel, (fun h => by cases h), fun _ => ⟨hp0, hp1⟩⟩)
          refine ⟨hcont_true.1, fun hend => ?_, hcont_true.2.2⟩
          obtain ⟨m_body, hq_mid, hbody⟩ := hcont_false.2.1 hend
          have hhist_false : SpineHist (donateOb ctx false) [] mid139 := hcont_false.1.spineHist
          obtain ⟨_, _, _, _, _, hafter⟩ := hbody.worlds
          have hkind : IsFinishNode m_body = true ∨ ∃ sp, nodeSpawn m_body = some sp ∧
              IsCallNode m_body = true ∧ calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate := by
            rcases hafter.branch with ⟨hf, _, _⟩ | ⟨spA, _, _, _, _, _, _, _, _, hcallA, hspA, _, _, _, hselA, _⟩
            · exact Or.inl hf
            · exact Or.inr ⟨spA, hspA, hcallA, hselA⟩
          have hdp := donate_deltaPre_of_hist hhist_false hq_mid.mem hkind
          exact ⟨m_body, hq_mid, hbody, hdp.1, hdp.2⟩
        · intro callNd nx0 sp hookOut gasLeft sg w' sub trail
            hcall_nd hsp hpn_c hk hval _ hcd hew hcw hres hw0 hno_nx0 ⟨m_body, hq_nx0, hbody, hp0, hp1⟩
          exact .hasBefore callNd sp nx0 hookOut gasLeft sg w' sub trail m_body
            (.here callNd) hcall_nd hsp hpn_c hk hval
            (hsel_eq _ (by rw [hcd]; exact hm138_sel)) hew hcw hres hw0 hno_nx0 hq_nx0 hbody hp0 hp1

private theorem cpsC_callNext_quiet_spec [BackwardNoCF P] {kIdx : Nat} {d : U256}
    {rest : List U256} {Qk : Frame.Run.Node → Prop}
    (hmk : donateQuietMask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (hspec : ∀ nx g endK, cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg (fun _ => True) Qk nx endK)
    (hcont : ∀ mid e, cert.entries[kIdx]? = some e →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk mid → mid.start.state.world = W →
      mid.exit = .ok (.finished out sf) → SFunc.RunSpine cert mid f endN →
      SpineC O P Q H mid endN) :
    SpineC O P Q H nd endN := by
  apply cpsC_callNext_ret (Qk := fun Hm _ mid => Hm = H ∧ Qk mid ∧ mid.start.state.world = W)
    hs hctx hst hmem hw hfin
  · intro nx g endK hg hs' hctx' _ hm' hnw hex
    cases endK with
    | none =>
      exact False.elim (SFunc.RunSpine.noCallFin_halt_false donateQuiet_noCallFin_ok hs'
        (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg) hex)
    | some mid =>
      have hseg := hspec nx g (some mid) hg hs' hctx' ‹_› hm'
      exact ⟨cpsH_quiet_entry donateQuiet_quiet_ok hmk hg hs' (fun _ hm => by
          obtain ⟨rfl⟩ := Option.some.inj hm
          exact ⟨rfl, hseg.2 mid rfl, (hs'.world_eq_of_entry donateQuiet_noWorld_ok hmk hg).trans hnw⟩),
        (fun h => by cases h),
        (fun m hm => by
          obtain ⟨rfl⟩ := Option.some.inj hm
          exact SFunc.RunSpine.noCallFin_of_tree donateQuiet_noCallFin_ok hs'
            (entry_noCallFin_of_mask donateQuiet_noCallFin_ok hmk hg))⟩
  · intro _ mid Hm e he _ _ _ hstk hmctx ⟨hHm, hqk, hmw⟩ hmexit hs2
    subst hHm
    exact hcont mid e he hstk hmctx hqk hmw hmexit hs2

private theorem donate_entry_hashes_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {len off : U256} {M : Memory} {W0 : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_278e_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [calldataWord ctx.calldata 0xc4, calldataWord ctx.calldata 0xa4,
      len, Nat.toU256 0xa0, off, Bytes.toU256 [0x23, 0x42, 0x66, 0xd7]])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hno : ctx.block.rules.stateGas = none) (him : DonationKeyImage ctx.calldata M)
    (hm_c0_u : M.wordAt 0xa0 = (V4.calldataKey ctx.calldata 0).currency0.toU256)
    (hm_c1_u : M.wordAt 0xc0 = (V4.calldataKey ctx.calldata 0).currency1.toU256)
    (hfree : M.wordAt 0x40 = Nat.toU256 0x140) (hlen : len.toNat < 2 ^ 64) :
    SpineC (donateOb ctx true) (fun a => DonateBeforeAndBodyOutcome a ctx W0)
      (fun _ _ => False) [] nd none := by
  let key := V4.calldataKey ctx.calldata 0
  let id := keccakBytes key.idPre
  let M' := (M.write 0 id.toBytes).write 32 (Bytes.toU256 [6]).toBytes
  have hpre : (M'.read 0 64).1 = V4.poolPre key := by
    have h0 : M'.wordAt 0 = id := by
      unfold M'
      rw [Memory.wordAt_write_disjoint _ 0 32 _ (Or.inr (by omega)), Memory.wordAt_write_self]
    have h32 : M'.wordAt 32 = Bytes.toU256 [6] := Memory.wordAt_write_self _ _ _
    rw [Memory.read_two_words_eq _ 0 h0 h32]
    unfold V4.poolPre Blanc.Chain.mapPre
    change id.toBytes ++ _ = Blanc.Chain.wordOf id.toNat ++ _
    rw [wordOf_toNat]
    rfl
  have hbase : keccakBytes (V4.poolPre key) = liftBase key := by
    unfold liftBase poolSlot poolId keccakTwoWords
    rw [encode160_ofV4, ← hpre]
    exact congrArg keccakBytes (Memory.read_two_words_eq _ 0
      (by unfold M'; rw [Memory.wordAt_write_disjoint _ 0 32 _ (Or.inr (by omega)),
        Memory.wordAt_write_self]) (Memory.wordAt_write_self _ _ _))
  have keepWord (j : Nat) (hj : 64 ≤ j) : M'.wordAt j = M.wordAt j := by
    unfold M'
    have h0 : 0 + id.toBytes.length ≤ j := by rw [U256.length_toBytes]; omega
    have h32 : 32 + (Bytes.toU256 [6]).toBytes.length ≤ j := by rw [U256.length_toBytes]; omega
    rw [Memory.wordAt_write_disjoint _ j 32 _ (.inl h32),
      Memory.wordAt_write_disjoint _ j 0 _ (.inl h0)]
  dsimp only [t_278e_c213] at hs
  step_c_all
  apply cpsC_keccak256_rec hs hc hst hm hw hfin
  intro nx hs hc hst hm hw hfin _ _ _
  rw [show (Nat.toU256 0xa0).toNat = 0xa0 by decide,
    show (Bytes.toU256 [0xa0]).toNat = 0xa0 by decide, him.idImage] at hst ⊢
  step_c_all
  simp only [List.set] at hst
  rw [show (Bytes.toU256 []).toNat = 0 by decide,
    show (Bytes.toU256 [0x20]).toNat = 32 by decide] at hm
  change nx.start.state.memory.ByteEq M' at hm
  apply cpsC_keccak256_rec hs hc hst hm hw hfin
  intro nx hs hc hst hm hw hfin _ _ _
  rw [show (Bytes.toU256 []).toNat = 0 by decide,
    show (Bytes.toU256 [0x40]).toNat = 64 by decide] at hst ⊢
  dsimp only [M', id, key] at hpre
  rw [hpre] at hst ⊢
  rw [hbase] at hst
  step_c_all
  simp only [List.set] at hst
  apply cpsC_callNext_quiet_noMem (by decide +kernel) (by decide +kernel) hs hc hst hm hw hfin
  intro mid136 e136 he136 hstk136 hctx136 hm136 hw136 hfin136 hs136
  have he136' : cert.entries[136]? = some ⟨0x3576, [.unk, .ret], 0⟩ := rfl
  rw [he136'] at he136
  obtain ⟨rfl⟩ := Option.some.inj he136
  obtain ⟨ws136, hws136, hst136⟩ := hstk136
  have hnil136 : ws136 = [] := List.length_eq_zero_iff.mp hws136
  rw [hnil136, List.nil_append] at hst136
  simp only [List.length_cons, List.length_nil, Nat.zero_add,
    List.drop_succ_cons, List.drop_zero] at hst136
  have hm'_c0_u : M'.wordAt 0xa0 = key.currency0.toU256 := (keepWord 0xa0 (by decide)).trans hm_c0_u
  have hm'_c1_u : M'.wordAt 0xc0 = key.currency1.toU256 := (keepWord 0xc0 (by decide)).trans hm_c1_u
  have hm'_c0 : (M'.wordAt 0xa0).toAddress = key.currency0 := by rw [hm'_c0_u, toAddress_toU256]
  have hm'_c1 : (M'.wordAt 0xc0).toAddress = key.currency1 := by rw [hm'_c1_u, toAddress_toU256]
  have hm'_40 : M'.wordAt 0x40 = Nat.toU256 0x140 := (keepWord 0x40 (by decide)).trans hfree
  exact donate_before_spine (mem := M') hs136 hctx136 hst136 hm136 hw136 hfin136 hno
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (List.mem_append_right _ (List.mem_singleton_self _))
    hm'_c0 hm'_c1 hm'_c0_u hm'_c1_u hm'_40 hlen

private theorem donate_entry_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W0 : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_26fc_c213 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [Bytes.toU256 [0x23, 0x42, 0x66, 0xd7]])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hno : ctx.block.rules.stateGas = none) :
    SpineC (donateOb ctx true) (fun a =>
      ctx.value = 0 ∧
      ((W0.transientStorage.getD ctx.recipient .empty).get (Nat.toU256 V4.unlockedSlot) ≠ 0) ∧
      DonateBeforeAndBodyOutcome a ctx W0)
      (fun _ _ => False) [] nd none := by
  have : BackwardNoCF (fun a => ctx.value = 0 ∧
      ((W0.transientStorage.getD ctx.recipient .empty).get (Nat.toU256 V4.unlockedSlot) ≠ 0) ∧
      DonateBeforeAndBodyOutcome a ctx W0) :=
    { step := fun hno' hpn ⟨hv, hu, hb⟩ => ⟨hv, hu, @BackwardNoCF.step (fun nd => DonateBeforeAndBodyOutcome nd ctx W0) _ _ _ hno' hpn hb⟩ }
  dsimp only [t_26fc_c213] at hs
  step_c_all
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx hval hs hc hst hm hw hfin
    have hval0 : ctx.value = 0 := hval
    dsimp only [t_2702_c213] at hs
    step_c_all
    apply cpsC_branch hs hc hst hm hw hfin
    · intro nx _ hs hc hst hm hw hfin
      dsimp only [t_272d_c213] at hs
      step_c_all
      apply cpsC_callNext_quiet_spec (by decide +kernel) hs hc hst hm hw hfin
        (fun nx g endK hg hs' hc' hst' hm' => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c133_spec (P := fun _ => True) hs' hc' hst' hm' (by rw [hfmp]; decide))
      intro mid133 _ _ _ hctx133 hq133 hw133 hfin133 hs133
      obtain ⟨hst133, hm133, _, _, ha, hb, hd, he, hf⟩ := hq133
      rw [hfmp] at hst133 hm133
      obtain ⟨hw0, hw1, hw2, hw3, hw4, hfree⟩ := c133_words hm133
      let M := mid133.start.state.memory
      have him : DonationKeyImage ctx.calldata M := by
        refine ⟨?_, hw4, hfree⟩
        rw [Memory.read_five_words_eq _ 0xa0 hw0 hw1 hw2 hw3 hw4]
        exact idPre_of_words ha hb hd he hf
      have hs := hs133; have hc := hctx133; have hst := hst133
      have hm : mid133.start.state.memory.ByteEq M := Memory.byteEq_refl _
      have hw := hw133; have hfin := hfin133
      dsimp only [t_2735_c213] at hs
      step_c_all
      simp only [List.set] at hst
      apply cpsC_branch hs hc hst hm hw hfin
      · intro nx _ hs hc hst hm hw hfin
        dsimp only [t_274f_c213] at hs
        step_c_all
        simp only [List.set] at hst
        apply cpsC_callNext_quiet_spec (by decide +kernel) hs hc hst hm hw hfin
          (fun nx g endK hg hs' hc' hst' hm' => by
            rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            exact c134_spec (P := fun _ => True) hs' hc' hst' hm')
        intro mid134 _ _ _ hctx134 hq134 hw134 hfin134 hs134
        obtain ⟨hst134, hm134, hlen⟩ := hq134
        have hs := hs134; have hc := hctx134; have hst := hst134
        have hm := hm134; have hw := hw134; have hfin := hfin134
        dsimp only [t_275c_c213] at hs
        step_c_all
        simp only [List.set] at hst
        have hunlocked_eq : Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38,
            0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7,
            0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] =
            Nat.toU256 V4.unlockedSlot := by
          decide +kernel
        rw [hunlocked_eq] at hst
        apply cpsC_branch hs hc hst hm hw hfin
        · intro nx hunl hs hc hst hm hw hfin
          have hunlocked : (W0.transientStorage.getD ctx.recipient .empty).get
              (Nat.toU256 V4.unlockedSlot) ≠ 0 :=
            U256.eqCheck_eq_zero_iff.mp hunl
          dsimp only [t_2787_c213] at hs
          step_c_all
          apply cpsC_callNext_quiet_noMem (by decide +kernel) (by decide +kernel) hs hc hst hm hw hfin
          intro mid135 e135 he135 hstk135 hctx135 hm135 hw135 hfin135 hs135
          have he135' : cert.entries[135]? = some ⟨0x350f, [.ret], 0⟩ := rfl
          rw [he135'] at he135
          obtain ⟨rfl⟩ := Option.some.inj he135
          obtain ⟨ws135, hws135, hst135⟩ := hstk135
          have hnil135 : ws135 = [] := List.length_eq_zero_iff.mp hws135
          rw [hnil135, List.nil_append] at hst135
          simp only [List.length_cons, List.length_nil, Nat.zero_add,
            List.drop_succ_cons, List.drop_zero] at hst135
          have hm_c0_u : M.wordAt 0xa0 = (V4.calldataKey ctx.calldata 0).currency0.toU256 := by
            rw [hw0]
            have ha' := u256_toAddress_of_and_mask160 ha.symm
            rw [← ha']
            congr 1
            rw [← wordAddr_eq_toAddress, calldataWord_eq ctx.calldata 0]
            rfl
          have hm_c1_u : M.wordAt 0xc0 = (V4.calldataKey ctx.calldata 0).currency1.toU256 := by
            rw [hw1]
            have hb' := u256_toAddress_of_and_mask160 hb.symm
            rw [← hb']
            congr 1
            rw [← wordAddr_eq_toAddress, calldataWord_eq ctx.calldata 1]
            rfl
          have hhashes := donate_entry_hashes_spine hs135 hctx135 hst135 hm135 hw135 hfin135
            hno him hm_c0_u hm_c1_u hfree hlen
          refine ⟨hhashes.1, fun hend => ⟨hval0, hunlocked, hhashes.2.1 hend⟩, hhashes.2.2⟩
        · intro nx _ hs hc hst hm hw hfin
          dsimp only [t_04d7_c213] at hs
          step_c_all
          exact cpsC_last_revert hs hfin
      · intro nx _ hs hc hst hm hw hfin
        dsimp only [t_0330_c213] at hs
        step_c_all
        exact cpsC_last_revert hs hfin
    · intro nx _ hs hc hst hm hw hfin
      dsimp only [t_0330_c213] at hs
      step_c_all
      exact cpsC_last_revert hs hfin
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_0330_c213] at hs
    step_c_all
    exact cpsC_last_revert hs hfin

private theorem SelectorRoute.spineC [BackwardNoCF P] {sel : U256} {tree : SFunc} {index : Nat}
    (route : SelectorRoute sel tree index)
    {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {out : Bytes} {sf : Frame.State} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd tree none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) (hfin : nd.exit = .ok (.finished out sf))
    (body : ∀ nx g, cert.prog[index]? = some g → SFunc.RunSpine cert nx g none →
      nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      nx.exit = .ok (.finished out sf) → SpineC O P (fun _ _ => False) H nx none) :
    SpineC O P (fun _ _ => False) H nd none := by
  induction route generalizing nd with
  | hit eq =>
    step_c_all
    rw [← eq] at hst
    apply cpsC_branchTo hs hc hst hm hw hfin
    · intro _ hz _ _ _ _ _ _
      exact (U256.eqCheck_eq_zero_iff.mp hz rfl).elim
    · intro nx g _ hg hs' hc' hst' hm' hw' hfin'
      exact body nx g hg hs' hc' hst' hm' hw' hfin'
  | miss ne rest ih =>
    step_c_all
    apply cpsC_branchTo hs hc hst hm hw hfin
    · intro nx _ hs' hc' hst' hm' hw' hfin'
      exact ih hs' hc' hst' hm' hw' hfin' body
    · intro _ _ hne _ _ _ _ _ _
      exact (ne (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

private theorem donate_dispatch_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {W0 : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hw : nd.start.state.world = W0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hsel : calldataSelector ctx.calldata = V4.selDonate)
    (hno : ctx.block.rules.stateGas = none) :
    SpineC (donateOb ctx true) (fun a =>
      ctx.value = 0 ∧
      ((W0.transientStorage.getD ctx.recipient .empty).get (Nat.toU256 V4.unlockedSlot) ≠ 0) ∧
      DonateBeforeAndBodyOutcome a ctx W0)
      (fun _ _ => False) [] nd none := by
  have : BackwardNoCF (fun a => ctx.value = 0 ∧
      ((W0.transientStorage.getD ctx.recipient .empty).get (Nat.toU256 V4.unlockedSlot) ≠ 0) ∧
      DonateBeforeAndBodyOutcome a ctx W0) :=
    { step := fun hno' hpn ⟨hv, hu, hb⟩ => ⟨hv, hu, @BackwardNoCF.step (fun nd => DonateBeforeAndBodyOutcome nd ctx W0) _ _ _ hno' hpn hb⟩ }
  have hsel_b : Nat.toU256 0x234266d7 = Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] := by decide
  have hs_shr : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] := by
    rw [← hsel_b]
    exact calldataWord_shr_of_selector (hsel.trans selDonate_eq) (by decide)
  obtain ⟨route⟩ : Nonempty (SelectorRoute (Bytes.toU256 [0x23, 0x42, 0x66, 0xd7]) c0_dispatch_head 213) := by
    cases hit : findSelector (Bytes.toU256 [0x23, 0x42, 0x66, 0xd7]) 31 c0_dispatch_head with
    | none =>
      have hlk : (findSelector (Bytes.toU256 [0x23, 0x42, 0x66, 0xd7]) 31 c0_dispatch_head).map
          Subtype.val = some 213 := by decide +kernel
      rw [hit] at hlk
      cases hlk
    | some r =>
      have eq : r.val = 213 := Option.some.inj (by
        have hlk : (findSelector (Bytes.toU256 [0x23, 0x42, 0x66, 0xd7]) 31 c0_dispatch_head).map
            Subtype.val = some 213 := by decide +kernel
        simpa only [hit, Option.map_some] using hlk)
      exact ⟨eq ▸ r.property⟩
  dsimp only [t_0000_c0] at hs
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := Memory.byteEq_refl _
  step_c_all
  apply cpsC_branch hs hc hst hm hw hfin
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_000f_c0] at hs
    step_c_all
    exact cpsC_last_revert hs hfin
  · intro nx _ hs hc hst hm hw hfin
    dsimp only [t_0012_c0] at hs
    step_c_all
    simp only [List.set] at hst
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, hs_shr] at hst
    apply cpsC_branch hs hc hst hm hw hfin
    · intro nx _ hs hc hst hm hw hfin
      dsimp only [t_0023_c0] at hs
      apply cpsC_pop hs hc hst hm hw hfin
      intro nx hs hc hst hm hw hfin
      have hm' : nx.start.state.memory.ByteEq (nd.start.state.memory.write 0x40
          (Bytes.toU256 [0xa0]).toBytes) := by
        intro j
        rw [hm j, show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]
      apply route.spineC hs hc hst hm' hw hfin
      intro nx2 g hg hs2 hc2 hst2 hm2 hw2 hfin2
      rw [show cert.prog[213]? = some t_26fc_c213 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have hfmp : (nd.start.state.memory.write 0x40 (Bytes.toU256 [0xa0]).toBytes).wordAt 0x40 =
          Nat.toU256 0xa0 := by
        rw [Memory.wordAt_write_self]; decide
      exact donate_entry_spine hs2 hc2 hst2 hm2 hw2 hfin2 hfmp hno
    · intro _ hne _ _ _ _ _ _
      exact ((by decide : Bytes.toU256 [0x23, 0x42, 0x66, 0xd7] ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
        (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

private theorem QuietChain.firstCallNode_of_finish {nd m : Frame.Run.Node} (hq : QuietChain nd m)
    (hfin : IsFinishNode m = true) : V4.Proof.firstCallNode nd = none := by
  unfold V4.Proof.firstCallNode
  induction hq with
  | here a =>
    rcases a with ⟨r, outNd, runNd⟩
    cases runNd with
    | halt _ => simp only [Frame.Run.spine, IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?,
        Option.isSome_none, List.find?_cons, List.find?_nil]
    | next _ _ | callDone _ _ _ _ | callRan _ _ _ _ _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
      simp only [IsFinishNode, Frame.Run.Node.head] at hfin; cases hfin
  | @step a _ _ hno hpn _ ih =>
    have hnc : IsCallNode a = false := by
      cases hc1 : IsCallNode a
      · rfl
      · simp only [NoCF, hc1, Bool.true_or] at hno; cases hno
    rw [spine_of_parentNext_some hpn, List.find?_cons, hnc]
    exact ih hfin

private theorem segPreN_cons_none {a nx m : Frame.Run.Node}
    (hpn : a.parentNext = some nx) (hm : m ∈ Frame.Run.spine nx.run)
    (hnone : hashedAt? (bare a) = none) :
    V4.Proof.segPreN a m = V4.Proof.segPreN nx m := by
  obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hm
  have hlen := Blanc.Chain.spine_drop_length nx.run (by rw [List.getElem?_eq_getElem hj, hjd])
  have hle : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine nx.run).length := by omega
  unfold V4.Proof.segPreN V4.Proof.segNodes
  rw [spine_of_parentNext_some hpn, List.length_cons, Nat.succ_sub hle, Nat.succ_add,
    List.take_succ_cons, List.filterMap_cons, hnone]

private theorem managerFrame_donateId_hashed {F m : Frame.Run.Node} (hF : V4.Proof.ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selDonate)
    (hm : m ∈ Frame.Run.spine F.run) (hcf : (IsCallNode m || IsFinishNode m) = true) :
    (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN F m := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  have hh := donate_frame_hashedBefore (hF.code.trans code_eq_managerCode.symm) hF.entered.pc
    (show Stops (.finished o s) from trivial) hF.entered.stack hsel t (.inl rfl)
  obtain ⟨j, hj, hp⟩ := hh.hashed_before_callOrFinish hm hcf
  have hjl : j < (Frame.Run.spine t).length := (List.getElem?_eq_some_iff.mp hj).1
  have hlen := Blanc.Chain.spine_drop_length t hj
  unfold V4.Proof.segPreN V4.Proof.segNodes
  change _ ∈ ((Frame.Run.spine t).take ((Frame.Run.spine t).length -
    (Frame.Run.spine m.run).length + 1)).filterMap _
  rw [hlen, show (Frame.Run.spine t).length - ((Frame.Run.spine t).length - j) + 1 = j + 1 by omega,
    List.take_add_one, List.filterMap_append]
  exact List.mem_append_left _ hp

/-- Complete certified segment breakdown of a finished `PoolManager.donate` frame:
- `ctx.value = 0` and entry `Unlocked (nodeWorldN F)`,
- `SpineHist (donateOb F.start.context true) [] F`,
- `F`'s first step is quiet (`NoCF F`, `hashedAt? (bare F) = none`, world preserved to `F.parentNext`),
- exact `DonateBeforeAndBodyOutcome F F.start.context (nodeWorldN F)`. -/
theorem donate_frame_segments {F : Frame.Run.Node} (hF : ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selDonate)
    (hno : F.start.context.block.rules.stateGas = none) :
    F.start.context.value = 0 ∧
    V4.Unlocked (nodeWorldN F) ∧
    SpineHist (donateOb F.start.context true) [] F ∧
    NoCF F ∧
    hashedAt? (bare F) = none ∧
    (∃ nx, F.parentNext = some nx ∧ NoCF nx ∧ nodeWorldN nx = nodeWorldN F) ∧
    DonateBeforeAndBodyOutcome F F.start.context (nodeWorldN F) := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _)
    (hF.code.trans code_eq_managerCode.symm) hF.entered.pc (show Stops (.finished o s) from trivial) t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  have hdisp := donate_dispatch_spine hsp rfl hF.entered.stack rfl rfl hsel hno
  obtain ⟨hv, hunl, hbb⟩ := hdisp.2.1 rfl
  have hstep0 : NoCF ⟨r, .ok (.finished o s), t⟩ ∧
      hashedAt? (bare ⟨r, .ok (.finished o s), t⟩) = none ∧
      ∃ nx, (⟨r, .ok (.finished o s), t⟩ : Frame.Run.Node).parentNext = some nx ∧
        NoCF nx ∧ nodeWorldN nx = nodeWorldN ⟨r, .ok (.finished o s), t⟩ := by
    dsimp only [t_0000_c0] at hsp
    cases hsp with
    | next hop hrun hpn _ hs' =>
      have hw := (step_push hrun).2.2
      exact ⟨noCF_of_next hop (fun _ h => by cases h), hashedAt_of_ne (by rw [hop]; intro h; cases h),
        _, hpn, (by cases hs' with | next hop2 _ _ _ _ => exact noCF_of_next hop2 (fun _ h => by cases h)), hw⟩
  refine ⟨hv, ?_, hdisp.1.spineHist, hstep0.1, hstep0.2.1, hstep0.2.2, hbb⟩
  unfold V4.Unlocked Blanc.Chain.tload nodeWorldN
  change ((r.state.world.transientStorage.getD V4.manager .empty).get
    (Nat.toU256 V4.unlockedSlot)).toNat ≠ 0
  have hrec : r.context.recipient = V4.manager := beq_iff_eq.mp hF.runsAs
  rw [← hrec]
  intro h0
  apply hunl
  exact U256.toNat_inj _ 0 (h0.trans rfl)

/-- Connects `updateNode F selBeforeDonate` directly to its `DonateBodyAndAfterOutcome` and
`segPreN` delta-preimage hashes, covering both the no-`beforeDonate` and `beforeDonate`-ran paths. -/
theorem donate_updateNode_world_eq {F : Frame.Run.Node} (hF : ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selDonate)
    (hno : F.start.context.block.rules.stateGas = none) :
    F.start.context.value = 0 ∧
    V4.Unlocked (nodeWorldN F) ∧
    ∃ u m_body,
      updateNode F V4.selBeforeDonate = some u ∧
      NoCF u ∧
      QuietChain u m_body ∧
      DonateBodyAndAfterOutcome m_body F.start.context (nodeWorldN u) ∧
      ((beforeCall F V4.selBeforeDonate = none ∧ nodeWorldN u = nodeWorldN F ∧
          (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN u m_body ∧
          V4.poolPre (frameKey F) ∈ V4.Proof.segPreN u m_body) ∨
       (∃ cB spB hookOutB gasB sgB subB trailB,
          beforeCall F V4.selBeforeDonate = some cB ∧
          IsCallNode cB = true ∧ nodeSpawn cB = some spB ∧ cB.parentNext = some u ∧
          spB.child.message.kind = .call ∧ spB.child.message.context.value = 0 ∧
          calldataSelector spB.child.message.context.calldata = V4.selBeforeDonate ∧
          spB.child.enteredWorld = nodeWorldN F ∧ cB.start.state.world = nodeWorldN F ∧
          spB.result = .ok (.success hookOutB gasB sgB (nodeWorldN u) subB trailB) ∧
          (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN F cB ∧
          V4.poolPre (frameKey F) ∈ V4.Proof.segPreN F cB)) ∧
      (0 - calldataWord F.start.context.calldata 0xa4 ≠ 0 →
        V4.deltaPre F.start.context.caller (V4.calldataKey F.start.context.calldata 0).currency0 ∈
          V4.Proof.segPreN u m_body) ∧
      (0 - calldataWord F.start.context.calldata 0xc4 ≠ 0 →
        V4.deltaPre F.start.context.caller (V4.calldataKey F.start.context.calldata 0).currency1 ∈
          V4.Proof.segPreN u m_body) := by
  obtain ⟨hv, hunl, hhist, hnoCF_F, hnone_F, ⟨nx_F, hpn_F, hno_nxF, hwnx_F⟩, hbb⟩ :=
    donate_frame_segments hF hfin hsel hno
  refine ⟨hv, hunl, ?_⟩
  cases hbb with
  | noBefore m_body hq hbody =>
    obtain ⟨_, _, _, _, _, hafter⟩ := hbody.worlds
    have hfirst_none : beforeCall F V4.selBeforeDonate = none := by
      unfold beforeCall
      rcases hafter.branch with ⟨hfin_m, _, _⟩ | ⟨spA, _, _, _, _, _, _, _, _, hcallA, hspA, _, _, _, hselA, _⟩
      · rw [hq.firstCallNode_of_finish hfin_m]
      · rw [hq.firstCallNode hcallA]
        simp only [hspA]
        have hne : calldataSelector spA.child.message.context.calldata ≠ V4.selBeforeDonate := by
          rw [hselA]; decide +kernel
        rw [ite_eq_right hne]
    have hq_nx : QuietChain nx_F m_body := by
      cases hq with
      | here _ =>
        have hcf := hafter.isCF
        simp only [NoCF] at hnoCF_F
        rw [hnoCF_F] at hcf
        cases hcf
      | step _ hpn' hq' =>
        rw [hpn_F] at hpn'
        obtain ⟨rfl⟩ := Option.some.inj hpn'
        exact hq'
    have hupd : updateNode F V4.selBeforeDonate = some nx_F := by
      unfold updateNode
      rw [hfirst_none, hpn_F]
    have hseg_eq : V4.Proof.segPreN F m_body = V4.Proof.segPreN nx_F m_body :=
      segPreN_cons_none hpn_F hq_nx.mem hnone_F
    have hid : (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN nx_F m_body := by
      rw [← hseg_eq]
      exact managerFrame_donateId_hashed hF hfin hsel hq.mem hafter.isCF
    have hpool : V4.poolPre (frameKey F) ∈ V4.Proof.segPreN nx_F m_body := by
      rw [← hseg_eq]
      exact managerFrame_donatePool_hashed hF hfin hsel hq.mem hafter.isCF
    have hkind : IsFinishNode m_body = true ∨ ∃ sp, nodeSpawn m_body = some sp ∧
        IsCallNode m_body = true ∧ calldataSelector sp.child.message.context.calldata = Blanc.V4.Exec.selAfterDonate := by
      rcases hafter.branch with ⟨hf, _, _⟩ | ⟨spA, _, _, _, _, _, _, _, _, hcallA, hspA, _, _, _, hselA, _⟩
      · exact Or.inl hf
      · exact Or.inr ⟨spA, hspA, hcallA, hselA⟩
    have hdp := donate_deltaPre_of_hist hhist hq.mem hkind
    rw [hseg_eq] at hdp
    exact ⟨nx_F, m_body, hupd, hno_nxF, hq_nx, by rw [hwnx_F]; exact hbody,
      Or.inl ⟨hfirst_none, hwnx_F, hid, hpool⟩, hdp.1, hdp.2⟩
  | hasBefore cB spB nxB hookOutB gasB sgB W_B subB trailB m_body
      hqB hcallB hspB hpnB hkB hvalB hselB hewB hwB_c hresB hw_nxB hno_nxB hq_body hbody hp0 hp1 =>
    have hbc : beforeCall F V4.selBeforeDonate = some cB := by
      unfold beforeCall
      rw [hqB.firstCallNode hcallB]
      dsimp only
      rw [hspB]
      dsimp only
      rw [ite_eq_left hselB]
    have hupd : updateNode F V4.selBeforeDonate = some nxB := by
      unfold updateNode
      rw [hbc]
      dsimp only
      rw [hpnB]
    have hid : (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN F cB :=
      managerFrame_donateId_hashed hF hfin hsel hqB.mem (by rw [hcallB]; rfl)
    have hpool : V4.poolPre (frameKey F) ∈ V4.Proof.segPreN F cB :=
      managerFrame_donatePool_hashed hF hfin hsel hqB.mem (by rw [hcallB]; rfl)
    refine ⟨nxB, m_body, hupd, hno_nxB, hq_body, by simpa only [nodeWorldN, hw_nxB] using hbody,
      Or.inr ⟨cB, spB, hookOutB, gasB, sgB, subB, trailB, hbc, hcallB, hspB, hpnB,
        hkB, hvalB, hselB, hewB, hwB_c, by simpa only [nodeWorldN, hw_nxB] using hresB, hid, hpool⟩,
      hp0, hp1⟩

end Blanc.Lift.UniswapV4.PoolManager






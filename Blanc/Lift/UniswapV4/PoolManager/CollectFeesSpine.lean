import Blanc.Lift.SpineStep
import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.ClearDelta
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.DonateHookSite
import Blanc.Uniswap.V4.Layout

/-!
# CollectProtocolFees spine walk (`0x8161b874`)

Lifts `collectProtocolFees(address,Currency,uint256)` (`cert.prog[226]`, selector `0x8161b874`):
1. `collectFees_spineHist`: establishes `SpineHist (collectFeesOb cur) [] F` for any finished frame
   (no `TSTORE` anywhere; every `SSTORE` and pre-call `CALL` has hashed `[feesPre cur]`; every
   `SSTORE` targets `hashSlot (feesPre cur) 0`; after the `CALL` node in `c130`, all remaining nodes
   up to `RETURN` emit no `SSTORE`, `TSTORE`, `CALL`, or `KECCAK256`).
2. `collectFees_spineData`: extracts the unique `CALL` spine node `callNode` in `F.run.spine`,
   the pre-call storage/transient world relation (`feesPre cur` reduced by `amt`, all other words
   and transient slots preserved), `amt ≤ oldFees`, and the exact outgoing ETH or ERC-20 `transfer`
   spawn at `callNode`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4

/-- Selector constant for `collectProtocolFees(address,address,uint256)`. -/
def selCollectProtocolFees : Nat := selector "collectProtocolFees(address,address,uint256)"

theorem selCollectProtocolFees_eq : selCollectProtocolFees = 0x8161b874 := by decide +kernel

/-- Every node on the remaining spine after the `c130` call executes no `SSTORE`, `TSTORE`, `CALL`,
or `KECCAK256`. -/
def PostCallQuiet (nx : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine nx.run,
    ¬ IsSStoreNode w ∧ ¬ IsTStoreNode w ∧ IsCallNode w = false ∧ nodeHash w = []

/-- Node observer for `collectProtocolFees`: tracks hashed `feesPre cur` inputs, persistent stores to
`feesPre cur`, zero `TSTORE`s, and post-call quietness when the enclosing frame finished. -/
def collectFeesOb (cur : Address) : NodeOb where
  sstore := fun H w =>
    feesPre cur ∈ H ∧ (∀ x ∈ H, x = feesPre cur) ∧
      SStoreKey w = (hashSlot (feesPre cur) 0).toU256
  tstore := fun _ _ => False
  call := fun H w =>
    feesPre cur ∈ H ∧ (∀ x ∈ H, x = feesPre cur) ∧
      (∀ out sf nx, w.exit = .ok (.finished out sf) → w.parentNext = some nx → PostCallQuiet nx)
  finish := fun H _ => feesPre cur ∈ H ∧ (∀ x ∈ H, x = feesPre cur)

/-- Structured spine summary for a finished `collectProtocolFees` frame. -/
structure CollectFeesSpineData (F : Frame.Run.Node) where
  callNode : Frame.Run.Node
  callMem : callNode ∈ Frame.Run.spine F.run
  isCall : IsCallNode callNode = true
  uniqueCall : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = true → w = callNode
  noTStore : ∀ w ∈ Frame.Run.spine F.run, ¬ IsTStoreNode w
  amtLe :
    let cur := (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress
    let rawAmt := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
    let oldFees :=
      (F.start.state.world.state.get F.start.context.recipient).storage.get
        (hashSlot (feesPre cur) 0).toU256
    (if rawAmt = 0 then oldFees else rawAmt).toNat ≤ oldFees.toNat
  callPersistent :
    let cur := (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress
    let rawAmt := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
    let oldFees :=
      (F.start.state.world.state.get F.start.context.recipient).storage.get
        (hashSlot (feesPre cur) 0).toU256
    let amt := if rawAmt = 0 then oldFees else rawAmt
    (callNode.start.state.world.state.get F.start.context.recipient).storage.get
        (hashSlot (feesPre cur) 0).toU256 = oldFees - amt ∧
      ∀ k < 2 ^ 256, k ≠ hashSlot (feesPre cur) 0 →
        (callNode.start.state.world.state.get F.start.context.recipient).storage.get k.toU256 =
          (F.start.state.world.state.get F.start.context.recipient).storage.get k.toU256
  callTransient :
    callNode.start.state.world.transientStorage = F.start.state.world.transientStorage
  spawn : ∃ sp, nodeSpawn callNode = some sp ∧
    let curWord := Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)
    let recWord := Bytes.toU256 (F.start.context.calldata.sliceD 0x04 32 0)
    let rawAmt := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
    let oldFees :=
      (F.start.state.world.state.get F.start.context.recipient).storage.get
        (hashSlot (feesPre curWord.toAddress) 0).toU256
    let amt := if rawAmt = 0 then oldFees else rawAmt
    sp.child.message.kind = .call ∧
      sp.child.message.context.isStatic = false ∧
      sp.child.message.context.caller = F.start.context.recipient ∧
      (curWord.toAddress = 0 →
        sp.child.message.context.recipient = recWord.toAddress ∧
        sp.child.message.context.value = amt ∧
        sp.child.message.context.calldata = []) ∧
      (curWord.toAddress ≠ 0 →
        sp.child.message.context.recipient = curWord.toAddress ∧
        sp.child.message.context.value = 0 ∧
        calldataSelector sp.child.message.context.calldata = selTransfer ∧
        calldataWord sp.child.message.context.calldata 0x24 = amt)
  postQuiet : ∀ nx, callNode.parentNext = some nx → PostCallQuiet nx

section Common

private theorem byteEq_of_eq_l {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (hm : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (hm j)

private theorem run_exit_eq : ∀ {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {w : Frame.Run.Node},
    w ∈ Frame.Run.spine t → w.exit = out
  | _, _, .halt _, _, hw => by
    simp only [Frame.Run.spine, List.mem_singleton] at hw
    subst hw; rfl
  | _, _, .next _ rest, _, hw => by
    simp only [Frame.Run.spine, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rfl
    · exact run_exit_eq rest hw
  | _, _, .callDone _ _ _ rest, _, hw => by
    simp only [Frame.Run.spine, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rfl
    · exact run_exit_eq rest hw
  | _, _, .callRan _ _ _ _ rest, _, hw => by
    simp only [Frame.Run.spine, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rfl
    · exact run_exit_eq rest hw
  | _, _, .callDoneEnd _ _ _, _, hw => by
    simp only [Frame.Run.spine, List.mem_singleton] at hw
    subst hw; rfl
  | _, _, .callRanEnd _ _ _ _, _, hw => by
    simp only [Frame.Run.spine, List.mem_singleton] at hw
    subst hw; rfl

private theorem false_of_revertOnly_spine {nd : Frame.Run.Node} {f : SFunc} {out : Bytes}
    {sf : Frame.State} (hfin : nd.exit = .ok (.finished out sf))
    (hrev : sfuncIsRevertOnly f = true) (hs : SFunc.RunSpine cert nd f none) : False :=
  runp_revertOnly_fin (P := fun _ _ => False) hrev
    (hs.toRunP (ex := .finished out sf) (VisitOf.self nd.run) (fun _ => hfin))

private def retOrRevert : SFunc → Bool
  | .ret => true
  | .last l => l == .revert
  | .dest f => retOrRevert f
  | .next _ f => retOrRevert f
  | .pcAt _ f => retOrRevert f
  | .branch f g => retOrRevert f && retOrRevert g
  | _ => false

private theorem false_of_retOrRevert_none {nd : Frame.Run.Node} {f : SFunc} {out : Bytes}
    {sf : Frame.State} (hfin : nd.exit = .ok (.finished out sf))
    (hr : retOrRevert f = true) (hs : SFunc.RunSpine cert nd f none) : False := by
  induction f generalizing nd with
  | ret => cases hs
  | last l =>
    cases l with
    | revert => exact false_of_revertOnly_spine hfin rfl hs
    | stop | return_ | selfdestruct => cases hr
  | dest f ih =>
    cases hs with
    | dest _ hpn _ hs' => exact ih ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hr hs'
  | next _ f ih =>
    cases hs with
    | next _ _ hpn _ hs' => exact ih ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hr hs'
  | pcAt _ f ih =>
    cases hs with
    | pcAt _ _ hpn _ _ hs' => exact ih ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hr hs'
  | branch f g ihf ihg =>
    simp only [retOrRevert, Bool.and_eq_true] at hr
    cases hs with
    | zero _ _ hpn _ hs' => exact ihf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hr.1 hs'
    | succ _ _ _ _ hpn _ hs' => exact ihg ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hr.2 hs'
  | branchTo | jump | callNext | undefined => cases hr

private theorem spine_mem_of_parentNext {nd nx w : Frame.Run.Node}
    (hpn : nd.parentNext = some nx) (hw : w ∈ Frame.Run.spine nx.run) :
    w ∈ Frame.Run.spine nd.run := by
  rw [spine_of_parentNext_some hpn]
  exact List.mem_cons_of_mem _ hw

private theorem parentNext_sub {F nd nx : Frame.Run.Node}
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (hpn : nd.parentNext = some nx) :
    ∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run :=
  fun w hw => hsub w (spine_mem_of_parentNext hpn hw)

private theorem spine_chain_order : ∀ {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {w₁ w₂ : Frame.Run.Node},
    w₁ ∈ Frame.Run.spine t → w₂ ∈ Frame.Run.spine t →
    w₁ = w₂ ∨ (∃ nx₁, w₁.parentNext = some nx₁ ∧ w₂ ∈ Frame.Run.spine nx₁.run) ∨
      (∃ nx₂, w₂.parentNext = some nx₂ ∧ w₁ ∈ Frame.Run.spine nx₂.run)
  | _, _, .halt _, _, _, h₁, h₂ => by
    simp only [Frame.Run.spine, List.mem_singleton] at h₁ h₂
    subst h₁ h₂; exact Or.inl rfl
  | _, _, .next _ rest, _, _, h₁, h₂ => by
    simp only [Frame.Run.spine, List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl, h₂⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, h₁⟩)
    · exact spine_chain_order rest h₁ h₂
  | _, _, .callDone _ _ _ rest, _, _, h₁, h₂ => by
    simp only [Frame.Run.spine, List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl, h₂⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, h₁⟩)
    · exact spine_chain_order rest h₁ h₂
  | _, _, .callRan _ _ _ _ rest, _, _, h₁, h₂ => by
    simp only [Frame.Run.spine, List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl, h₂⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, h₁⟩)
    · exact spine_chain_order rest h₁ h₂
  | _, _, .callDoneEnd _ _ _, _, _, h₁, h₂ => by
    simp only [Frame.Run.spine, List.mem_singleton] at h₁ h₂
    subst h₁ h₂; exact Or.inl rfl
  | _, _, .callRanEnd _ _ _ _, _, _, h₁, h₂ => by
    simp only [Frame.Run.spine, List.mem_singleton] at h₁ h₂
    subst h₁ h₂; exact Or.inl rfl

private theorem not_static_of_sstore {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .sstore) s') : ctx.isStatic = false := by
  by_contra hst
  have htrue : ctx.isStatic = true := Bool.eq_true_of_not_eq_false hst
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    unfold SstoreRow.step at hm
    rw [htrue] at hm
    cases hrow : (SstoreRow.ofRules ctx.block.rules).staticFirst with
    | true => simp only [hrow, Bool.and_self, ↓reduceIte, reduceCtorEq] at hm
    | false =>
      simp only [hrow, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and] at hm
      split at hm; · cases hm
      split at hm; · cases hm
      split at hm; · cases hm
      split at hm; · cases hm
      split at hm <;> cases hm

private theorem decode_c126_spine {nd mid : Frame.Run.Node} {ctx : CallContext} {d : U256}
    {rest : List U256} {mem : Memory} {w0 : World}
    (hs : SFunc.RunSpine cert nd t_2d3f_c126 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) :
    mid.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD 4 32 0) :: rest ∧
      mid.start.state.memory.ByteEq mem ∧
      mid.start.state.world = w0 := by
  have run := hs.toRunP (ex := .reverted [] nd.start.state) (VisitOf.self nd.run) (fun h => by cases h)
  rw [hc] at run
  obtain ⟨_, hst', hm', hw'⟩ := c126_spec run hst hm hw
  exact ⟨hst', hm', hw'⟩

private theorem decode_c127_spine {nd mid : Frame.Run.Node} {ctx : CallContext} {d : U256}
    {rest : List U256} {mem : Memory} {w0 : World}
    (hs : SFunc.RunSpine cert nd t_2d62_c127 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) :
    mid.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0) :: rest ∧
      mid.start.state.memory.ByteEq mem ∧
      mid.start.state.world = w0 := by
  have run := hs.toRunP (ex := .reverted [] nd.start.state) (VisitOf.self nd.run) (fun h => by cases h)
  rw [hc] at run
  obtain ⟨_, hst', hm', hw'⟩ := c127_spec run hst hm hw
  exact ⟨hst', hm', hw'⟩

private theorem sub_c123_spine {nd mid : Frame.Run.Node} {ctx : CallContext} {a b ret : U256}
    {rest : List U256} {mem : Memory} {w0 : World}
    (hs : SFunc.RunSpine cert nd t_2fed_c123 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) :
    b.toNat ≤ a.toNat ∧
      mid.start.state.stack = (a - b) :: rest ∧
      mid.start.state.memory.ByteEq mem ∧
      mid.start.state.world = w0 := by
  have run := hs.toRunP (ex := .reverted [] nd.start.state) (VisitOf.self nd.run) (fun h => by cases h)
  rw [hc] at run
  exact c123_spec run hst hm hw

private theorem feesPre_eq_bytes (cur : Address) :
    cur.toU256.toBytes ++ (Bytes.toU256 [0x01]).toBytes = feesPre cur := by
  unfold feesPre mapPre addrWord wordOf
  rfl

private theorem feesPre_keccak (cur : Address) :
    (feesPre cur).keccak = (hashSlot (feesPre cur) 0).toU256 := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]

private theorem u256_iszero_iszero_eq_zero (x : U256) :
    (x.eqCheck 0).eqCheck 0 = 0 ↔ x = 0 := by
  rw [U256.eqCheck_eq_zero_iff]
  constructor
  · intro hne
    by_contra hx
    exact hne (U256.eqCheck_eq_zero_iff.mpr hx)
  · intro hx heq
    rw [hx] at heq
    exact absurd heq (by decide)

private theorem transfer_calldata_check (m : Memory) (fmp : Nat) (toWord amt : U256) :
    let selWord : U256 := Bytes.toU256
      [0xa9, 0x05, 0x9c, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00]
    let m1 := m.write fmp selWord.toBytes
    let m2 := m1.write (fmp + 4) (toWord &&& mask160).toBytes
    let m3 := m2.write (fmp + 0x24) amt.toBytes
    let cd := (m3.read fmp 0x44).1
    calldataSelector cd = selTransfer ∧ calldataWord cd 0x24 = amt := by
  intro selWord m1 m2 m3 cd
  have hlen32_to : (toWord &&& mask160).toBytes.length = 32 := U256.length_toBytes _
  have hlen32_amt : amt.toBytes.length = 32 := U256.length_toBytes _
  have hdisj_0_4 : m3.AgreeOn fmp (fmp + 4) m1 := by
    intro j hj1 hj2
    have d3 := Memory.agreeOn_write_of_disjoint m2 (fmp + 0x24) fmp (fmp + 4) amt.toBytes (.inr (by omega))
    have d2 := Memory.agreeOn_write_of_disjoint m1 (fmp + 4) fmp (fmp + 4) (toWord &&& mask160).toBytes
      (.inr (by omega))
    exact (d3 j hj1 hj2).trans (d2 j hj1 hj2)
  have h0_4 : (m3.read fmp 4).1 = [0xa9, 0x05, 0x9c, 0xbb] := by
    rw [Memory.read_eq_of_agreeOn hdisj_0_4]
    have h4 : (m1.read fmp 4).1 = selWord.toBytes.take 4 := by
      have hm1 : (m1.read fmp 32).1 = selWord.toBytes := by
        rw [← U256.length_toBytes selWord]; exact Memory.read_write_exact m fmp selWord.toBytes
      have h32 : (32 : Nat) = 4 + 28 := rfl
      rw [h32, Memory.read_append] at hm1
      have htake := congrArg (List.take 4) hm1
      rw [List.take_append_of_le_length (by rw [Memory.read_length]),
        List.take_of_length_le (by rw [Memory.read_length])] at htake
      exact htake
    rw [h4]; decide +kernel
  have h4_36 : (m3.read (fmp + 4) 32).1 = (toWord &&& mask160).toBytes := by
    rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint m2 (fmp + 0x24) (fmp + 4)
      (fmp + 4 + 32) amt.toBytes (.inr (by omega))), ← hlen32_to]
    exact Memory.read_write_exact m1 (fmp + 4) _
  have h36_68 : (m3.read (fmp + 0x24) 32).1 = amt.toBytes := by
    rw [← hlen32_amt]; exact Memory.read_write_exact m2 (fmp + 0x24) amt.toBytes
  have hcd : cd = [0xa9, 0x05, 0x9c, 0xbb] ++ (toWord &&& mask160).toBytes ++ amt.toBytes := by
    change (m3.read fmp (4 + 64)).1 = _
    rw [Memory.read_append, h0_4]
    change [0xa9, 0x05, 0x9c, 0xbb] ++ (m3.read (fmp + 4) (32 + 32)).1 = _
    rw [Memory.read_append, h4_36, show fmp + 4 + 32 = fmp + 0x24 from by omega, h36_68,
      List.append_assoc]
  constructor
  · unfold calldataSelector selTransfer
    rw [hcd, List.append_assoc, List.append_assoc, List.take_append_of_le_length (by decide)]
    decide +kernel
  · unfold calldataWord List.sliceD
    rw [hcd, List.append_assoc]
    have h36 : (36 : Nat) = ([0xa9, 0x05, 0x9c, 0xbb] ++ (toWord &&& mask160).toBytes).length := by
      rw [List.length_append, hlen32_to]; decide
    have hdrop36 :
        ([0xa9, 0x05, 0x9c, 0xbb] ++ ((toWord &&& mask160).toBytes ++ amt.toBytes)).drop 36 =
          amt.toBytes := by
      rw [← List.append_assoc, h36, List.drop_left]
    have htakeD : ∀ (n : Nat) (xs : List UInt8) (d : UInt8),
        xs.length = n → List.takeD n xs d = xs := by
      intro n
      induction n with
      | zero =>
        intro xs d hx
        cases xs with
        | nil => rfl
        | cons => cases hx
      | succ n ih =>
        intro xs d hx
        cases xs with
        | nil => cases hx
        | cons x xs =>
          simp only [List.takeD]
          exact congrArg (x :: ·) (ih xs d (Nat.succ.inj hx))
    rw [show (0x24 : Nat) = 36 by decide, hdrop36, htakeD 32 amt.toBytes 0 hlen32_amt,
      U256.toU256_toBytes]

end Common

section PostCallQuiet

private theorem postStep_of_opQuietH {w : Frame.Run.Node}
    (h : OpQuietH (w.start.context.code.getOp w.start.pc) = true) :
    ¬ IsSStoreNode w ∧ ¬ IsTStoreNode w ∧ IsCallNode w = false ∧ nodeHash w = [] := by
  refine ⟨fun hs => ?_, fun ht => ?_, Bool.eq_false_iff.mpr fun hct => ?_, nodeHash_of_ne fun hk => ?_⟩
  · rw [hs.1] at h; simp only [OpQuietH, Bool.false_eq_true] at h
  · rw [show w.start.context.code.getOp w.start.pc = _ from ht] at h
    simp only [OpQuietH, Bool.false_eq_true] at h
  · obtain ⟨m, hm⟩ := isCallNode_getOp hct
    rw [hm] at h; simp only [OpQuietH, Bool.false_eq_true] at h
  · rw [hk] at h; simp only [OpQuietH, Bool.false_eq_true] at h

/-- A destination followed by STOP performs no call, storage write or hash. -/
theorem PostCallQuiet.dest_stop {mid : Frame.Run.Node}
    (hs : SFunc.RunSpine cert mid (.dest (.last .stop)) none) : PostCallQuiet mid := by
  cases hs with
  | dest op next _ tail =>
    cases tail with
    | last halt _ done _ =>
      intro w mem
      rw [spine_of_parentNext_some next, List.mem_cons] at mem
      rcases mem with rfl | later
      · exact postStep_of_opQuietH (quietH_jump op)
      · rw [spine_of_parentNext_none done, List.mem_singleton] at later
        subst w
        have stop : _ = some (Op.halt .stop) := halt
        refine ⟨fun h => ?_, fun h => ?_, Bool.eq_false_iff.mpr (fun h => ?_), nodeHash_of_ne (fun h => ?_)⟩
        · rw [h.1] at stop; cases stop
        · rw [show _ = some (Op.next (.plain .tstore)) from h] at stop; cases stop
        · obtain ⟨_, eq⟩ := isCallNode_getOp h; rw [eq] at stop; cases stop
        · rw [h] at stop; cases stop

private theorem postCallQuiet_t_07a2_c11 {mid : Frame.Run.Node}
    (hs : SFunc.RunSpine cert mid t_07a2_c11 none) :
    PostCallQuiet mid := by
  dsimp only [t_07a2_c11] at hs
  cases hs with
  | dest hop0 hpn0 _ hs =>
  cases hs with
  | next hop1 _ hpn1 _ hs =>
  cases hs with
  | next hop2 _ hpn2 _ hs =>
  cases hs with
  | next hop3 _ hpn3 _ hs =>
  cases hs with
  | next hop4 _ hpn4 _ hs =>
  cases hs with
  | next hop5 _ hpn5 _ hs =>
  cases hs with
  | last hop6 _ hpn6 _ =>
    intro w hw
    rw [spine_of_parentNext_some hpn0, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop0)
    rw [spine_of_parentNext_some hpn1, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by rw [show w.start.context.code.getOp w.start.pc = _ from hop1]; rfl)
    rw [spine_of_parentNext_some hpn2, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by rw [show w.start.context.code.getOp w.start.pc = _ from hop2]; rfl)
    rw [spine_of_parentNext_some hpn3, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by rw [show w.start.context.code.getOp w.start.pc = _ from hop3]; rfl)
    rw [spine_of_parentNext_some hpn4, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by rw [show w.start.context.code.getOp w.start.pc = _ from hop4]; rfl)
    rw [spine_of_parentNext_some hpn5, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by rw [show w.start.context.code.getOp w.start.pc = _ from hop5]; rfl)
    rw [spine_of_parentNext_none hpn6, List.mem_singleton] at hw
    subst hw
    have hc : w.start.context.code.getOp w.start.pc = some (.halt .return_) := hop6
    refine ⟨fun hs' => ?_, fun ht' => ?_, Bool.eq_false_iff.mpr fun hcl' => ?_,
      nodeHash_of_ne fun hk => ?_⟩
    · rw [hs'.1] at hc; cases hc
    · rw [show w.start.context.code.getOp w.start.pc = _ from ht'] at hc; cases hc
    · obtain ⟨m, hm⟩ := isCallNode_getOp hcl'; rw [hm] at hc; cases hc
    · rw [hk] at hc; cases hc

private theorem postCallQuiet_of_quietH_mid {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesQuietH cert.prog quietMask = true)
    (hf : f.quietH quietMask = true) (hs : SFunc.RunSpine cert nd f (some mid))
    (hmid : PostCallQuiet mid) : PostCallQuiet nd := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | last _ _ _ _ => cases hend
  | callHalt _ _ _ _ _ _ _ => cases hend
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih hf.1 hmid hend w hw
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih hf.2 hmid hend w hw
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih hf.1 hmid hend w hw
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih (entry_quietH_of_mask hent hf.2 hg) hmid hend w hw
  | next hop _ hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by rw [show w.start.context.code.getOp w.start.pc = _ from hop]; exact hf.1)
    · exact ih hf.2 hmid hend w hw
  | dest hop hpn _ _ ih =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih hf hmid hend w hw
  | jump _ hg hop hpn _ _ ih =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih (entry_quietH_of_mask hent hf hg) hmid hend w hw
  | ret _ hop hpn _ =>
    obtain ⟨rfl⟩ := Option.some.inj hend.symm
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact hmid w hw
  | pcAt hAt _ hpn _ _ _ ih =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (by
        have hc : w.start.context.code.getOp w.start.pc = some (.next (.plain .pc)) := hAt
        rw [hc]; rfl)
    · exact ih hf hmid hend w hw
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact postStep_of_opQuietH (quietH_jump hop)
    · exact ih1 (entry_quietH_of_mask hent hf.1 hg) (fun u hu => ih2 hf.2 hmid hend u hu) rfl w hw

private def finalMessageTree : SFunc → Bool
  | .dest f => finalMessageTree f
  | .branch f g => finalMessageTree f && finalMessageTree g
  | .next op f => if OpQuiet (some (.next op)) then finalMessageTree f else f.quietH quietMask && retOrRevert f
  | _ => false

/-- A checked prefix leads to one possible message instruction. Its returning
suffix inherits the caller's absence of stores, calls and hashes. -/
private theorem finalMessage_path {f : SFunc} {nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    {out : Bytes} {sf : Frame.State} (hs : SFunc.RunSpine cert nd f ek) (finished : nd.exit = .ok (.finished out sf))
    (shape : finalMessageTree f = true) (post : ∀ mid, ek = some mid → PostCallQuiet mid) :
    ∃ site resumed, QuietPrefix nd site ∧ site.parentNext = some resumed ∧ PostCallQuiet resumed := by
  have advance {n nx : Frame.Run.Node} (next : n.parentNext = some nx) (quiet : OpQuiet n.start.getOp = true)
      (walk : ∃ site resumed, QuietPrefix nx site ∧ site.parentNext = some resumed ∧ PostCallQuiet resumed) :
      ∃ site resumed, QuietPrefix n site ∧ site.parentNext = some resumed ∧ PostCallQuiet resumed := by
    obtain ⟨site, resumed, path, later, tail⟩ := walk
    exact ⟨site, resumed, (QuietPrefix.step next quiet).trans path, later, tail⟩
  induction f generalizing nd with
  | dest f ih =>
    cases hs with
    | dest op next _ tail =>
      exact advance next ((congrArg OpQuiet op).trans rfl) (ih tail ((Blanc.Lift.parentNext_context next).2.trans finished) shape)
  | branch f g ihf ihg =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp shape
    cases hs with
    | zero _ op next _ tail =>
      exact advance next ((congrArg OpQuiet op).trans rfl) (ihf tail ((Blanc.Lift.parentNext_context next).2.trans finished) left)
    | succ _ _ _ op next _ tail =>
      exact advance next ((congrArg OpQuiet op).trans rfl) (ihg tail ((Blanc.Lift.parentNext_context next).2.trans finished) right)
  | next op f ih =>
    cases hs with
    | next checked _ next _ tail =>
      have done := (Blanc.Lift.parentNext_context next).2.trans finished
      dsimp only [finalMessageTree] at shape
      split at shape
      · rename_i quiet
        exact advance next ((congrArg OpQuiet checked).trans quiet) (ih tail done shape)
      · obtain ⟨kept, returns⟩ := Bool.and_eq_true_iff.mp shape
        refine ⟨_, _, .refl _, next, ?_⟩
        cases ek with
        | none => exact (false_of_retOrRevert_none done returns tail).elim
        | some mid => exact postCallQuiet_of_quietH_mid entriesQuietH_ok kept tail (post mid rfl)
  | branchTo | ret | jump | callNext | last | undefined | pcAt => cases shape

/-- From the shared currency-transfer entry, both branches have a quiet prefix to
their possible call, followed by a parent suffix without storage writes or calls. -/
theorem currency_transfer_path {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_31f8_c130 ek) (finished : nd.exit = .ok (.finished out sf))
    (post : ∀ mid, ek = some mid → PostCallQuiet mid) :
    ∃ site resumed, QuietPrefix nd site ∧ site.parentNext = some resumed ∧ PostCallQuiet resumed :=
  finalMessage_path hs finished (by decide +kernel) post

private theorem postCallQuiet_histOk (cur : Address) :
    ∀ {r : Frame.Running} {exOut : Except Fault Frame.Exit} (t : Frame.Run r (.exit exOut))
      (H : List Bytes),
      (∀ w ∈ Frame.Run.spine t,
        ¬ IsSStoreNode w ∧ ¬ IsTStoreNode w ∧ IsCallNode w = false ∧ nodeHash w = []) →
      feesPre cur ∈ H → (∀ x ∈ H, x = feesPre cur) →
      HistOk (collectFeesOb cur) H (Frame.Run.spine t)
  | r, exOut, .halt hhalt, H, hpq, hIn, hAll => by
    have hself := hpq _ (spine_self_mem (⟨r, exOut, .halt hhalt⟩ : Frame.Run.Node))
    unfold Frame.Run.spine HistOk
    exact ⟨⟨fun hs => False.elim (hself.1 hs), fun ht => False.elim (hself.2.1 ht),
      fun hc => absurd hc (by rw [hself.2.2.1]; decide), fun _ => ⟨hIn, hAll⟩⟩, trivial⟩
  | r, exOut, .next hnx rest, H, hpq, hIn, hAll => by
    have hself := hpq _ (spine_self_mem (⟨r, exOut, .next hnx rest⟩ : Frame.Run.Node))
    have hat : (collectFeesOb cur).At H ⟨r, exOut, .next hnx rest⟩ :=
      ⟨fun hs => False.elim (hself.1 hs), fun ht => False.elim (hself.2.1 ht),
        fun hc => absurd hc (by rw [hself.2.2.1]; decide), fun hf => ⟨hIn, hAll⟩⟩
    unfold Frame.Run.spine HistOk
    refine ⟨hat, ?_⟩
    rw [hself.2.2.2, List.append_nil]
    exact postCallQuiet_histOk cur rest H
      (fun w hw => hpq w (by simp only [Frame.Run.spine, List.mem_cons]; exact Or.inr hw)) hIn hAll
  | r, exOut, .callDone h1 h2 h3 h4, _, hpq, _, _ => by
    have hself := hpq _ (spine_self_mem (⟨r, exOut, .callDone h1 h2 h3 h4⟩ : Frame.Run.Node))
    have hc : IsCallNode ⟨r, exOut, .callDone h1 h2 h3 h4⟩ = true := rfl
    exact absurd hc (by rw [hself.2.2.1]; decide)
  | r, exOut, .callRan h1 h2 h3 h4 h5, _, hpq, _, _ => by
    have hself := hpq _ (spine_self_mem (⟨r, exOut, .callRan h1 h2 h3 h4 h5⟩ : Frame.Run.Node))
    have hc : IsCallNode ⟨r, exOut, .callRan h1 h2 h3 h4 h5⟩ = true := rfl
    exact absurd hc (by rw [hself.2.2.1]; decide)
  | r, exOut, .callDoneEnd h1 h2 h3, _, hpq, _, _ => by
    have hself := hpq _ (spine_self_mem (⟨r, exOut, .callDoneEnd h1 h2 h3⟩ : Frame.Run.Node))
    have hc : IsCallNode ⟨r, exOut, .callDoneEnd h1 h2 h3⟩ = true := rfl
    exact absurd hc (by rw [hself.2.2.1]; decide)
  | r, exOut, .callRanEnd h1 h2 h3 h4, _, hpq, _, _ => by
    have hself := hpq _ (spine_self_mem (⟨r, exOut, .callRanEnd h1 h2 h3 h4⟩ : Frame.Run.Node))
    have hc : IsCallNode ⟨r, exOut, .callRanEnd h1 h2 h3 h4⟩ = true := rfl
    exact absurd hc (by rw [hself.2.2.1]; decide)

private theorem spineSegH_t_07a2_c11 {cur : Address} {mid : Frame.Run.Node} {H : List Bytes}
    (hH : feesPre cur ∈ H ∧ ∀ x ∈ H, x = feesPre cur)
    (hs : SFunc.RunSpine cert mid t_07a2_c11 none) :
    SpineSegH (collectFeesOb cur) (fun _ _ => False) H mid none := by
  have hpq := postCallQuiet_t_07a2_c11 hs
  rcases mid with ⟨r, exOut, t⟩
  exact ⟨[], fun _ => postCallQuiet_histOk cur t H hpq hH.1 hH.2, fun _ hm => by cases hm⟩

private theorem c130_call_tail_spineH {cur : Address} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {H : List Bytes}
    (hH : feesPre cur ∈ H ∧ ∀ x ∈ H, x = feesPre cur)
    (hf : f.quietH quietMask = true)
    (hrr : retOrRevert f = true)
    (hs : SFunc.RunSpine cert nd (.next (.message .call) f) endN)
    (hend : ∀ mid, endN = some mid → PostCallQuiet mid) :
    SpineSegH (collectFeesOb cur) (fun H' mid => H' = H ∧ endN = some mid) H nd endN := by
  cases hs with
  | next hop _ hpn _ hs' =>
    have hquiet_post : ∀ out sf nx, nd.exit = .ok (.finished out sf) →
        nd.parentNext = some nx → PostCallQuiet nx := by
      intro out sf nx hfin hnx
      rw [hpn] at hnx
      obtain ⟨rfl⟩ := Option.some.inj hnx
      cases endN with
      | none =>
        exact False.elim (false_of_retOrRevert_none
          ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrr hs')
      | some mid =>
        exact postCallQuiet_of_quietH_mid entriesQuietH_ok hf hs' (hend mid rfl)
    have hget : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) := hop
    have hnh : nodeHash nd = [] := nodeHash_of_ne (by rw [hget]; intro h; cases h)
    have hat : (collectFeesOb cur).At H nd := by
      refine ⟨fun hs => ?_, fun ht => ?_, fun _ => ⟨hH.1, hH.2, hquiet_post⟩, fun hfn => ?_⟩
      · rw [hs.1] at hget; cases hget
      · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hget; cases hget
      · obtain ⟨l, hl⟩ := isFinishNode_getOp hfn; rw [hl] at hget; cases hget
    refine SpineSegH.cons hpn hat ?_
    rw [hnh, List.append_nil]
    exact cpsH_quiet entriesQuietH_ok hf hs' fun mid hm => ⟨rfl, hm⟩

end PostCallQuiet

section SpineHistPart

private theorem cpsH_gas {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (g : U256), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_gas hrun
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn
      (k _ _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hctx) (hst ▸ hst')
        (byteEq_of_eq_l hmem' hmem))

syntax "step_h_nk" : tactic

open Lean in
macro_rules
  | `(tactic| step_h_nk) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsH_push $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_dup $hs $hc $hst rfl $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_swap $hs $hc $hst rfl $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_binary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_mstore $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_mload $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_unary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_pop $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_dest $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_binary_shift (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldataload_w $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_caller $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldatasize $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_callvalue $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_gas $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cpsH_sload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cpsH_tload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm))

macro "step_h_nk_all" : tactic => `(tactic| repeat step_h_nk)

private theorem c130_spineH_of_stack {cur : Address} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ctx : CallContext}
    {curWord recWord amt ret130 : U256} {rest : List U256} {mem : Memory} {H : List Bytes}
    (hH : feesPre cur ∈ H ∧ ∀ x ∈ H, x = feesPre cur)
    (hs : SFunc.RunSpine cert nd t_31f8_c130 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = curWord :: recWord :: amt :: ret130 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hend : ∀ mid, endN = some mid →
      PostCallQuiet mid ∧ SpineSegH (collectFeesOb cur) (fun _ _ => False) H mid none) :
    SpineSegH (collectFeesOb cur) (fun _ _ => False) H nd none := by
  have hseg : SpineSegH (collectFeesOb cur) (fun H' mid => H' = H ∧ endN = some mid) H nd endN := by
    dsimp only [t_31f8_c130] at hs
    step_h_nk_all
    try norm_stack hst
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_3219_c130] at hs
      step_h_nk_all
      try norm_stack hst
      exact c130_call_tail_spineH hH (by decide +kernel) (by decide +kernel) hs
        (fun mid hm => (hend mid hm).1)
    · intro nd _ hs hc hst hm
      dsimp only [t_32ea_c130] at hs
      step_h_nk_all
      try norm_stack hst
      exact c130_call_tail_spineH hH (by decide +kernel) (by decide +kernel) hs
        (fun mid hm => (hend mid hm).1)
  obtain ⟨Hm, h1, h2⟩ := hseg
  cases endN with
  | none =>
    exact ⟨[], fun _ => h1 (fun _ hm => by cases hm), fun _ hm => by cases hm⟩
  | some mid =>
    obtain ⟨rfl, _⟩ := h2 mid rfl
    obtain ⟨_, hmid_hist, _⟩ := (hend mid rfl).2
    refine ⟨[], fun _ => h1 fun m hm => ?_, fun _ hm => by cases hm⟩
    obtain ⟨rfl⟩ := Option.some.inj hm
    exact hmid_hist (fun _ hc => by cases hc)

private theorem c11_collectFees_spineH {cur : Address} {nd : Frame.Run.Node} {ctx : CallContext}
    {curWord recWord amt selWord : U256} {mem : Memory} {H : List Bytes}
    (hH : ∀ x ∈ H, x = feesPre cur)
    (hs : SFunc.RunSpine cert nd t_0cd3_c11 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      cur.toU256 :: curWord :: recWord :: amt :: (Nat.toU256 0x7a2) :: amt ::
        (Bytes.toU256 [0x20]) :: selWord :: [])
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (collectFeesOb cur) (fun _ _ => False) H nd none := by
  dsimp only [t_0cd3_c11] at hs
  step_h_nk_all
  rw [show (Bytes.toU256 []).toNat = 0 by decide,
    show (Bytes.toU256 [0x20]).toNat = 0x20 by decide] at hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  rw [show (Bytes.toU256 []).toNat = 0 by decide,
    show (Bytes.toU256 [0x40]).toNat = 0x40 by decide] at hst ⊢
  rw [clear_delta_preimage, feesPre_eq_bytes] at hst ⊢
  have hH' : feesPre cur ∈ H ++ [feesPre cur] ∧ ∀ x ∈ H ++ [feesPre cur], x = feesPre cur := by
    refine ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hH x hx
    · exact List.mem_singleton.mp hx
  step_h_nk_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (Qk := fun _ mid => ∃ sval : U256, mid.start.state.stack =
      (sval - amt) ::
        (feesPre cur).keccak :: curWord :: recWord :: amt :: (Nat.toU256 0x7a2) :: amt ::
        (Bytes.toU256 [0x20]) :: selWord :: [] ∧
      mid.start.state.memory.ByteEq
        ((mem.write 0 cur.toU256.toBytes).write 0x20 (Bytes.toU256 [0x01]).toBytes))
    (fun nx g mid hg hs hc hst hm => by
      rw [show cert.prog[123]? = some t_2fed_c123 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      obtain ⟨_, hst', hm', _⟩ := sub_c123_spine hs hc hst hm rfl
      exact ⟨_, hst', hm'⟩)
    fun nx mid e _ _ _ _ _ hc hq hs => ?_
  obtain ⟨sval, hst, hm⟩ := hq
  dsimp only [t_0ce8_c11] at hs
  step_h_nk_all
  cases hs with
  | next hop hrun hpn _ hs =>
    obtain ⟨hst', hmem'⟩ := step_sstore hst hrun
    have hc' := (Blanc.Lift.parentNext_context hpn).1.trans hc
    have hop' : nx.start.context.code.getOp nx.start.pc = some (.next (.plain .sstore)) := hop
    have hnh : nodeHash nx = [] := nodeHash_of_ne (by rw [hop']; intro h; cases h)
    have hat : (collectFeesOb cur).At (H ++ [feesPre cur]) nx := by
      refine ⟨fun _ => ?_, fun ht => ?_, fun hcl => ?_, fun hfn => ?_⟩
      · refine ⟨hH'.1, hH'.2, ?_⟩
        unfold SStoreKey
        rw [hst]
        exact feesPre_keccak cur
      · rw [show nx.start.context.code.getOp nx.start.pc = _ from ht] at hop'; cases hop'
      · obtain ⟨m, hm⟩ := isCallNode_getOp hcl; rw [hm] at hop'; cases hop'
      · obtain ⟨l, hl⟩ := isFinishNode_getOp hfn; rw [hl] at hop'; cases hop'
    refine SpineSegH.cons hpn hat ?_
    rw [hnh, List.append_nil]
    have hc := hc'
    have hst := hst'
    have hm := byteEq_of_eq_l hmem' hm
    step_h_nk_all
    cases hs with
    | callHalt d' hg hop_c hpn_c pb_c hs_c =>
      have hc'' := (Blanc.Lift.parentNext_context hpn_c).1.trans hc
      have hpb := pb_c.stack_eq
      rw [hst, List.singleton_append] at hpb
      have hst_c := (List.cons.inj hpb).2.symm
      have hm_c := byteEq_of_eq_l (PopBurn.memory_eq pb_c) hm
      have h130 : cert.prog[130]? = some t_31f8_c130 := rfl
      rw [h130] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact SpineSegH.step_quiet (quietH_jump hop_c) hpn_c
        (c130_spineH_of_stack hH' hs_c hc'' hst_c hm_c (fun _ hm => by cases hm))
    | @callRet _ _ mid130 _ e130 _ _ _ d' he130 hg130 hop_c hpn_c pb_c hs1 hstk1 hs2 =>
      have hc'' := (Blanc.Lift.parentNext_context hpn_c).1.trans hc
      have hpb := pb_c.stack_eq
      rw [hst, List.singleton_append] at hpb
      have hst_c := (List.cons.inj hpb).2.symm
      have hm_c := byteEq_of_eq_l (PopBurn.memory_eq pb_c) hm
      have h130 : cert.prog[130]? = some t_31f8_c130 := rfl
      rw [h130] at hg130
      obtain ⟨rfl⟩ := Option.some.inj hg130
      refine SpineSegH.step_quiet (quietH_jump hop_c) hpn_c
        (c130_spineH_of_stack hH' hs1 hc'' hst_c hm_c (fun m hm => ?_))
      obtain ⟨rfl⟩ := Option.some.inj hm
      exact ⟨postCallQuiet_t_07a2_c11 hs2, spineSegH_t_07a2_c11 hH' hs2⟩

private theorem c10_collectFees_spineH {cur : Address} {nd : Frame.Run.Node} {ctx : CallContext}
    {cond curWord recWord rawAmt selWord : U256} {mem : Memory} {H : List Bytes}
    (hH : ∀ x ∈ H, x = feesPre cur)
    (hs : SFunc.RunSpine cert nd t_0cb2_c10 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = cond :: cur.toU256 :: rawAmt :: curWord :: recWord :: selWord :: [])
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (collectFeesOb cur) (fun _ _ => False) H nd none := by
  dsimp only [t_0cb2_c10] at hs
  step_h_nk_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_0cb7_c10] at hs
    step_h_nk_all
    try norm_stack hst
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_0cc3_c10] at hs
      step_h_nk_all
      rw [show (Bytes.toU256 []).toNat = 0 by decide,
        show (Bytes.toU256 [0x20]).toNat = 0x20 by decide] at hm
      apply cpsH_keccak256 hs hc hst hm
      intro nd hs hc hst hm
      rw [show (Bytes.toU256 []).toNat = 0 by decide,
        show (Bytes.toU256 [0x40]).toNat = 0x40 by decide] at hst ⊢
      rw [clear_delta_preimage, feesPre_eq_bytes] at hst ⊢
      have hH' : ∀ x ∈ H ++ [feesPre cur], x = feesPre cur := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hH x hx
        · exact List.mem_singleton.mp hx
      step_h_nk; step_h_nk; step_h_nk; step_h_nk
      exact c11_collectFees_spineH hH' hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_0cef_c10] at hs
      step_h_nk_all
      try norm_stack hst
      apply cpsH_jump hs hc hst hm
      intro nd g hg hs hc hst hm
      rw [show cert.prog[11]? = some t_0cd3_c11 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c11_collectFees_spineH hH hs hc hst hm
  · intro nd _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)

/-- **Spine history theorem for `collectProtocolFees`** (`0x8161b874`). -/
theorem collectFees_spineHist {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (hsel : calldataSelector F.start.context.calldata = selCollectProtocolFees) :
    SpineHist
      (collectFeesOb (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress) [] F := by
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have hword := calldataWord_shr_of_selector (hsel.trans selCollectProtocolFees_eq) (by decide)
  refine (manager_dispatch_spine hword (by decide)
    (show (findSelector (Nat.toU256 0x8161b874) 32 c0_dispatch_head).map Subtype.val = some 226 by
      decide +kernel)
    spine rfl entered.stack (Memory.ByteEq.refl _)
    fun _ _ found hs hc hst hm => ?_).spineHist
  rw [show cert.prog[226]? = some t_0c31_c226 from rfl, Option.some.injEq] at found
  subst found
  dsimp only [t_0c31_c226] at hs
  step_h_nk_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_0c37_c226] at hs
    step_h_nk_all
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_0c61_c226] at hs
      step_h_nk_all
      refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack =
          [Bytes.toU256 (r.context.calldata.sliceD 4 32 0), Nat.toU256 0x8161b874] ∧
          mid.start.state.memory.ByteEq _)
        (fun nx g mid hg hs hc hst hm => by
          rw [show cert.prog[126]? = some t_2d3f_c126 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          obtain ⟨hst', hm', _⟩ := decode_c126_spine hs hc hst hm rfl
          exact ⟨hst', hm'⟩)
        fun nx mid e _ _ _ _ _ hc hq hs => ?_
      obtain ⟨hst, hm⟩ := hq
      dsimp only [t_0c68_c226] at hs
      step_h_nk_all
      refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack =
          [Bytes.toU256 (r.context.calldata.sliceD 0x24 32 0),
           Bytes.toU256 (r.context.calldata.sliceD 4 32 0), Nat.toU256 0x8161b874] ∧
          mid.start.state.memory.ByteEq _)
        (fun nx g mid hg hs hc hst hm => by
          rw [show cert.prog[127]? = some t_2d62_c127 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          obtain ⟨hst', hm', _⟩ := decode_c127_spine hs hc hst hm rfl
          exact ⟨hst', hm'⟩)
        fun nx mid e _ _ _ _ _ hc hq hs => ?_
      obtain ⟨hst, hm⟩ := hq
      dsimp only [t_0c70_c226] at hs
      step_h_nk_all
      apply cpsH_branch hs hc hst hm
      · intro nd _ hs hc hst hm
        dsimp only [t_0c93_c226] at hs
        step_h_nk_all
        try norm_stack hst
        have hcurMask : (Bytes.toU256 (r.context.calldata.sliceD 0x24 32 0)).and
            (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
              0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) =
            (Bytes.toU256 (r.context.calldata.sliceD 0x24 32 0)).toAddress.toU256 :=
          mask160_and_toAddress_toU256 _
        rw [hcurMask] at hst
        apply cpsH_branch hs hc hst hm
        · intro nd _ hs hc hst hm
          exact c10_collectFees_spineH (fun _ h => by cases h) hs hc hst hm
        · intro nd _ hs hc hst hm
          dsimp only [t_0d1f_c226] at hs
          step_h_nk_all
          apply cpsH_jump hs hc hst hm
          intro nd g hg hs hc hst hm
          rw [show cert.prog[10]? = some t_0cb2_c10 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c10_collectFees_spineH (fun _ h => by cases h) hs hc hst hm
      · intro nd _ hs _ _ _
        exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
    · intro nd _ hs _ _ _
      exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  · intro nd _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)

end SpineHistPart

section WorldCallPart

private theorem cf_dest {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State}
    {P : Prop}
    (hs : SFunc.RunSpine cert nd (.dest f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | dest _ hpn hb hs' =>
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Burn.stack_eq hb).trans hst)
      (byteEq_of_eq_l (Burn.memory_eq hb) hm) ((Burn.world_eq hb).trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_push {F nd : Frame.Run.Node} {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World}
    {out : Bytes} {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_push hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) (hst ▸ hst')
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_dup {F nd : Frame.Run.Node} {i : Fin 16} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {v : U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', hw'⟩ := step_dup hv' hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) (hst ▸ hst')
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_swap {F nd : Frame.Run.Node} {i : Fin 16} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {x y : U256} {xs : List U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_swap hst hy hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_pop {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {x : U256} {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .pop) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_pop hst hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_unary {F nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256} {cost : Nat}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {x : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State} {P : Prop}
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_unary hf hst hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_binary {F nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {x y : U256}
    {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State} {P : Prop}
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary hf hst hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_binary_shift {F nd : Frame.Run.Node} {op : PlainOp} {fn : U256 → U256 → U256}
    {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {x y : U256}
    {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State} {P : Prop}
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary_shift hf hst hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'
      (byteEq_of_eq_l hmem' hm) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_mstore {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {i x : U256} {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mstore hst hrun
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'
      (byteEq_of_eq_l hmem' (Memory.byteEq_write_congr hm _ _)) (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_mload {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {i : U256} {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mload hst hrun
    have hm1 := hmem'.trans hm
    have hword : nd.start.state.memory.wordAt i.toNat = mem.wordAt i.toNat :=
      congrArg Bytes.toU256 (Memory.read_eq_of_byteEq hm i.toNat 32)
    rw [hword] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' hm1 (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_keccak256 {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {i sz : U256} {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (mem.read i.toNat sz.toNat).1.keccak :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_keccak256 hst hrun
    have hm1 := hmem'.trans hm
    have hread := Memory.read_eq_of_byteEq hm i.toNat sz.toNat
    rw [hread] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' hm1 (hw'.trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_calldataload {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {x : U256} {rest : List U256} {mem : Memory} {w0 : World} {out : Bytes}
    {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldataload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_calldataload hst hrun
    rw [hc] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_calldatasize {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State}
    {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldatasize) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 ctx.calldata.length :: st →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_calldatasize hrun
    rw [hc, hst] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_callvalue {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State}
    {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .callvalue) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_callvalue hrun
    rw [hc, hst] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_caller {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State}
    {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .caller) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_caller hrun
    rw [hc, hst] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_sload {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {skey : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {out : Bytes} {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (w0.state.get ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_sload hst hrun
    rw [hc, hw] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_tload {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {tkey : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {out : Bytes} {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .tload) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tkey :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (w0.transientStorage.getD ctx.recipient .empty).get tkey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_tload hst hrun
    rw [hc, hw] at hst'
    exact k _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_gas {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State}
    {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .gas) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx (g : U256), SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_gas hrun
    rw [hst] at hst'
    exact k _ _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_returndatasize {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State}
    {P : Prop}
    (hs : SFunc.RunSpine cert nd (.next (.plain .returndatasize) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx (rdsz : U256), SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rdsz :: st → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | next _ hrun hpn _ hs' =>
    obtain ⟨pc, args, rest, hs_w, hmem', hw', hout⟩ := step_word_ok (op := .returndatasize) rfl hrun
    dsimp only [WordRow.context, Words.toList] at hs_w hout
    rw [List.nil_append] at hs_w
    rw [← hs_w] at hout
    rw [hst] at hout
    exact k _ _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hout (byteEq_of_eq_l hmem' hm)
      (hw'.trans hw) ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_branch {F nd : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {d w : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {out : Bytes} {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.branch f g) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | zero d' _ hpn pb hs' =>
    have hpb := pb.stack_eq; rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb; obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    exact kz _ hw0 hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)
  | succ d' w' hnz _ hpn pb hs' =>
    have hpb := pb.stack_eq; rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb; obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact knz _ (hweq.symm ▸ hnz) hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_branchTo {F nd : Frame.Run.Node} {f : SFunc} {kIdx : Nat}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {d w : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.branchTo f kIdx) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      nx.exit = .ok (.finished out sf) → (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P)
    (knz : ∀ nx g, w ≠ 0 → cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | toZero d' _ hpn pb hs' =>
    have hpb := pb.stack_eq; rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb; obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    exact kz _ hw0 hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)
  | toSucc d' w' hnz hg _ hpn pb hs' =>
    have hpb := pb.stack_eq; rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb; obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact knz _ _ (hweq.symm ▸ hnz) hg hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem cf_jump {F nd : Frame.Run.Node} {jIdx : Nat} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {out : Bytes} {sf : Frame.State} {P : Prop}
    (hs : SFunc.RunSpine cert nd (.jump jIdx) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx g, cert.prog[jIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | jump d' hg _ hpn pb hs' =>
    have hpb := pb.stack_eq; rw [hst, List.singleton_append] at hpb
    exact k _ _ hg hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) (List.cons.inj hpb).2.symm
      (byteEq_of_eq_l (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw)
      ((Blanc.Lift.parentNext_context hpn).2.trans hfin) (parentNext_sub hsub hpn)

private theorem false_of_revertOnly_anyEnd {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (hfin : nd.exit = .ok (.finished out sf)) (hrev : sfuncIsRevertOnly f = true)
    (hs : SFunc.RunSpine cert nd f endN) : False := by
  cases endN with
  | none => exact false_of_revertOnly_spine hfin hrev hs
  | some mid =>
    induction f generalizing nd with
    | ret | branchTo | jump | callNext | undefined => cases hrev
    | last l =>
      cases l with
      | revert => cases hs
      | stop | return_ | selfdestruct => cases hrev
    | dest _ ih =>
      cases hs with
      | dest _ hpn _ hs' => exact ih ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrev hs'
    | next _ _ ih =>
      cases hs with
      | next _ _ hpn _ hs' => exact ih ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrev hs'
    | pcAt _ _ ih =>
      cases hs with
      | pcAt _ _ hpn _ _ hs' => exact ih ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrev hs'
    | branch _ _ ihf ihg =>
      simp only [sfuncIsRevertOnly, Bool.and_eq_true] at hrev
      cases hs with
      | zero _ _ hpn _ hs' => exact ihf ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrev.1 hs'
      | succ _ _ _ _ hpn _ hs' => exact ihg ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrev.2 hs'

private theorem runSpine_some_sub {F nd mid : Frame.Run.Node} {c : Cert} {f : SFunc}
    (hs : SFunc.RunSpine c nd f (some mid))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run) :
    ∀ w ∈ Frame.Run.spine mid.run, w ∈ Frame.Run.spine F.run := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | succ _ _ _ _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | toZero _ _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | toSucc _ _ _ _ _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | last => cases hend
  | next _ _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | dest _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | jump _ _ _ hpn _ _ ih => exact ih (parentNext_sub hsub hpn) hend
  | ret _ _ hpn _ => cases hend; exact parentNext_sub hsub hpn
  | callHalt => cases hend
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 =>
    exact ih2 (ih1 (parentNext_sub hsub hpn) rfl) hend
  | pcAt _ _ hpn _ _ _ ih => exact ih (parentNext_sub hsub hpn) hend

private theorem cf_callNext_some {F nd : Frame.Run.Node} {kIdx : Nat} {g f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {d : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State} {P : Prop}
    (hg : cert.prog[kIdx]? = some g) (hrr : retOrRevert g = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx mid, SFunc.RunSpine cert nx g (some mid) → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      SFunc.RunSpine cert mid f endN → mid.start.context = ctx →
      mid.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine mid.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  cases hs with
  | callHalt d' hg' _ hpn _ hs' =>
    rw [hg] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact False.elim (false_of_retOrRevert_none ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hrr hs')
  | @callRet _ _ mid _ _ _ _ _ d' _ hg' _ hpn pb hs1 _ hs2 =>
    rw [hg] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hc_nx := (Blanc.Lift.parentNext_context hpn).1.trans hc
    have hc_mid := hs1.end_context.1.trans hc_nx
    have hfin_mid := hs1.end_context.2.trans ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    have hsub_mid := runSpine_some_sub hs1 (parentNext_sub hsub hpn)
    exact k _ mid hs1 hc_nx (List.cons.inj hpb).2.symm
      (byteEq_of_eq_l (PopBurn.memory_eq pb) hm) ((PopBurn.world_eq pb).trans hw)
      hs2 hc_mid hfin_mid hsub_mid

open Lean in
macro "step_cf" : tactic => do
  let hs := mkIdent `hs
  let hc := mkIdent `hc
  let hst := mkIdent `hst
  let hm := mkIdent `hm
  let hw := mkIdent `hw
  let hfin := mkIdent `hfin
  let hsub := mkIdent `hsub
  let nx := mkIdent `nx
  `(tactic|
    first
    | refine cf_dest $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_push $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_dup $hs $hc $hst rfl $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_swap $hs $hc $hst rfl $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_pop $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_mstore $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_mload $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_calldataload $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_calldatasize $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_callvalue $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_caller $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_sload $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_tload $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_returndatasize $hs $hc $hst $hm $hw $hfin $hsub fun $nx _ $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_unary rfl $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_binary rfl $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_
    | refine cf_binary_shift rfl $hs $hc $hst $hm $hw $hfin $hsub fun $nx $hs $hc $hst $hm $hw $hfin $hsub => ?_)

macro "step_cf_all" : tactic => `(tactic| repeat step_cf)

private theorem route_to_entry {F nd : Frame.Run.Node} {sel : U256} {tree : SFunc} {index : Nat}
    {ctx : CallContext} {mem : Memory} {w0 : World} {out : Bytes} {sf : Frame.State} {P : Prop}
    (route : SelectorRoute sel tree index)
    (hs : SFunc.RunSpine cert nd tree none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0) (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (k : ∀ nx g, cert.prog[index]? = some g → SFunc.RunSpine cert nx g none →
      nx.start.context = ctx → nx.start.state.stack = [sel] → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  induction route generalizing nd with
  | hit eq =>
    step_cf_all
    refine cf_branchTo hs hc hst hm hw hfin hsub (fun _ hw0 _ _ _ _ _ _ _ => ?_)
      (fun nx g _ hg hs hc hst hm hw hfin hsub => k nx g hg hs hc hst hm hw hfin hsub)
    exact False.elim ((U256.eqCheck_eq_zero_iff.mp hw0) eq.symm)
  | miss ne rest ih =>
    step_cf_all
    refine cf_branchTo hs hc hst hm hw hfin hsub
      (fun nx _ hs hc hst hm hw hfin hsub => ih hs hc hst hm hw hfin hsub k)
      (fun _ _ hwnz _ _ _ _ _ _ _ _ => ?_)
    exact False.elim (ne (U256.eqCheck_ne_zero_iff.mp hwnz).symm)

private theorem dispatch_to_226 {F : Frame.Run.Node} {out : Bytes} {sf : Frame.State} {P : Prop}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok (.finished out sf))
    (hsel : calldataSelector F.start.context.calldata = selCollectProtocolFees)
    (k : ∀ nx, SFunc.RunSpine cert nx t_0c31_c226 none →
      nx.start.context = F.start.context →
      nx.start.state.stack = [Nat.toU256 0x8161b874] →
      nx.start.state.memory.ByteEq c0InitMem →
      nx.start.state.world = F.start.state.world →
      nx.exit = .ok (.finished out sf) →
      (∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run) → P) : P := by
  rcases F with ⟨r, exOut, run⟩
  obtain rfl : exOut = .ok (.finished out sf) := exitEq
  let F0 : Frame.Run.Node := ⟨r, .ok (.finished out sf), run⟩
  have stops : Stops (.finished out sf) := trivial
  have hspine := lift_sound_spine cert_check (cert_law _) (codeEq.trans code_eq_managerCode.symm)
    entered.pc stops run
  obtain ⟨f, found, hs⟩ := hspine
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have hs : SFunc.RunSpine cert F0 t_0000_c0 none := hs
  have hc : F0.start.context = r.context := rfl
  have hst : F0.start.state.stack = [] := entered.stack
  have hm : F0.start.state.memory.ByteEq Memory.empty := by
    have he := entered.memory
    exact fun _ => by change r.state.machine.memory.byteAt _ = _; rw [he]
  have hw : F0.start.state.world = r.state.world := rfl
  have hfin : F0.exit = .ok (.finished out sf) := rfl
  have hsub : ∀ w ∈ Frame.Run.spine F0.run, w ∈ Frame.Run.spine F0.run := fun _ hx => hx
  dsimp only [t_0000_c0] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun _ _ hs _ _ _ _ hfin _ => False.elim (false_of_revertOnly_spine hfin (by decide +kernel) hs))
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
  dsimp only [t_0012_c0] at hs
  step_cf_all
  have hword : Bytes.toU256 (r.context.calldata.sliceD 0 32 0) >>> 224 = Nat.toU256 0x8161b874 :=
    calldataWord_shr_of_selector (hsel.trans selCollectProtocolFees_eq) (by decide)
  rw [show (Bytes.toU256 []).toNat = 0 from rfl,
    show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl, hword] at hst
  refine cf_branch hs hc hst hm hw hfin hsub (fun nx _ hs hc hst hm hw hfin hsub => ?_)
    (fun _ hwnz _ _ _ _ _ _ _ => False.elim (absurd (U256.eqCheck_ne_zero_iff.mp hwnz) (by decide)))
  norm_stack hst
  dsimp only [t_0023_c0] at hs
  refine cf_pop hs hc hst hm hw hfin hsub fun nx hs hc hst hm hw hfin hsub => ?_
  obtain ⟨route⟩ : Nonempty (SelectorRoute (Nat.toU256 0x8161b874) c0_dispatch_head 226) := by
    have lookup : (findSelector (Nat.toU256 0x8161b874) 32 c0_dispatch_head).map Subtype.val = some 226 := by
      decide +kernel
    cases hit : findSelector (Nat.toU256 0x8161b874) 32 c0_dispatch_head with
    | none => rw [hit] at lookup; cases lookup
    | some p =>
      have eq : p.val = 226 := Option.some.inj (by simpa only [hit, Option.map_some] using lookup)
      exact ⟨eq ▸ p.property⟩
  have hm_init : nx.start.state.memory.ByteEq c0InitMem := by
    rw [show (Bytes.toU256 [0x40]).toNat = 0x40 by decide] at hm
    exact hm
  dsimp only [c0_dispatch_head] at route
  refine route_to_entry route hs hc hst hm_init hw hfin hsub fun nx g hg hs hc hst hm hw hfin hsub => ?_
  rw [show cert.prog[226]? = some t_0c31_c226 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact k nx hs hc hst hm hw hfin hsub

private theorem callsFrom_eq_nil_of_noCall :
    ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
      (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat),
      (∀ w ∈ Frame.Run.spine t, IsCallNode w = false) →
      Frame.Run.callsFrom t path kept frameStart enclosing counter = []
  | _, _, .halt _, _, _, _, _, _, _ => by simp only [Frame.Run.callsFrom]
  | _, _, .next _ rest, _, _, _, _, _, hsp => by
    rw [Frame.Run.callsFrom]
    exact callsFrom_eq_nil_of_noCall rest _ _ _ _ _ fun w hw =>
      hsp w (by simp only [Frame.Run.spine, List.mem_cons]; exact Or.inr hw)
  | r, out, .callDone s f c rest, _, _, _, _, _, hsp => by
    have hc := hsp ⟨r, out, .callDone s f c rest⟩ (spine_self_mem ⟨r, out, .callDone s f c rest⟩)
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_eq_false] at hc
  | r, out, .callRan s f child res rest, _, _, _, _, _, hsp => by
    have hc := hsp ⟨r, out, .callRan s f child res rest⟩ (spine_self_mem ⟨r, out, .callRan s f child res rest⟩)
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_eq_false] at hc
  | r, out, .callDoneEnd s f c, _, _, _, _, _, hsp => by
    have hc := hsp ⟨r, out, .callDoneEnd s f c⟩ (spine_self_mem ⟨r, out, .callDoneEnd s f c⟩)
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_eq_false] at hc
  | r, out, .callRanEnd s f child res, _, _, _, _, _, hsp => by
    have hc := hsp ⟨r, out, .callRanEnd s f child res⟩ (spine_self_mem ⟨r, out, .callRanEnd s f child res⟩)
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_eq_false] at hc

private theorem msgCall_is_spawn {F nx : Frame.Run.Node} {f_post : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {wMid : World}
    {gas target value ii size oi os : U256} {rest : List U256} {mem : Memory}
    {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nx (.next (.message .call) f_post) endN)
    (hc : nx.start.context = ctx)
    (hst : nx.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nx.start.state.memory.ByteEq mem) (hw : nx.start.state.world = wMid)
    (hfin : nx.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run)
    (hn : ctx.block.rules.stateGas = none)
    (hquiet : f_post.quietH quietMask = true)
    (hpost : ∀ mid, endN = some mid → PostCallQuiet mid)
    (hfail : ∀ sx, sx.start.context = ctx → sx.start.state.stack = (0 : U256) :: rest →
      sx.exit = .ok (.finished out sf) → SFunc.RunSpine cert sx f_post endN → False) :
    ∃ callNode ∈ Frame.Run.spine F.run,
      IsCallNode callNode = true ∧
      callNode.start.state.world = wMid ∧
      ∃ sp, nodeSpawn callNode = some sp ∧
        sp.child.message.kind = .call ∧
        sp.child.message.context.isStatic = ctx.isStatic ∧
        sp.child.message.context.caller = ctx.recipient ∧
        sp.child.message.context.recipient = target.toAddress ∧
        sp.child.message.context.value = value ∧
        sp.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 := by
  cases hs with
  | next hop hrun hpn hstep hs' =>
    have hmem_call : nx ∈ Frame.Run.spine F.run := hsub nx (spine_self_mem nx)
    rcases nx with ⟨r, exOut, t⟩
    cases t with
    | halt _ => cases hpn
    | next hst_next tremain =>
      exfalso
      have hnc : ∀ w ∈ Frame.Run.spine tremain, IsCallNode w = false := by
        cases endN with
        | none =>
          have hhist := hs'.hist_of_quiet
            (O := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => False, fun _ _ => True⟩)
            (H := []) entriesQuietH_ok hquiet (fun _ h => by cases h)
          obtain ⟨rfl⟩ := Option.some.inj hpn
          change ∀ w ∈ Frame.Run.spine tremain, IsCallNode w = false
          intro w hw
          cases hc_w : IsCallNode w
          · rfl
          · exfalso
            have hx : ∀ H ws, HistOk ⟨fun _ _ => True, fun _ _ => True, fun _ _ => False, fun _ _ => True⟩ H ws →
                w ∈ ws → IsCallNode w = true → False := by
              intro H ws hk hmem hc_t
              induction ws generalizing H with
              | nil => cases hmem
              | cons u us ih =>
                rcases List.mem_cons.mp hmem with rfl | hmem
                · exact hk.1.2.2.1 hc_t
                · exact ih _ hk.2 hmem
            exact hx [] _ hhist hw hc_w
        | some mid =>
          obtain ⟨rfl⟩ := Option.some.inj hpn
          have hpq := postCallQuiet_of_quietH_mid entriesQuietH_ok hquiet hs' (hpost mid rfl)
          exact fun w hw => (hpq w hw).2.2.1
      have hsin : StepIn ⟨r, exOut, .next hst_next tremain⟩ ctx r.state (.message .call) _ :=
        ⟨hc ▸ hrun, ⟨r, exOut, .next hst_next tremain⟩, VisitOf.self _, hc, rfl, hstep, _, hpn, rfl⟩
      rcases stepIn_call_spawn_or_refuse hst hn hsin with
        ⟨hst_sx, _⟩ | ⟨c, hc_mem, _⟩
      · exact hfail _ ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst_sx
          ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hs'
      · have hnil : Frame.Run.calls (.next hst_next tremain) = [] := by
          unfold Frame.Run.calls
          rw [Frame.Run.callsFrom]
          exact callsFrom_eq_nil_of_noCall tremain [] true false [] 0 hnc
        rw [hnil] at hc_mem
        cases hc_mem
    | @callDone _ f_sp _ _ v_sp _ _ hsp_s he_s hr_s rest_sp =>
      have hcall : IsCallNode ⟨r, exOut, .callDone hsp_s he_s hr_s rest_sp⟩ = true := rfl
      let sp : Spawn := ⟨f_sp, v_sp, true, false⟩
      have hsp : nodeSpawn ⟨r, exOut, .callDone hsp_s he_s hr_s rest_sp⟩ = some sp := rfl
      have hstep_sp : ∃ pending pc', step r = .ok (.spawn sp.child pending pc') :=
        ⟨_, _, hsp_s⟩
      obtain ⟨pending, pc', hstep_sp⟩ := hstep_sp
      rw [step_of_next hop] at hstep_sp
      have hout := Except.ok.inj hstep_sp
      dsimp only [NextOp.step] at hout
      have hcall_msg : MessageOp.step r.context r.state .call = .spawn sp.child pending := by
        cases hm0 : MessageOp.step r.context r.state .call with
        | done ex => rw [hm0] at hout; cases ex <;> cases hout
        | spawn ch p => rw [hm0] at hout; cases hout; rfl
      obtain ⟨hk, hist, hcal, hrec, hval, hcd, _, _, _, _, _⟩ :=
        message_step_spawn_eq_of_call hst (by rw [hc]; exact hn) hcall_msg
      rw [hc] at hist hcal
      rw [Memory.read_eq_of_byteEq hm ii.toNat size.toNat] at hcd
      exact ⟨_, hmem_call, hcall, hw, sp, hsp, hk, hist, hcal, hrec, hval, hcd⟩
    | @callRan _ f_sp _ _ _ raw_sp _ _ hsp_s he_s hrun_s hr_s rest_sp =>
      have hcall : IsCallNode ⟨r, exOut, .callRan hsp_s he_s hrun_s hr_s rest_sp⟩ = true := rfl
      let sp : Spawn := ⟨f_sp, raw_sp >>= settle f_sp, false, Frame.settlementCommits f_sp raw_sp⟩
      have hsp : nodeSpawn ⟨r, exOut, .callRan hsp_s he_s hrun_s hr_s rest_sp⟩ = some sp := rfl
      have hstep_sp : ∃ pending pc', step r = .ok (.spawn sp.child pending pc') :=
        ⟨_, _, hsp_s⟩
      obtain ⟨pending, pc', hstep_sp⟩ := hstep_sp
      rw [step_of_next hop] at hstep_sp
      have hout := Except.ok.inj hstep_sp
      dsimp only [NextOp.step] at hout
      have hcall_msg : MessageOp.step r.context r.state .call = .spawn sp.child pending := by
        cases hm0 : MessageOp.step r.context r.state .call with
        | done ex => rw [hm0] at hout; cases ex <;> cases hout
        | spawn ch p => rw [hm0] at hout; cases hout; rfl
      obtain ⟨hk, hist, hcal, hrec, hval, hcd, _, _, _, _, _⟩ :=
        message_step_spawn_eq_of_call hst (by rw [hc]; exact hn) hcall_msg
      rw [hc] at hist hcal
      rw [Memory.read_eq_of_byteEq hm ii.toNat size.toNat] at hcd
      exact ⟨_, hmem_call, hcall, hw, sp, hsp, hk, hist, hcal, hrec, hval, hcd⟩
    | @callDoneEnd _ f_sp _ _ v_sp _ hsp_s he_s hr_s =>
      have hcall : IsCallNode ⟨r, exOut, .callDoneEnd hsp_s he_s hr_s⟩ = true := rfl
      let sp : Spawn := ⟨f_sp, v_sp, true, false⟩
      have hsp : nodeSpawn ⟨r, exOut, .callDoneEnd hsp_s he_s hr_s⟩ = some sp := rfl
      have hstep_sp : ∃ pending pc', step r = .ok (.spawn sp.child pending pc') :=
        ⟨_, _, hsp_s⟩
      obtain ⟨pending, pc', hstep_sp⟩ := hstep_sp
      rw [step_of_next hop] at hstep_sp
      have hout := Except.ok.inj hstep_sp
      dsimp only [NextOp.step] at hout
      have hcall_msg : MessageOp.step r.context r.state .call = .spawn sp.child pending := by
        cases hm0 : MessageOp.step r.context r.state .call with
        | done ex => rw [hm0] at hout; cases ex <;> cases hout
        | spawn ch p => rw [hm0] at hout; cases hout; rfl
      obtain ⟨hk, hist, hcal, hrec, hval, hcd, _, _, _, _, _⟩ :=
        message_step_spawn_eq_of_call hst (by rw [hc]; exact hn) hcall_msg
      rw [hc] at hist hcal
      rw [Memory.read_eq_of_byteEq hm ii.toNat size.toNat] at hcd
      exact ⟨_, hmem_call, hcall, hw, sp, hsp, hk, hist, hcal, hrec, hval, hcd⟩
    | @callRanEnd _ f_sp _ _ _ raw_sp _ hsp_s he_s hrun_s hr_s =>
      have hcall : IsCallNode ⟨r, exOut, .callRanEnd hsp_s he_s hrun_s hr_s⟩ = true := rfl
      let sp : Spawn := ⟨f_sp, raw_sp >>= settle f_sp, false, Frame.settlementCommits f_sp raw_sp⟩
      have hsp : nodeSpawn ⟨r, exOut, .callRanEnd hsp_s he_s hrun_s hr_s⟩ = some sp := rfl
      have hstep_sp : ∃ pending pc', step r = .ok (.spawn sp.child pending pc') :=
        ⟨_, _, hsp_s⟩
      obtain ⟨pending, pc', hstep_sp⟩ := hstep_sp
      rw [step_of_next hop] at hstep_sp
      have hout := Except.ok.inj hstep_sp
      dsimp only [NextOp.step] at hout
      have hcall_msg : MessageOp.step r.context r.state .call = .spawn sp.child pending := by
        cases hm0 : MessageOp.step r.context r.state .call with
        | done ex => rw [hm0] at hout; cases ex <;> cases hout
        | spawn ch p => rw [hm0] at hout; cases hout; rfl
      obtain ⟨hk, hist, hcal, hrec, hval, hcd, _, _, _, _, _⟩ :=
        message_step_spawn_eq_of_call hst (by rw [hc]; exact hn) hcall_msg
      rw [hc] at hist hcal
      rw [Memory.read_eq_of_byteEq hm ii.toNat size.toNat] at hcd
      exact ⟨_, hmem_call, hcall, hw, sp, hsp, hk, hist, hcal, hrec, hval, hcd⟩

private theorem u256_mask160_eq_zero_iff (w : U256) :
    (w.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = 0) ↔ w.toAddress = 0 := by
  rw [show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 from rfl,
    show w.and mask160 = w &&& mask160 from rfl, mask160_and_toAddress_toU256]
  constructor
  · intro h
    rw [← toAddress_toU256 w.toAddress, h]
    rfl
  · intro h
    rw [h]
    rfl

private theorem u256_and_zero_val (x : U256) : x.and 0 = 0 :=
  U256.toNat_inj _ 0 (by rw [U256.toNat_and, U256.toNat_zero, Nat.and_zero])

/-- The shared currency-transfer helper makes its native or token call at the supplied world. -/
theorem currency_transfer_call {F nx : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {wMid : World} {curWord recWord amt ret130 : U256}
    {rest : List U256} {mem : Memory} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nx t_31f8_c130 endN) (hc : nx.start.context = ctx)
    (hst : nx.start.state.stack = curWord :: recWord :: amt :: ret130 :: rest)
    (hm : nx.start.state.memory.ByteEq mem) (hw : nx.start.state.world = wMid)
    (hfin : nx.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nx.run, w ∈ Frame.Run.spine F.run)
    (hn : ctx.block.rules.stateGas = none)
    (hfmp : mem.wordAt 0x40 = Bytes.toU256 [0xa0])
    (hpost : ∀ mid, endN = some mid → PostCallQuiet mid) :
    ∃ callNode ∈ Frame.Run.spine F.run,
      IsCallNode callNode = true ∧
      callNode.start.state.world = wMid ∧
      ∃ sp, nodeSpawn callNode = some sp ∧
        sp.child.message.kind = .call ∧
        sp.child.message.context.isStatic = ctx.isStatic ∧
        sp.child.message.context.caller = ctx.recipient ∧
        (curWord.toAddress = 0 →
          sp.child.message.context.recipient = recWord.toAddress ∧
          sp.child.message.context.value = amt ∧
          sp.child.message.context.calldata = []) ∧
        (curWord.toAddress ≠ 0 →
          sp.child.message.context.recipient = curWord.toAddress ∧
          sp.child.message.context.value = 0 ∧
          calldataSelector sp.child.message.context.calldata = selTransfer ∧
          calldataWord sp.child.message.context.calldata 0x24 = amt) := by
  dsimp only [t_31f8_c130] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx hzero hs hc hst hm hw hfin hsub => ?_)
    (fun nx hnz hs hc hst hm hw hfin hsub => ?_)
  · have hcur0 : curWord.toAddress = 0 := (u256_mask160_eq_zero_iff curWord).mp hzero
    dsimp only [t_3219_c130] at hs
    step_cf_all
    refine cf_gas hs hc hst hm hw hfin hsub fun nx g hs hc hst hm hw hfin hsub => ?_
    obtain ⟨callNode, hmem, hcall, hcw, sp, hsp, hk, hist, hcal, hrec, hval, hcd⟩ :=
      msgCall_is_spawn hs hc hst hm hw hfin hsub hn (by decide +kernel) hpost
        fun sx hcs hsts hfin_sx hss => by
          have hm_sx : sx.start.state.memory.ByteEq sx.start.state.memory := fun _ => rfl
          have hw_sx : sx.start.state.world = sx.start.state.world := rfl
          have hsub_sx : ∀ w ∈ Frame.Run.spine sx.run, w ∈ Frame.Run.spine sx.run := fun _ hx => hx
          have hs := hss; have hc := hcs; have hst := hsts; have hm := hm_sx
          have hw := hw_sx; have hfin := hfin_sx; have hsub := hsub_sx
          step_cf_all
          refine cf_branch hs hc hst hm hw hfin hsub
            (fun _ hz _ _ _ _ _ _ _ => absurd hz (by decide))
            (fun _ _ hs _ _ _ _ hfin _ => false_of_revertOnly_anyEnd hfin (by decide +kernel) hs)
    refine ⟨callNode, hmem, hcall, hcw, sp, hsp, hk, hist, hcal, ?_, fun hne => absurd hcur0 hne⟩
    intro _
    rw [hcd, show (Bytes.toU256 []).toNat = 0 from rfl]
    refine ⟨hrec, hval, ?_⟩
    unfold Memory.read
    rfl
  · have hcurne : curWord.toAddress ≠ 0 := fun h => hnz ((u256_mask160_eq_zero_iff curWord).mpr h)
    dsimp only [t_32ea_c130] at hs
    step_cf_all
    rw [show (Bytes.toU256 [0x40]).toNat = 0x40 by decide, hfmp] at hst hm
    refine cf_gas hs hc hst hm hw hfin hsub fun nx g hs hc hst hm hw hfin hsub => ?_
    obtain ⟨callNode, hmem, hcall, hcw, sp, hsp, hk, hist, hcal, hrec, hval, hcd⟩ :=
      msgCall_is_spawn hs hc hst hm hw hfin hsub hn (by decide +kernel) hpost
        fun sx hcs hsts hfin_sx hss => by
          have hm_sx : sx.start.state.memory.ByteEq sx.start.state.memory := fun _ => rfl
          have hw_sx : sx.start.state.world = sx.start.state.world := rfl
          have hsub_sx : ∀ w ∈ Frame.Run.spine sx.run, w ∈ Frame.Run.spine sx.run := fun _ hx => hx
          have hs := hss; have hc := hcs; have hst := hsts; have hm := hm_sx
          have hw := hw_sx; have hfin := hfin_sx; have hsub := hsub_sx
          step_cf_all
          rw [show ∀ x : U256, x.and 0 = 0 from fun x => u256_and_zero_val x] at hst
          refine cf_branch hs hc hst hm hw hfin hsub
            (fun _ hz _ _ _ _ _ _ _ => absurd hz (by decide))
            (fun _ _ hs _ _ _ _ hfin _ => false_of_revertOnly_anyEnd hfin (by decide +kernel) hs)
    refine ⟨callNode, hmem, hcall, hcw, sp, hsp, hk, hist, hcal, fun hz => absurd hz hcurne, ?_⟩
    intro _
    rw [show (Bytes.toU256 [0x44]).toNat = 0x44 by decide,
      show (Bytes.toU256 [0xa0] + Bytes.toU256 [0x04]).toNat = 0xa0 + 4 by decide,
      show (Bytes.toU256 [0xa0] + Bytes.toU256 [0x24]).toNat = 0xa0 + 0x24 by decide,
      show (160 : Nat) = 0xa0 from rfl,
      show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 from rfl,
      show ∀ w : U256, w.and mask160 = w &&& mask160 from fun _ => rfl] at hcd
    have htc := transfer_calldata_check mem 0xa0 recWord amt
    rw [hcd]
    exact ⟨hrec, hval.trans (by rfl), htc.1, htc.2⟩

private theorem mwrite2_wordAt_40 (mem : Memory) (cur : Address) :
    ((mem.write 0 cur.toU256.toBytes).write 0x20 (Bytes.toU256 [0x01]).toBytes).wordAt 0x40 =
      mem.wordAt 0x40 := by
  have ha := Memory.agreeOn_write_of_lt (mem.write 0 cur.toU256.toBytes) 0x40 (0x40 + 32) 0x20
    (Bytes.toU256 [0x01]).toBytes (by rw [U256.length_toBytes])
  have hb := Memory.agreeOn_write_of_lt mem 0x40 (0x40 + 32) 0 cur.toU256.toBytes
    (by rw [U256.length_toBytes]; decide)
  exact congrArg Bytes.toU256 (Memory.read_eq_of_agreeOn (ha.trans hb))

private theorem c11_collectFees_call {F nd : Frame.Run.Node} {cur : Address}
    {ctx : CallContext} {w0 : World} {curWord recWord amt selWord : U256}
    {mem : Memory} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_0cd3_c11 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      cur.toU256 :: curWord :: recWord :: amt :: (Nat.toU256 0x7a2) :: amt ::
        (Bytes.toU256 [0x20]) :: selWord :: [])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (hn : ctx.block.rules.stateGas = none)
    (hfmp : mem.wordAt 0x40 = Bytes.toU256 [0xa0]) :
    let oldFees := (w0.state.get ctx.recipient).storage.get (hashSlot (feesPre cur) 0).toU256
    amt.toNat ≤ oldFees.toNat ∧
      ctx.isStatic = false ∧
      ∃ callNode ∈ Frame.Run.spine F.run,
        IsCallNode callNode = true ∧
        (callNode.start.state.world.state.get ctx.recipient).storage.get
            (hashSlot (feesPre cur) 0).toU256 = oldFees - amt ∧
        (∀ k < 2 ^ 256, k ≠ hashSlot (feesPre cur) 0 →
          (callNode.start.state.world.state.get ctx.recipient).storage.get k.toU256 =
            (w0.state.get ctx.recipient).storage.get k.toU256) ∧
        callNode.start.state.world.transientStorage = w0.transientStorage ∧
        ∃ sp, nodeSpawn callNode = some sp ∧
          sp.child.message.kind = .call ∧
          sp.child.message.context.isStatic = false ∧
          sp.child.message.context.caller = ctx.recipient ∧
          (curWord.toAddress = 0 →
            sp.child.message.context.recipient = recWord.toAddress ∧
            sp.child.message.context.value = amt ∧
            sp.child.message.context.calldata = []) ∧
          (curWord.toAddress ≠ 0 →
            sp.child.message.context.recipient = curWord.toAddress ∧
            sp.child.message.context.value = 0 ∧
            calldataSelector sp.child.message.context.calldata = selTransfer ∧
            calldataWord sp.child.message.context.calldata 0x24 = amt) := by
  dsimp only [t_0cd3_c11] at hs
  step_cf_all
  refine cf_keccak256 hs hc hst hm hw hfin hsub fun nx hs hc hst hm hw hfin hsub => ?_
  rw [show (Bytes.toU256 []).toNat = 0 by decide,
    show (Bytes.toU256 [0x20]).toNat = 0x20 by decide] at hst hm
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 by decide,
    clear_delta_preimage, feesPre_eq_bytes, feesPre_keccak] at hst
  step_cf_all
  refine cf_callNext_some (kIdx := 123) rfl (by decide +kernel) hs hc hst hm hw hfin hsub
    fun nx mid hs1 hc1 hst1 hm1 hw1 hs2 hc2 hfin2 hsub2 => ?_
  obtain ⟨hle, hst_mid, hm_mid, hw_mid⟩ := sub_c123_spine hs1 hc1 hst1 hm1 hw1
  have hs := hs2; have hc := hc2; have hst := hst_mid; have hm := hm_mid
  have hw := hw_mid; have hfin := hfin2; have hsub := hsub2
  dsimp only [t_0ce8_c11] at hs
  step_cf_all
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hstat := not_static_of_sstore hrun
    rw [hc] at hstat
    obtain ⟨hst_s, hmem_s, htr_s, hsl_self, hsl_other, -, -⟩ := step_sstore_world hst hrun
    have hctx_s := (Blanc.Lift.parentNext_context hpn).1.trans hc
    have hfin_s := (Blanc.Lift.parentNext_context hpn).2.trans hfin
    have hsub_s := parentNext_sub hsub hpn
    have hm_s := byteEq_of_eq_l hmem_s hm
    rw [hc] at hsl_self hsl_other
    rw [hw] at htr_s hsl_other
    have h_fmp : ((mem.write 0 cur.toU256.toBytes).write 0x20 (Bytes.toU256 [0x01]).toBytes).wordAt 0x40 =
        Bytes.toU256 [0xa0] :=
      (mwrite2_wordAt_40 mem cur).trans hfmp
    refine cf_push hs' hctx_s hst_s hm_s rfl hfin_s hsub_s fun nx hs hc hst hm hw hfin hsub => ?_
    cases hs with
    | callHalt d' hg _ hpn_c pb hs_c =>
      have h130 : cert.prog[130]? = some t_31f8_c130 := rfl
      rw [h130] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have hpb := pb.stack_eq; rw [hst, List.singleton_append] at hpb
      obtain ⟨callNode, hmem_c, hcall_c, hcw_c, sp, hsp_c, hk_c, hist_c, hcal_c, h0_c, hne_c⟩ :=
        currency_transfer_call hs_c ((Blanc.Lift.parentNext_context hpn_c).1.trans hc)
          (List.cons.inj hpb).2.symm (byteEq_of_eq_l (PopBurn.memory_eq pb) hm)
          (PopBurn.world_eq pb) ((Blanc.Lift.parentNext_context hpn_c).2.trans hfin)
          (parentNext_sub hsub hpn_c) hn h_fmp (fun _ h => by cases h)
      rw [hstat] at hist_c
      have hwc := hcw_c.trans hw
      refine ⟨hle, hstat, callNode, hmem_c, hcall_c, hwc ▸ hsl_self,
        fun k hk hne => hwc ▸ hsl_other k.toU256 (fun heq => hne (by
          have hn := congrArg U256.toNat heq
          rw [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt
            (show hashSlot (feesPre cur) 0 < 2 ^ 256 from Nat.mod_lt _ (by decide))] at hn
          exact hn)),
        hwc ▸ htr_s, sp, hsp_c, hk_c, hist_c, hcal_c, h0_c, hne_c⟩
    | @callRet _ _ mid130 _ _ _ _ _ d' _ hg _ hpn_c pb hs1 _ hs2 =>
      have h130 : cert.prog[130]? = some t_31f8_c130 := rfl
      rw [h130] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have hpb := pb.stack_eq; rw [hst, List.singleton_append] at hpb
      obtain ⟨callNode, hmem_c, hcall_c, hcw_c, sp, hsp_c, hk_c, hist_c, hcal_c, h0_c, hne_c⟩ :=
        currency_transfer_call hs1 ((Blanc.Lift.parentNext_context hpn_c).1.trans hc)
          (List.cons.inj hpb).2.symm (byteEq_of_eq_l (PopBurn.memory_eq pb) hm)
          (PopBurn.world_eq pb) ((Blanc.Lift.parentNext_context hpn_c).2.trans hfin)
          (parentNext_sub hsub hpn_c) hn h_fmp
          (fun m hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact postCallQuiet_t_07a2_c11 hs2)
      rw [hstat] at hist_c
      have hwc := hcw_c.trans hw
      refine ⟨hle, hstat, callNode, hmem_c, hcall_c, hwc ▸ hsl_self,
        fun k hk hne => hwc ▸ hsl_other k.toU256 (fun heq => hne (by
          have hn := congrArg U256.toNat heq
          rw [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt
            (show hashSlot (feesPre cur) 0 < 2 ^ 256 from Nat.mod_lt _ (by decide))] at hn
          exact hn)),
        hwc ▸ htr_s, sp, hsp_c, hk_c, hist_c, hcal_c, h0_c, hne_c⟩

private theorem c10_collectFees_call {F nd : Frame.Run.Node} {cur : Address}
    {ctx : CallContext} {w0 : World} {cond curWord recWord rawAmt selWord : U256}
    {mem : Memory} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_0cb2_c10 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = cond :: cur.toU256 :: rawAmt :: curWord :: recWord :: selWord :: [])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hsub : ∀ w ∈ Frame.Run.spine nd.run, w ∈ Frame.Run.spine F.run)
    (hn : ctx.block.rules.stateGas = none)
    (hfmp : mem.wordAt 0x40 = Bytes.toU256 [0xa0]) :
    let oldFees := (w0.state.get ctx.recipient).storage.get (hashSlot (feesPre cur) 0).toU256
    let amt := if rawAmt = 0 then oldFees else rawAmt
    amt.toNat ≤ oldFees.toNat ∧
      ctx.isStatic = false ∧
      ∃ callNode ∈ Frame.Run.spine F.run,
        IsCallNode callNode = true ∧
        (callNode.start.state.world.state.get ctx.recipient).storage.get
            (hashSlot (feesPre cur) 0).toU256 = oldFees - amt ∧
        (∀ k < 2 ^ 256, k ≠ hashSlot (feesPre cur) 0 →
          (callNode.start.state.world.state.get ctx.recipient).storage.get k.toU256 =
            (w0.state.get ctx.recipient).storage.get k.toU256) ∧
        callNode.start.state.world.transientStorage = w0.transientStorage ∧
        ∃ sp, nodeSpawn callNode = some sp ∧
          sp.child.message.kind = .call ∧
          sp.child.message.context.isStatic = false ∧
          sp.child.message.context.caller = ctx.recipient ∧
          (curWord.toAddress = 0 →
            sp.child.message.context.recipient = recWord.toAddress ∧
            sp.child.message.context.value = amt ∧
            sp.child.message.context.calldata = []) ∧
          (curWord.toAddress ≠ 0 →
            sp.child.message.context.recipient = curWord.toAddress ∧
            sp.child.message.context.value = 0 ∧
            calldataSelector sp.child.message.context.calldata = selTransfer ∧
            calldataWord sp.child.message.context.calldata 0x24 = amt) := by
  dsimp only [t_0cb2_c10] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
    (fun _ _ hs _ _ _ _ hfin _ => False.elim (false_of_revertOnly_spine hfin (by decide +kernel) hs))
  dsimp only [t_0cb7_c10] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx hzero hs hc hst hm hw hfin hsub => ?_)
    (fun nx hnz hs hc hst hm hw hfin hsub => ?_)
  · simp only [hzero, ↓reduceIte]
    dsimp only [t_0cc3_c10] at hs
    step_cf_all
    refine cf_keccak256 hs hc hst hm hw hfin hsub fun nx hs hc hst hm hw hfin hsub => ?_
    rw [show (Bytes.toU256 []).toNat = 0 by decide,
      show (Bytes.toU256 [0x20]).toNat = 0x20 by decide] at hst hm
    rw [show (Bytes.toU256 [0x40]).toNat = 0x40 by decide,
      clear_delta_preimage, feesPre_eq_bytes, feesPre_keccak] at hst
    step_cf; step_cf; step_cf; step_cf
    try norm_stack hst
    exact c11_collectFees_call hs hc hst hm hw hfin hsub hn
      ((mwrite2_wordAt_40 mem cur).trans hfmp)
  · simp only [hnz, ↓reduceIte]
    dsimp only [t_0cef_c10] at hs
    step_cf_all
    refine cf_jump hs hc hst hm hw hfin hsub fun nx g hg hs hc hst hm hw hfin hsub => ?_
    rw [show cert.prog[11]? = some t_0cd3_c11 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c11_collectFees_call hs hc hst hm hw hfin hsub hn hfmp

private theorem c226_collectFees_call {F : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok (.finished out sf))
    (hsel : calldataSelector F.start.context.calldata = selCollectProtocolFees)
    (hn : F.start.context.block.rules.stateGas = none) :
    let curWord := Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)
    let recWord := Bytes.toU256 (F.start.context.calldata.sliceD 0x04 32 0)
    let rawAmt := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
    let oldFees := (F.start.state.world.state.get F.start.context.recipient).storage.get
      (hashSlot (feesPre curWord.toAddress) 0).toU256
    let amt := if rawAmt = 0 then oldFees else rawAmt
    amt.toNat ≤ oldFees.toNat ∧
      F.start.context.isStatic = false ∧
      ∃ callNode ∈ Frame.Run.spine F.run,
        IsCallNode callNode = true ∧
        (callNode.start.state.world.state.get F.start.context.recipient).storage.get
            (hashSlot (feesPre curWord.toAddress) 0).toU256 = oldFees - amt ∧
        (∀ k < 2 ^ 256, k ≠ hashSlot (feesPre curWord.toAddress) 0 →
          (callNode.start.state.world.state.get F.start.context.recipient).storage.get k.toU256 =
            (F.start.state.world.state.get F.start.context.recipient).storage.get k.toU256) ∧
        callNode.start.state.world.transientStorage = F.start.state.world.transientStorage ∧
        ∃ sp, nodeSpawn callNode = some sp ∧
          sp.child.message.kind = .call ∧
          sp.child.message.context.isStatic = false ∧
          sp.child.message.context.caller = F.start.context.recipient ∧
          (curWord.toAddress = 0 →
            sp.child.message.context.recipient = recWord.toAddress ∧
            sp.child.message.context.value = amt ∧
            sp.child.message.context.calldata = []) ∧
          (curWord.toAddress ≠ 0 →
            sp.child.message.context.recipient = curWord.toAddress ∧
            sp.child.message.context.value = 0 ∧
            calldataSelector sp.child.message.context.calldata = selTransfer ∧
            calldataWord sp.child.message.context.calldata 0x24 = amt) := by
  refine dispatch_to_226 codeEq entered exitEq hsel fun nx hs hc hst hm hw hfin hsub => ?_
  have hfmp_init : c0InitMem.wordAt 0x40 = Bytes.toU256 [0xa0] := by
    unfold c0InitMem Memory.wordAt
    rw [show (32 : Nat) = (Bytes.toU256 [0xa0]).toBytes.length from (U256.length_toBytes _).symm,
      Memory.read_write_exact Memory.empty 0x40 (Bytes.toU256 [0xa0]).toBytes,
      U256.toU256_toBytes]
  dsimp only [t_0c31_c226] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
    (fun _ _ hs _ _ _ _ hfin _ => False.elim (false_of_revertOnly_spine hfin (by decide +kernel) hs))
  dsimp only [t_0c37_c226] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
    (fun _ _ hs _ _ _ _ hfin _ => False.elim (false_of_revertOnly_spine hfin (by decide +kernel) hs))
  dsimp only [t_0c61_c226] at hs
  step_cf_all
  refine cf_callNext_some (kIdx := 126) rfl (by decide +kernel) hs hc hst hm hw hfin hsub
    fun nx mid hs1 hc1 hst1 hm1 hw1 hs2 hc2 hfin2 hsub2 => ?_
  obtain ⟨hst_126, hm_126, hw_126⟩ := decode_c126_spine hs1 hc1 hst1 hm1 hw1
  have hs := hs2; have hc := hc2; have hst := hst_126; have hm := hm_126
  have hw := hw_126; have hfin := hfin2; have hsub := hsub2
  dsimp only [t_0c68_c226] at hs
  step_cf_all
  refine cf_callNext_some (kIdx := 127) rfl (by decide +kernel) hs hc hst hm hw hfin hsub
    fun nx mid hs1 hc1 hst1 hm1 hw1 hs2 hc2 hfin2 hsub2 => ?_
  obtain ⟨hst_127, hm_127, hw_127⟩ := decode_c127_spine hs1 hc1 hst1 hm1 hw1
  have hs := hs2; have hc := hc2; have hst := hst_127; have hm := hm_127
  have hw := hw_127; have hfin := hfin2; have hsub := hsub2
  dsimp only [t_0c70_c226] at hs
  step_cf_all
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
    (fun _ _ hs _ _ _ _ hfin _ => False.elim (false_of_revertOnly_spine hfin (by decide +kernel) hs))
  dsimp only [t_0c93_c226] at hs
  step_cf_all
  rw [show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 from rfl,
    show ∀ w : U256, w.and mask160 = w &&& mask160 from fun _ => rfl,
    mask160_and_toAddress_toU256, show (Bytes.toU256 [0x44]).toNat = 0x44 by decide] at hst
  refine cf_branch hs hc hst hm hw hfin hsub
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
    (fun nx _ hs hc hst hm hw hfin hsub => ?_)
  · exact c10_collectFees_call hs hc hst hm hw hfin hsub hn hfmp_init
  · dsimp only [t_0d1f_c226] at hs
    step_cf_all
    refine cf_jump hs hc hst hm hw hfin hsub fun nx g hg hs hc hst hm hw hfin hsub => ?_
    rw [show cert.prog[10]? = some t_0cb2_c10 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c10_collectFees_call hs hc hst hm hw hfin hsub hn hfmp_init

/-- **Structured spine data extraction for a finished `collectProtocolFees` frame**. -/
noncomputable def collectFees_spineData {F : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok (.finished out sf))
    (hsel : calldataSelector F.start.context.calldata = selCollectProtocolFees)
    (hn : F.start.context.block.rules.stateGas = none) :
    CollectFeesSpineData F := by
  let hdata := c226_collectFees_call codeEq entered exitEq hsel hn
  let callNode := Classical.choose hdata.2.2
  have hcallNode : callNode ∈ Frame.Run.spine F.run ∧ _ := Classical.choose_spec hdata.2.2
  have hhist : SpineHist
      (collectFeesOb (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress) [] F :=
    collectFees_spineHist codeEq entered exitEq trivial hsel
  have hhist_at : ∀ w ∈ Frame.Run.spine F.run, ∃ H, (collectFeesOb
      (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress).At H w := by
    intro w hw
    have haux : ∀ H ws, HistOk (collectFeesOb
        (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress) H ws → w ∈ ws →
        ∃ H', (collectFeesOb
          (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress).At H' w := by
      intro H ws hok hwm
      induction ws generalizing H with
      | nil => cases hwm
      | cons u us ih =>
        rcases List.mem_cons.mp hwm with rfl | hwm
        · exact ⟨H, hok.1⟩
        · exact ih _ hok.2 hwm
    exact haux [] _ hhist hw
  have hpost : ∀ nx, callNode.parentNext = some nx → PostCallQuiet nx := by
    intro nx hpn
    obtain ⟨H, hat⟩ := hhist_at callNode hcallNode.1
    exact (hat.2.2.1 hcallNode.2.1).2.2 out sf nx ((run_exit_eq F.run hcallNode.1).trans exitEq) hpn
  have huniq : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = true → w = callNode := by
    intro w hw hcw
    rcases spine_chain_order F.run hw hcallNode.1 with heq | ⟨nx1, hpn1, hmem1⟩ | ⟨nx2, hpn2, hmem2⟩
    · exact heq
    · obtain ⟨H, hat⟩ := hhist_at w hw
      have hpq := (hat.2.2.1 hcw).2.2 out sf nx1 ((run_exit_eq F.run hw).trans exitEq) hpn1
      exact absurd hcallNode.2.1 (by rw [(hpq callNode hmem1).2.2.1]; decide)
    · exact absurd hcw (by rw [(hpost nx2 hpn2 w hmem2).2.2.1]; decide)
  have hnt : ∀ w ∈ Frame.Run.spine F.run, ¬ IsTStoreNode w := by
    intro w hw htw
    obtain ⟨H, hat⟩ := hhist_at w hw
    exact hat.2.1 htw
  exact ⟨callNode, hcallNode.1, hcallNode.2.1, huniq, hnt, hdata.1,
    ⟨hcallNode.2.2.1, hcallNode.2.2.2.1⟩, hcallNode.2.2.2.2.1,
    hcallNode.2.2.2.2.2, hpost⟩

end WorldCallPart

end Blanc.Lift.UniswapV4.PoolManager

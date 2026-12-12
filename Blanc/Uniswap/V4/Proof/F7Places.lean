import Blanc.Chain.AddrWords
import Blanc.Uniswap.V4.Proof.F7HookPosting

/-!
# F7: the hook bits, and the places of a frame that skips the before hook

`F7Statement` reads the hook's permissions as bits of the key's hook address (`hookHas`), as the
contract's `Hooks` library does; the walks read them as the decoded hook word masked with the flag
for the change's sign (`liquidityBeforeFlag`, `liquidityAfterFlag`, `liquidityReturnFlag`).
`hookHas_toAddress_iff` and the three flag forms translate one into the other, so
`hookRunsBefore_iff` states the statement's before-hook condition as the walk's.

A frame that skips the before hook makes no call whose calldata selects the direction's
before-callback (`liquidity_beforeCall_none`): its only possible call is the after hook, whose
packet selects an after-callback. So its update segment starts at the entry, its update node is
the node after the entry, and the books there are the entry's (`liquidity_skip_update`,
`liquidity_entryBooks`, conjunct 8).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- A number's bit `k` is set exactly when its `AND` with `2^k` is nonzero. -/
theorem and_two_pow_ne_zero_iff (x k : Nat) : x &&& 2 ^ k ≠ 0 ↔ x.testBit k = true := by
  constructor
  · intro h
    by_contra hb
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : k = j
    · subst e
      rw [Bool.eq_false_iff.mpr hb, Bool.false_and]
    · rw [decide_eq_false e, Bool.and_false]
  · intro h hz
    have bit := congrArg (fun n => n.testBit k) hz
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, h, Bool.and_true] at bit
    cases bit

/-- **A hook bit of an address word**: bit `k < 160` of the word's address is set exactly when the
word masked with `2^k` is nonzero. -/
theorem hookHas_toAddress_iff (raw : U256) {k : Nat} (hk : k < 160) :
    hookHas raw.toAddress k = true ↔ raw.and (Nat.toU256 (2 ^ k)) ≠ 0 := by
  have lt : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by omega)
  have masked : raw.toAddress.toU256.toNat = raw.toNat % 2 ^ 160 := by
    rw [← mask160_and_toAddress_toU256]
    change (U256.and raw mask160).toNat = _
    rw [U256.toNat_and, show mask160.toNat = 2 ^ 160 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have word : (raw.and (Nat.toU256 (2 ^ k))).toNat = raw.toNat &&& 2 ^ k := by
    rw [U256.toNat_and, U256.toNat_toU256_of_lt lt]
  unfold hookHas bits
  rw [decide_eq_true_iff, ← addressWord_toNat, masked, Nat.pow_one]
  have tb : raw.toNat % 2 ^ 160 / 2 ^ k % 2 = 1 ↔ (raw.toNat % 2 ^ 160).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  rw [tb, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, ← and_two_pow_ne_zero_iff, ← word]
  exact ⟨fun h eq => by rw [eq] at h; exact h rfl, U256.toNat_ne_zero⟩

/-- The before-liquidity flag is bit 11 for an addition, bit 9 otherwise. -/
theorem liquidityBeforeFlag_eq (a : U256) :
    liquidityBeforeFlag a = Nat.toU256 (2 ^ (if 0 < a.toInt then 11 else 9)) := by
  unfold liquidityBeforeFlag
  split <;> decide

/-- The after-liquidity flag is bit 10 for an addition, bit 8 otherwise. -/
theorem liquidityAfterFlag_eq (a : U256) :
    liquidityAfterFlag a = Nat.toU256 (2 ^ (if 0 < a.toInt then 10 else 8)) := by
  unfold liquidityAfterFlag
  split <;> decide

/-- The return-delta flag is bit 1 for an addition, bit 0 otherwise. -/
theorem liquidityReturnFlag_eq (a : U256) :
    liquidityReturnFlag a = Nat.toU256 (2 ^ (if 0 < a.toInt then 1 else 0)) := by
  unfold liquidityReturnFlag
  split <;> decide

/-- **The before-hook condition, as the walk reads it**: the hook is not the caller and the decoded
hook word has the before flag for the change. -/
theorem hookRunsBefore_iff {F : Frame.Run.Node}
    (addr : (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).toAddress = (frameKey F).hooks) :
    hookRunsBefore F ↔ (frameKey F).hooks ≠ F.start.context.caller ∧
      (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
        (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) ≠ 0 := by
  unfold hookRunsBefore liquidityAsked
  rw [← addr, hookHas_toAddress_iff _ (by split <;> decide), liquidityBeforeFlag_eq, ne_comm]

/-- The before-callback selectors differ from the after-callback selectors. -/
theorem liquidityBeforeSel_ne_after (F : Frame.Run.Node) (a : U256) :
    liquidityAfterSelector a ≠ liquidityBeforeSel F := by
  unfold liquidityAfterSelector liquidityBeforeSel
  split <;> split <;> decide +kernel

/-- **A frame that skips the before hook selects no before-callback**: its first call, if any, is
the after hook, whose packet selects an after-callback. -/
theorem liquidity_beforeCall_none {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨ (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    beforeCall F (liquidityBeforeSel F) = none := by
  unfold beforeCall
  split
  · next c first =>
    split
    · next sp hsp =>
      rw [ite_eq_right_iff]
      intro selects
      exfalso
      have cF : c ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some first
      have cCall : IsCallNode c = true := List.find?_some first
      have cBound : (IsCallNode c || IsFinishNode c) = true := by rw [cCall, Bool.true_or]
      obtain ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ :=
        manager_modifyLiquidity_join frame finished sized sel cF cBound skip
      have ahead : c ∈ Frame.Run.spine nj.run := J.path.boundary cF cBound
      let Mf := nf.start.state.memory
      by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
          ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
      · obtain ⟨-, -, sp', spawn, -, -, -, -, packet, -⟩ :=
          J.afterHook_site finished ahead cCall frame.noStateGas called
        cases Option.some.inj (hsp.symm.trans spawn)
        exact liquidityBeforeSel_ne_after F _ (packet.selector.symm.trans selects)
      · have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
            ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
          by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
          · exact Or.inl same
          · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
        obtain ⟨_, _, _, ret, _⟩ := J.afterSkip_finish finished ahead cBound skipAfter
        rw [runSpine_last_isCallNode ret] at cCall
        cases cCall
    · rfl
  · rfl

/-- **The update segment and node of a frame that skips the before hook**: the segment starts at
the entry, and the update node is the node after it, in the entry's world. -/
theorem liquidity_skip_update {F n : Frame.Run.Node} {prev : Option Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨ (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) :
    prev = none ∧ n = F ∧ liquidityUpdateNode F = F.parentNext ∧
      ∀ u, F.parentNext = some u → nodeWorldN u = nodeWorldN F := by
  have none := liquidity_beforeCall_none frame finished sized sel skip
  unfold IsUpdateStart at start
  rw [none] at start
  refine ⟨start.1, start.2, ?_, fun u hu => managerFrame_entry_world frame hu⟩
  unfold liquidityUpdateNode updateNode
  rw [none]

/-- **Conjunct 8: with no hook before, the books are the entry's.** -/
theorem liquidity_entryBooks {F m u : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (notBefore : ¬ hookRunsBefore F) (hu : liquidityUpdateNode F = some u) :
    nodeWorldN u = nodeWorldN F := by
  have addr := (manager_modifyLiquidity_before frame finished sized sel member bound).1
  rw [hookRunsBefore_iff addr] at notBefore
  have skip : (frameKey F).hooks = F.start.context.caller ∨ (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0 := by
    by_cases same : (frameKey F).hooks = F.start.context.caller
    · exact Or.inl same
    · exact Or.inr (by by_contra flag; exact notBefore ⟨same, flag⟩)
  have none := liquidity_beforeCall_none frame finished sized sel skip
  unfold liquidityUpdateNode updateNode at hu
  rw [none] at hu
  exact managerFrame_entry_world frame hu

end Blanc.V4.Proof

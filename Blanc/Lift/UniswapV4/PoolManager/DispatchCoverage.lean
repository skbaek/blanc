import Blanc.Lift.UniswapV4.PoolManager.DispatchEntry
import Blanc.Lift.UniswapV4.PoolManager.CodeBridge
import Blanc.Uniswap.V4.Proof.SolvencyInterface

/-! Exhaustiveness of the call selectors in a successful deployed manager execution. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def lastSelector : U256 := Bytes.toU256 [0xfe, 0x99, 0x04, 0x9a]

private inductive DispatchLadder : SFunc → List U256 → Prop where
  | last : DispatchLadder t_0179_c0 [lastSelector]
  | step {bytes dest : Bytes} {hb : bytes.length ≤ 32} {hd : dest.length ≤ 32} {tail : SFunc}
      {index : Nat} {rest : List U256} (next : DispatchLadder tail rest) :
      DispatchLadder (.next (.plain (.dup 0)) (.next (.push bytes hb) (.next (.plain .eq)
        (.next (.push dest hd) (.branchTo tail index))))) (Bytes.toU256 bytes :: rest)

private def readSelectors : Nat → SFunc → List U256
  | fuel + 1, .next (.plain (.dup 0)) (.next (.push bytes _) (.next (.plain .eq)
        (.next (.push _ _) (.branchTo tail _)))) => Bytes.toU256 bytes :: readSelectors fuel tail
  | _, _ => [lastSelector]

private theorem manager_ladder : DispatchLadder c0_dispatch_head (readSelectors 31 c0_dispatch_head) := by
  iterate 31 apply DispatchLadder.step
  exact DispatchLadder.last

private theorem DispatchLadder.mem_of_finished {f : SFunc} {keys : List U256} (ladder : DispatchLadder f keys)
    {sel : U256} {T : Frame.Run.Node} {ctx : CallContext} {s sf : Frame.State} {out : Bytes}
    {mem : Memory} {w : World}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s f (.halted (.finished out sf)))
    (hst : s.stack = [sel]) (hm : s.memory.ByteEq mem) (hw : s.world = w) : sel ∈ keys := by
  induction ladder generalizing s with
  | last =>
    let motive : Outcome → Prop := fun _ => sel ∈ [lastSelector]
    change motive (.halted (.finished out sf))
    dsimp only [t_0179_c0] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro _ _ bad _ _ _
      exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (by rfl) bad)
    · intro _ nz _ _ _ _
      exact List.mem_singleton.mpr (U256.eqCheck_ne_zero_iff.mp nz).symm
  | @step bytes _ _ _ _ _ _ _ ih =>
    by_cases first : sel = Bytes.toU256 bytes
    · exact List.mem_cons.mpr (Or.inl first)
    · apply runp_dispatch_miss (Q := fun _ => _ ∈ _ :: _) first hs hst hm hw
      intro _ tail st m w'
      exact List.mem_cons_of_mem _ (ih tail st m w')

/-- The selectors accepted at runtime, read from the deployed comparison ladder, including its
two inline endpoints. -/
def managerSelectors : List U256 :=
  Bytes.toU256 [0xfd, 0xd5, 0x8e] :: readSelectors 31 c0_dispatch_head

private theorem entry_length {T : Frame.Run.Node} {ctx : CallContext} {s sf : Frame.State} {out : Bytes}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0000_c0 (.halted (.finished out sf)))
    (hst : s.stack = []) (hm : s.memory.ByteEq Memory.empty) {w : World} (hw : s.world = w)
    (size : ctx.calldata.length < 2 ^ 128) : 4 ≤ ctx.calldata.length := by
  by_contra short
  let motive : Outcome → Prop := fun _ => False
  change motive (.halted (.finished out sf))
  dsimp only [t_0000_c0] at hs
  step_runp_all
  have lt : ctx.calldata.length.toU256.ltCheck (Bytes.toU256 [0x04]) ≠ 0 := by
    rw [show Bytes.toU256 [0x04] = Nat.toU256 4 from rfl]
    intro zero
    have h := U256.ltCheck_eq_zero_iff.mp zero
    rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by omega),
      U256.toNat_toU256_of_lt (by norm_num only)] at h
    omega
  apply runp_branch hs hst hm hw
  · intro _ _ bad _ _ _
    exact runp_revertOnly_fin (P := fun _ _ => False) (by rfl) bad
  · intro _ nz _ _ _ _
    exact nz (by change (if _ = 0 then (1 : U256) else 0) = 0; rw [if_neg lt])

/-- The ABI selector word used by the deployed manager's dispatch instructions. -/
def managerSelectorWord (ctx : CallContext) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat

/-- Successful calls have four selector bytes and reach an entry in the certified table. -/
theorem manager_frame_dispatch {F : Frame.Run.Node} (hF : V4.Proof.ManagerFrame F)
    (fin : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F) :
    4 ≤ F.start.context.calldata.length ∧ managerSelectorWord F.start.context ∈ managerSelectors := by
  rcases F with ⟨r, exit, run⟩
  cases exit with
  | error => cases fin
  | ok ex =>
    cases ex with
    | halted | reverted => cases fin
    | finished out sf =>
      have hc : r.context.code = code := hF.code.trans code_eq_managerCode.symm
      obtain ⟨f, hf, hs⟩ := PoolManager.lift hc hF.entered.pc (by trivial) run
      rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at hf
      subst f
      have hst : r.state.stack = [] := hF.entered.stack
      have hm : r.state.memory.ByteEq Memory.empty := by
        have he : r.state.memory = Memory.empty := hF.entered.memory
        rw [he]; exact fun _ => rfl
      have hlen := entry_length hs hst hm rfl sized.1
      refine ⟨hlen, ?_⟩
      change _ ∈ _ :: _
      by_cases first : Bytes.toU256 (r.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
          Bytes.toU256 [0xfd, 0xd5, 0x8e]
      · exact List.mem_cons.mpr (Or.inl first)
      · apply List.mem_cons_of_mem
        apply c0_to_selector (Q := fun _ => _ ∈ readSelectors 31 c0_dispatch_head) ⟨hlen, sized.1⟩ first hs hst hm rfl
        intro _ body stack mem world
        exact manager_ladder.mem_of_finished body stack mem world

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.SpinePrefix
import Blanc.Lift.StepFacts
import Blanc.Lift.UniswapV4.PoolManager.Check

/-!
# A call to the manager with ERC-20's `transfer` selector writes nothing and calls no one

`unknownSelector_quiet`: a manager frame entered at pc `0` with an empty stack whose selector word
(the calldata's first word shifted right by `0xe0`) is `0xa9059cbb`, ERC-20 `transfer(address,
uint256)`, which the manager's dispatch does not accept, executes no `SSTORE` and no message
operation, **in every run**: finished, reverted, exceptionally halted or faulted. The frame's
first fifteen nodes (the free-pointer store, the calldata-size test, the selector's read) are
walked one at a time (`walk_next`, `walk_jump`); from the node after the selector's `SHR`, with
the selector a known constant, the prefix lemma `prefix_scan` follows the dispatch comparisons,
each decided, to the revert: the scan from there (169 nodes, no entry entered) is quiet by kernel
evaluation (`quiet18`), as is the short-calldata revert (`quiet0f`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- No `SSTORE` and no message operation at `p` under the decoder `dec`. -/
def quietAt (dec : Nat → Option Op) (p : Nat) : Bool :=
  match dec p with
  | some (.next (.plain .sstore)) => false
  | some (.next (.message _)) => false
  | _ => true

/-- ERC-20 `transfer(address,uint256)`'s selector, as the dispatch compares it. -/
def transferSelector : U256 := Bytes.toU256 [0xa9, 0x05, 0x9c, 0xbb]

/-- The manager's decoder through its byte trie. -/
def decT : Nat → Option Op := getOpT 15 codeTrie.bytes

theorem decT_apply (pc : Nat) : decT pc = code.getOp pc := getOpT_eq codeTrie pc

theorem op_next {pc : Nat} {n : NextOp} (h : nextAtD decT pc n = true) :
    code.getOp pc = some (.next n) := by
  rw [← decT_apply]
  unfold nextAtD at h
  split at h
  · rename_i n' hop
    simp only [decide_eq_true_eq] at h
    subst h
    exact hop
  · cases h

theorem op_jump {pc : Nat} {j : JumpOp} (h : jumpAtD decT pc j = true) :
    code.getOp pc = some (.jump j) := by
  rw [← decT_apply]
  unfold jumpAtD at h
  split at h
  · rename_i j' hop
    simp only [decide_eq_true_eq] at h
    subst h
    exact hop
  · cases h

/-- Quiet at `p`, read through the trie. -/
abbrev QuietT (p : Nat) : Prop := quietAt decT p = true

/-- The dispatch after the selector's `SHR` (`t_0012_c0` past its first five nodes). -/
def tail18 : SFunc :=
  match t_0012_c0 with
  | .dest (.next _ (.next _ (.next _ (.next _ f)))) => f
  | f => f

/-- The frame there: the selector, a known constant, over the free pointer. -/
def frame18 : List AVal := [.const transferSelector, .unk]

theorem check18 : checkNode code cert.entries 0 0x18 frame18 tail18 = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem quiet18 : scanInB (fun p _ => quietAt decT p) [] (treeScan cert.entries 0x18 frame18 tail18) = true := by
  decide +kernel

theorem check0f : checkNode code cert.entries 0 0x0f [] t_000f_c0 = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem quiet0f : scanInB (fun p _ => quietAt decT p) [] (treeScan cert.entries 0x0f [] t_000f_c0) = true := by
  decide +kernel

private theorem closedNil (q : Nat → Bool) : ScanClosed cert (fun p _ => q p = true) [] :=
  fun _ hk => absurd hk List.not_mem_nil

/-- **A frame called with a selector the dispatch rejects is quiet**: for a selector word `sel`
whose dispatch scan from the node after the selector's `SHR` checks (`hchk`) and is quiet (`hq`),
no node of the spine of a frame entered with it executes an `SSTORE` or a message operation,
whatever its exit. -/
theorem selectorWord_quiet (sel : U256)
    (hchk : checkNode code cert.entries 0 0x18 [.const sel, .unk] tail18 = true)
    (hq : scanInB (fun p _ => quietAt decT p) [] (treeScan cert.entries 0x18 [.const sel, .unk] tail18) = true)
    {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      sel) :
    ∀ x ∈ Frame.Run.spine F.run, quietAt code.getOp x.start.pc = true := by
  suffices h : ∀ x ∈ Frame.Run.spine F.run, QuietT x.start.pc by
    intro x hx
    have hq := h x hx
    unfold QuietT quietAt at hq
    unfold quietAt
    rwa [decT_apply] at hq
  have hc := Cert.checked_of_check cert_check
  generalize hctx : F.start.context = ctx at hcode hsel
  apply walk_next (Q := QuietT) (n := (.push [0xa0] (by decide))) hctx hpc (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n1 hc1 hp1 r1
  have hs1 := (step_push r1).1
  rw [hst] at hs1
  apply walk_next (Q := QuietT) (n := (.plain (.dup 0))) hc1 hp1 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n2 hc2 hp2 r2
  have hs2 := (step_dup (by rw [hs1]; rfl) r2).1
  rw [hs1] at hs2
  apply walk_next (Q := QuietT) (n := (.push [0x40] (by decide))) hc2 hp2 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n3 hc3 hp3 r3
  have hs3 := (step_push r3).1
  rw [hs2] at hs3
  apply walk_next (Q := QuietT) (n := (.plain .mstore)) hc3 hp3 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n4 hc4 hp4 r4
  have hs4 := (step_mstore hs3 r4).1
  apply walk_next (Q := QuietT) (n := (.push [0x04] (by decide))) hc4 hp4 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n5 hc5 hp5 r5
  have hs5 := (step_push r5).1
  rw [hs4] at hs5
  apply walk_next (Q := QuietT) (n := (.plain .calldatasize)) hc5 hp5 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n6 hc6 hp6 r6
  have hs6 := (step_calldatasize r6).1
  rw [hs5] at hs6
  apply walk_next (Q := QuietT) (n := (.plain .lt)) hc6 hp6 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n7 hc7 hp7 r7
  have hs7 := (step_binary (op := .lt) rfl hs6 r7).1
  apply walk_next (Q := QuietT) (n := (.plain .iszero)) hc7 hp7 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n8 hc8 hp8 r8
  have hs8 := (step_unary (op := .iszero) rfl hs7 r8).1
  apply walk_next (Q := QuietT) (n := (.push [0x00, 0x12] (by decide))) hc8 hp8 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
  intro n9 hc9 hp9 r9
  have hs9 := (step_push r9).1
  rw [hs8] at hs9
  apply walk_jump (Q := QuietT) (j := .jumpi) hc9 hp9 (by rw [hcode]; exact op_jump (by decide +kernel)) (by decide +kernel)
  intro n10 r' hc10 hj hpc' hst'
  obtain ⟨hpcj, -, pb⟩ := jumpi_run hs9 hj
  have hs10 : n10.start.state.stack = [Bytes.toU256 [0xa0]] := by
    rw [← hst']
    have := pb.machine.stack
    change n9.start.state.stack = _ ++ r'.state.stack at this
    rw [hs9] at this
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm
  have hcode10 : n10.start.context.code = code := by rw [hc10, hcode]
  by_cases hz : U256.eqCheck (U256.ltCheck ctx.calldata.length.toU256 (Bytes.toU256 [0x04])) 0 = 0
  · -- short calldata: the revert at `0x0f`
    have hp10 : n10.start.pc = 0x0f := by rw [← hpc', hpcj, hp9]; simp only [hz, ↓reduceIte]; rfl
    have hchk := check0f
    have hscan := (scanIn_of_scanInB quiet0f : ScanIn (fun p _ => QuietT p) [] _)
    rw [← hp10] at hchk hscan
    rcases prefix_scan hc ((closedNil (quietAt decT) : ScanClosed cert (fun p _ => QuietT p) [])) _ n10 (Nat.lt_succ_self _) hcode10 0 [] t_000f_c0 0
        [] n10.start.state.stack hchk rfl .nil hscan with h | ⟨hret, -⟩
    · exact fun x hx => NodeIn.pc (Q := QuietT) (h x hx)
    · exact absurd hret List.not_mem_nil
  · have hp10 : n10.start.pc = 0x12 := by rw [← hpc', hpcj]; simp only [hz, ↓reduceIte]; rfl
    apply walk_jump (Q := QuietT) (j := .jumpdest) hc10 hp10 (by rw [hcode]; exact op_jump (by decide +kernel)) (by decide +kernel)
    intro n11 r'' hc11 hj11 hpc11 hst11
    obtain ⟨hpcd, -, hb⟩ := jumpdest_run hj11
    have hs11 : n11.start.state.stack = [Bytes.toU256 [0xa0]] := by
      rw [← hst11, ← hs10]; exact hb.machine.stack.symm
    have hp11 : n11.start.pc = 0x13 := by rw [← hpc11, hpcd, hp10]
    apply walk_next (Q := QuietT) (n := (.push [] (by decide))) hc11 hp11 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
    intro n12 hc12 hp12 r12
    have hs12 := (step_push r12).1
    rw [hs11] at hs12
    apply walk_next (Q := QuietT) (n := (.plain .calldataload)) hc12 hp12 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
    intro n13 hc13 hp13 r13
    have hs13 := (step_calldataload hs12 r13).1
    apply walk_next (Q := QuietT) (n := (.push [0xe0] (by decide))) hc13 hp13 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
    intro n14 hc14 hp14 r14
    have hs14 := (step_push r14).1
    rw [hs13] at hs14
    apply walk_next (Q := QuietT) (n := (.plain .shr)) hc14 hp14 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide +kernel)
    intro n15 hc15 hp15 r15
    have hs15 := (step_binary_shift (op := .shr) rfl hs14 r15).1
    have hp15' : n15.start.pc = 0x18 := by rw [hp15]; rfl
    have hcode15 : n15.start.context.code = code := by rw [hc15, hcode]
    have hsel' : Bytes.toU256 (ctx.calldata.sliceD (Bytes.toU256 []).toNat 32 0) >>>
        (Bytes.toU256 [0xe0]).toNat = sel := hsel
    rw [hsel'] at hs15
    have hscan := (scanIn_of_scanInB hq : ScanIn (fun p _ => QuietT p) [] _)
    rw [← hp15'] at hchk hscan
    rcases prefix_scan hc ((closedNil (quietAt decT) : ScanClosed cert (fun p _ => QuietT p) [])) _ n15 (Nat.lt_succ_self _) hcode15 0 [.const sel, .unk]
        tail18 0 [sel, Bytes.toU256 [0xa0]] [] hchk (by rw [hs15]; rfl)
        (.cons rfl (.cons trivial .nil)) hscan with h | ⟨hret, -⟩
    · exact fun x hx => NodeIn.pc (Q := QuietT) (h x hx)
    · rcases List.mem_cons.mp hret with h | h
      · cases h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · cases h

/-- **A frame called with `transfer`'s selector is quiet**: no node of its spine executes an
`SSTORE` or a message operation, whatever its exit. -/
theorem unknownSelector_quiet {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      transferSelector) :
    ∀ x ∈ Frame.Run.spine F.run, quietAt code.getOp x.start.pc = true :=
  selectorWord_quiet transferSelector check18 quiet18 hcode hpc hst hsel

/-- `notifyUnsubscribe(uint256)`'s selector, as the dispatch compares it. -/
def notifyUnsubscribeSelector : U256 := Bytes.toU256 [0xaf, 0x45, 0xdd, 0x14]

theorem check18Notify : checkNode code cert.entries 0 0x18 [.const notifyUnsubscribeSelector, .unk]
    tail18 = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem quiet18Notify : scanInB (fun p _ => quietAt decT p) []
    (treeScan cert.entries 0x18 [.const notifyUnsubscribeSelector, .unk] tail18) = true := by
  decide +kernel

/-- **A frame called with `notifyUnsubscribe`'s selector is quiet**: the manager does not dispatch
it, so no node of the frame's spine executes an `SSTORE` or a message operation. -/
theorem notifyUnsubscribe_quiet {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      notifyUnsubscribeSelector) :
    ∀ x ∈ Frame.Run.spine F.run, quietAt code.getOp x.start.pc = true :=
  selectorWord_quiet notifyUnsubscribeSelector check18Notify quiet18Notify hcode hpc hst hsel

end Blanc.Lift.UniswapV4.PoolManager

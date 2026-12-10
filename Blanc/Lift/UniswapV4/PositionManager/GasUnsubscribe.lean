import Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribeBlocks
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackContinue

/-!
# The position manager's `unsubscribe(uint256)`, forward, with its gas

The deployed position manager's `unsubscribe(tokenId)` walked from pc `0` through Jaune's own
frame steps: the dispatcher, the PoolManager's lock query (a `STATICCALL` that runs the deployed
PoolManager's `exttload`), the approval check (owner, approved address or operator), the two
`SSTORE`s that clear the subscriber flag in `positionInfo[t]` and the subscriber's address in
`_subscriber[t]`, the code check, the gas check and the bounded `notifyUnsubscribe(t)` call to the
subscriber, whose result (success or failure) is ignored, the `Unsubscription` log, and `STOP`.

The straight-line blocks are `GasUnsubscribeBlocks.lean`'s; this file walks the calls, the
writes, and the branches on outside state.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie managerWord)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-! ### The entry: from pc `0` to the dispatcher's hit at `0x17c` (736 gas) -/

/-- The length guard's word: `iszero(lt(36, 4))`. -/
theorem guard36 : U256.eqCheck (U256.ltCheck (Nat.toU256 36) 4) 0 ≠ 0 := by
  decide +kernel

/-- The prologue for 36 bytes of call data (pc `0` to `0x22`, 42 gas). -/
theorem prologue {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (h : Sh W s [] Memory.empty G 0) (hcd : ctx.calldata.length = 36) (hg : 42 ≤ G)
    (k : ∀ s', Sh W s' [] GasEntry.mem0 G 42 → Reach ⟨0x22, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine h.push (pc := 0) hc [0x80] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_nil]; omega)
    (fun s1 h1 => ?_) (v := 0x80) (c' := 3) (hv := by decide) (hc' := rfl)
  refine h1.push (pc := 2) hc [0x40] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (fun s2 h2 => ?_) (v := 0x40) (c' := 6) (hv := by decide) (hc' := rfl)
  refine h2.mstore hc (pc := 4) (by decide +kernel) (k := 12) (by decide +kernel) (by omega)
    (fun s3 h3 => ?_) (c' := 18) (hc' := rfl)
  refine h3.push (pc := 5) hc [0x04] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_nil]; omega)
    (fun s4 h4 => ?_) (v := 4) (c' := 21) (hv := by decide) (hc' := rfl)
  refine h4.calldatasize hc (pc := 7) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fun s5 h5 => ?_)
    (c' := 23) (hc' := rfl)
  rw [hcd] at h5
  refine h5.binary hc (op := .lt) rfl (pc := 8) (by decide +kernel) (by omega) (by simp only [List.length_nil]; omega)
    (fun s6 h6 => ?_) (c' := 26) (hc' := rfl)
  refine h6.unary hc (op := .iszero) rfl (pc := 9) (by decide +kernel) (by omega) (by simp only [List.length_nil]; omega)
    (fun s7 h7 => ?_) (c' := 29) (hc' := rfl)
  refine h7.push (pc := 0xa) hc [0x00, 0x22] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (fun s8 h8 => ?_) (v := 0x22) (c' := 32) (hv := by decide) (hc' := rfl)
  refine h8.jumpi_taken hc (pc := 0xd) (by decide +kernel) guard36 GasEntry.jd22
    (by omega) (fun s9 h9 => ?_) (t := 0x22) (c' := 42) (ht := by decide) (hc' := rfl)
  exact k s9 h9

/-- **The selector word**: the first four bytes of the call data are `unsubscribe`'s. -/
def SelectorIs (cd : Bytes) : Prop :=
  Bytes.toU256 (cd.sliceD (U256.toNat 0) 32 0) >>> (U256.toNat 0xe0) = 0xad0b27fb

/-- The selector read (pc `0x22` to `0x28`, 12 gas). -/
theorem selector_read {s : Frame.State} {m : Memory} {G c : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (hsel : SelectorIs ctx.calldata)
    (h : Sh W s [] m G c) (hg : c + 12 ≤ G)
    (k : ∀ s', Sh W s' [0xad0b27fb] m G (c + 12) → Reach ⟨0x28, ctx, s'⟩ P) :
    Reach ⟨0x22, ctx, s⟩ P := by
  have hop := forks_opcodes _ hf
  refine h.jumpdest hc (pc := 0x22) (by decide +kernel) (by omega) (c + 1) rfl fun s1 h1 => ?_
  refine h1.push0 hc (pc := 0x23) (by decide) (by decide +kernel) hop.1 (by omega)
    (by simp only [List.length_nil]; omega) (c + 3) rfl fun s2 h2 => ?_
  refine h2.calldataload hc (pc := 0x24) (by decide +kernel) (by omega)
    (by simp only [List.length_nil]; omega) (c + 6) rfl fun s3 h3 => ?_
  refine h3.push hc (pc := 0x25) [0xe0] (by decide) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0xe0 (c + 9) (by decide +kernel) rfl
    fun s4 h4 => ?_
  refine h4.shr hc (pc := 0x27) (by decide +kernel) hop.2 (by omega)
    (by simp only [List.length_nil]; omega) (c + 12) rfl fun s5 h5 => ?_
  exact k s5 (h5.stack_eq (by rw [← hsel]))

/-- The thirty-one comparisons before `unsubscribe`', from pc `0x28` to `0x17c`. -/
def missed : List (Bytes × Bytes) := GasEntry.missed.take 31

theorem missed_ok : GasEntry.chainOk 0xad0b27fb 0x28 missed = true := by decide +kernel

theorem missed_end : GasEntry.chainEnd 0x28 missed = 0x17c := by decide +kernel

theorem missed_length : missed.length = 31 := rfl

/-- From pc `0` to the dispatcher's hit at `0x17c`, exactly 736 gas. -/
theorem entry_walk {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (hcd : ctx.calldata.length = 36)
    (hsel : SelectorIs ctx.calldata) (h : Sh W s [] Memory.empty G 0) (hg : 736 ≤ G)
    (k : ∀ s', Sh W s' [0xad0b27fb] GasEntry.mem0 G 736 → Reach ⟨0x17c, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine prologue hc h hcd (by omega) fun s1 h1 => ?_
  refine selector_read hc hf hsel h1 (by omega) fun s2 h2 => ?_
  refine GasEntry.chain_miss (S := []) hc (by simp only [List.length_nil]; omega) missed 0x28
    (42 + 12) s2 missed_ok h2 (by rw [missed_length]; omega) fun s3 h3 => ?_
  rw [missed_end]
  rw [missed_length] at h3
  exact k s3 h3

/-! ### The lock query: the PoolManager's `exttload(slot)` -/

/-- The PoolManager's lock slot the position manager queries. -/
def lockSlot : U256 := 0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23

theorem um2_packet : Array.sliceD um2.data (U256.toNat 0x80) (U256.toNat 0x24) 0 =
    [0xf1, 0x35, 0xba, 0xaa] ++ lockSlot.toBytes := by decide +kernel

theorem um2_extension : memorySizeAfterAccesses um2.size
    [((0x80 : U256).toNat, (0x24 : U256).toNat), ((0x80 : U256).toNat, (0x20 : U256).toNat)] = 192 := by
  rw [um2_size]; decide

/-- The prepared operands open the static PoolManager query. -/
theorem query_step {s : Frame.State} {rest : List U256} {G c : Nat}
    (h : Sh W s ((G - c).toU256 :: managerWord :: 0x80 :: 0x24 :: 0x80 :: 0x20 :: rest) um2 G c)
    (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0) (gas : c + 2600 ≤ G) (width : G < 2 ^ 256) :
    ∃ access, access ≤ 2600 ∧ step ⟨0x2ffc, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (except64th (G - c - access)) 0 ctx.recipient managerWord.toAddress
          managerWord.toAddress true true ([0xf1, 0x35, 0xba, 0xaa] ++ lockSlot.toBytes)
          (W.state.get managerWord.toAddress).code false,
        callCheckpoint s managerWord.toAddress rest (except64th (G - c - access) + access)
          [((0x80 : U256).toNat, (0x24 : U256).toNat), ((0x80 : U256).toNat, (0x20 : U256).toNat)]⟩
      ⟨.call (0x80 : U256).toNat (0x20 : U256).toNat, false⟩ 0x2ffd) := by
  have decoded : NextOp.At ctx.code 0x2ffc (.message .staticcall) :=
    dec_next hc (nextAt_trie (by decide +kernel))
  let access := ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses
  have bounded : access ≤ 2600 := by
    change ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses ≤ 2600
    rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ hf).1]
    exact accessCost_le_cold _ _
  have payable : access + 0 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  have covered : s.machine.gasLeft ≤ ((G - c).toU256).toNat := by
    rw [h.gas, U256.toNat_toU256_of_lt (by omega)]
  have quoted : MessageCall.gasCostAndChildGas 0 ((G - c).toU256).toNat s.machine.gasLeft 0 access =
      (except64th (G - c - access) + access, except64th (G - c - access)) := by
    rw [callQuote_eq (cs := Gas.callStipend) covered payable, h.gas, Nat.sub_zero]
  have expansion : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [((0x80 : U256).toNat, (0x24 : U256).toNat), ((0x80 : U256).toNat, (0x20 : U256).toNat)]) -
      calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory, um2_extension, um2_size, Nat.sub_self]
  have ordinary : getDelegatedCodeAddress (s.code managerWord.toAddress) = none := by
    change getDelegatedCodeAddress (s.world.state.get managerWord.toAddress).code = none
    rw [h.world]
    exact hnd
  have spawn := Forward.step_staticcall (r := ⟨0x2ffc, ctx, s⟩) decoded (forks_gas _ hf).2
    (forks_access _ hf).2 h.stack ordinary depth expansion payable quoted
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at spawn
  rw [h.memory, h.world, um2_packet] at spawn
  exact ⟨access, bounded, spawn⟩

/-- The query's reply resumes the position manager and is decoded up to the length check
(pc `0x2ffd` to `0x3019`, 54 gas), with the returned bytes still the return data. -/
theorem query_reply {s : Frame.State} {rest : List U256} {m : Memory} {G c : Nat}
    {output : Bytes} (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (1 :: 0x80 :: rest) m G c) (reply : s.machine.returnData = output)
    (length : output.length = 32) (gas : c + 54 ≤ G) (room : rest.length + 7 < 1024) :
    Reach ⟨0x2ffd, ctx, s⟩ fun r => r.pc = 0x3019 ∧ r.context = ctx ∧
      Sh W r.state (0x20 :: 0x20 :: 0x80 :: 0x3029 :: rest) m G (c + 54) := by
  have push0 := (forks_opcodes _ fork).1
  refine replyWordStep h reply (nextPc := 0x2ffe)
    (post := 0x80 :: 1 :: rest) (cost := 3) (spent := c + 3)
    ?_ (by omega) (by omega) fun s1 h1 rd1 => ?_
  · exact Forward.step_swap (r := ⟨0x2ffd, ctx, s⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x2ffd) (by decide +kernel))) (by dsimp only; rw [h.stack]; rfl)
      (by change 3 ≤ s.machine.gasLeft; rw [h.gas]; omega)
  refine replyWordStep h1 rd1 (nextPc := 0x2fff)
    (post := 1 :: 0x80 :: 1 :: rest) (cost := 3) (spent := c + 6)
    ?_ (by omega) (by omega) fun s2 h2 rd2 => ?_
  · have stepEq := Forward.step_dup (r := ⟨0x2ffe, ctx, s1⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x2ffe) (by decide +kernel))) (by dsimp only; rw [h1.stack]; rfl)
      (by change 3 ≤ s1.machine.gasLeft; rw [h1.gas]; omega) (by dsimp only; rw [h1.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h1.stack] at stepEq
    exact stepEq
  refine replyWordStep h2 rd2 (nextPc := 0x3000)
    (post := 0 :: 0x80 :: 1 :: rest) (cost := 3) (spent := c + 9)
    ?_ (by omega) (by omega) fun s3 h3 rd3 => ?_
  · exact Forward.step_unary (r := ⟨0x2fff, ctx, s2⟩) (op := .iszero) rfl (dec_plain hc (nextAt_trie (pc := 0x2fff) (by decide +kernel))) h2.stack
      (by change 3 ≤ s2.machine.gasLeft; rw [h2.gas]; omega) (by simp only [List.length_cons]; omega)
  refine replyWordStep h3 rd3 (nextPc := 0x3003)
    (post := 0x13c9 :: 0 :: 0x80 :: 1 :: rest) (cost := 3) (spent := c + 12)
    ?_ (by omega) (by omega) fun s4 h4 rd4 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x3000, ctx, s3⟩) (dec_push hc (bs := [0x13, 0xc9]) (hb := by decide) (nextAt_trie (pc := 0x3000) (by decide +kernel))) (by decide)
      (by change 3 ≤ s3.machine.gasLeft; rw [h3.gas]; omega)
      (by dsimp only; rw [h3.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h3.stack] at stepEq
    exact stepEq
  refine replyWordStep h4 rd4 (nextPc := 0x3004)
    (post := 0x80 :: 1 :: rest) (cost := 10) (spent := c + 22)
    ?_ (by omega) (by omega) fun s5 h5 rd5 => ?_
  · exact Forward.step_jumpi_fall (r := ⟨0x3003, ctx, s4⟩) (dec_jump hc (jumpAt_trie (pc := 0x3003) (by decide +kernel))) h4.stack
      (by change 10 ≤ s4.machine.gasLeft; rw [h4.gas]; omega)
  refine replyWordStep h5 rd5 (nextPc := 0x3005)
    (post := 0 :: 0x80 :: 1 :: rest) (cost := 2) (spent := c + 24)
    ?_ (by omega) (by omega) fun s6 h6 rd6 => ?_
  · have stepEq := Forward.step_push0 (r := ⟨0x3004, ctx, s5⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x3004) (by decide +kernel))) push0
      (by change 2 ≤ s5.machine.gasLeft; rw [h5.gas]; omega)
      (by dsimp only; rw [h5.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h5.stack] at stepEq
    exact stepEq
  refine replyWordStep h6 rd6 (nextPc := 0x3006)
    (post := 1 :: 0x80 :: 0 :: rest) (cost := 3) (spent := c + 27)
    ?_ (by omega) (by omega) fun s7 h7 rd7 => ?_
  · exact Forward.step_swap (r := ⟨0x3005, ctx, s6⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x3005) (by decide +kernel))) (by dsimp only; rw [h6.stack]; rfl)
      (by change 3 ≤ s6.machine.gasLeft; rw [h6.gas]; omega)
  refine replyWordStep h7 rd7 (nextPc := 0x3009)
    (post := 0x3010 :: 1 :: 0x80 :: 0 :: rest) (cost := 3) (spent := c + 30)
    ?_ (by omega) (by omega) fun s8 h8 rd8 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x3006, ctx, s7⟩) (dec_push hc (bs := [0x30, 0x10]) (hb := by decide) (nextAt_trie (pc := 0x3006) (by decide +kernel))) (by decide)
      (by change 3 ≤ s7.machine.gasLeft; rw [h7.gas]; omega)
      (by dsimp only; rw [h7.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h7.stack] at stepEq
    exact stepEq
  refine replyWordStep h8 rd8 (nextPc := 0x3010)
    (post := 0x80 :: 0 :: rest) (cost := 10) (spent := c + 40)
    ?_ (by omega) (by omega) fun s9 h9 rd9 => ?_
  · exact Forward.step_jumpi_taken (r := ⟨0x3009, ctx, s8⟩) (dec_jump hc (jumpAt_trie (pc := 0x3009) (by decide +kernel))) h8.stack (by decide) (jumpable_of hc (by decide +kernel))
      (by change 10 ≤ s8.machine.gasLeft; rw [h8.gas]; omega)
  refine replyWordStep h9 rd9 (nextPc := 0x3011)
    (post := 0x80 :: 0 :: rest) (cost := 1) (spent := c + 41)
    ?_ (by omega) (by omega) fun s10 h10 rd10 => ?_
  · have stepEq := Forward.step_jumpdest (r := ⟨0x3010, ctx, s9⟩) (dec_jump hc (jumpAt_trie (pc := 0x3010) (by decide +kernel)))
      (by change 1 ≤ s9.machine.gasLeft; rw [h9.gas]; omega)
    dsimp only at stepEq
    rw [h9.stack] at stepEq
    exact stepEq
  refine replyWordStep h10 rd10 (nextPc := 0x3014)
    (post := 0x3029 :: 0x80 :: 0 :: rest) (cost := 3) (spent := c + 44)
    ?_ (by omega) (by omega) fun s11 h11 rd11 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x3011, ctx, s10⟩) (dec_push hc (bs := [0x30, 0x29]) (hb := by decide) (nextAt_trie (pc := 0x3011) (by decide +kernel))) (by decide)
      (by change 3 ≤ s10.machine.gasLeft; rw [h10.gas]; omega)
      (by dsimp only; rw [h10.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h10.stack] at stepEq
    exact stepEq
  refine replyWordStep h11 rd11 (nextPc := 0x3015)
    (post := 0 :: 0x80 :: 0x3029 :: rest) (cost := 3) (spent := c + 47)
    ?_ (by omega) (by omega) fun s12 h12 rd12 => ?_
  · exact Forward.step_swap (r := ⟨0x3014, ctx, s11⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x3014) (by decide +kernel))) (by dsimp only; rw [h11.stack]; rfl)
      (by change 3 ≤ s11.machine.gasLeft; rw [h11.gas]; omega)
  refine replyWordStep h12 rd12 (nextPc := 0x3016)
    (post := 0x80 :: 0x3029 :: rest) (cost := 2) (spent := c + 49)
    ?_ (by omega) (by omega) fun s13 h13 rd13 => ?_
  · exact Forward.step_pop (r := ⟨0x3015, ctx, s12⟩) (dec_plain hc (nextAt_trie (pc := 0x3015) (by decide +kernel))) h12.stack
      (by change 2 ≤ s12.machine.gasLeft; rw [h12.gas]; omega)
  refine replyWordStep h13 rd13 (nextPc := 0x3018)
    (post := 0x20 :: 0x80 :: 0x3029 :: rest) (cost := 3) (spent := c + 52)
    ?_ (by omega) (by omega) fun s14 h14 rd14 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x3016, ctx, s13⟩) (dec_push hc (bs := [0x20]) (hb := by decide) (nextAt_trie (pc := 0x3016) (by decide +kernel))) (by decide)
      (by change 3 ≤ s13.machine.gasLeft; rw [h13.gas]; omega)
      (by dsimp only; rw [h13.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h13.stack] at stepEq
    exact stepEq
  refine replyWordStep h14 rd14 (nextPc := 0x3019)
    (post := 0x20 :: 0x20 :: 0x80 :: 0x3029 :: rest) (cost := 2) (spent := c + 54)
    ?_ (by omega) (by omega) fun s15 h15 rd15 => ?_
  · have stepEq := Forward.step_context (r := ⟨0x3018, ctx, s14⟩) (op := .returndatasize) rfl (dec_plain hc (nextAt_trie (pc := 0x3018) (by decide +kernel)))
      (by change 2 ≤ s14.machine.gasLeft; rw [h14.gas]; omega)
      (by dsimp only; rw [h14.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h14.stack, rd14, length] at stepEq
    exact stepEq
  exact Reach.here ⟨rfl, rfl, h15⟩

/-- **The lock query, run.** From the prepared `STATICCALL`, the deployed PoolManager's
`exttload` runs and the position manager resumes at `0x3019` with the lock's transient word at
`0x80` of its memory. The world is unchanged; only the access charge varies. -/
theorem query_roundTrip {s : Frame.State} {rest : List U256} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (ready : Sh W s ((G - c).toU256 :: managerWord :: 0x80 :: 0x24 :: 0x80 :: 0x20 :: 0x80 :: rest)
      um2 G c)
    (gas : c + 3600 ≤ G) (width : G < 2 ^ 256) (room : rest.length + 10 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    Reach ⟨0x2ffc, ctx, s⟩ fun r => r.pc = 0x3019 ∧ r.context = ctx ∧
      ∃ charge m0, charge ≤ 2600 ∧ m0.size = 192 ∧
        m0.wordAt (U256.toNat 0x80) =
          (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot ∧
        Sh W r.state (0x20 :: 0x20 :: 0x80 :: 0x3029 :: rest) m0 G (c + charge + 913) := by
  have ordinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none := by
    rw [installed]
    have sizeDiffers : PoolManager.code.size ≠ eoaDelegatedCodeLength := by decide +kernel
    unfold getDelegatedCodeAddress
    exact ite_eq_right (fun designated => sizeDiffers designated.1)
  have notPrecompile : ¬ ctx.block.rules.isPrecompile managerWord.toAddress :=
    fork.not_precompile (by decide +kernel)
  obtain ⟨charge, bounded, spawn⟩ := query_step ready hc fork ordinary depth (by omega) width
  let word := (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot
  let output := word.toBytes
  let remaining := G - c - charge
  let grant := except64th remaining
  let child : Frame :=
    ⟨callMessage ctx grant 0 ctx.recipient managerWord.toAddress managerWord.toAddress true true
      ([0xf1, 0x35, 0xba, 0xaa] ++ lockSlot.toBytes) (W.state.get managerWord.toAddress).code false,
      callCheckpoint s managerWord.toAddress (0x80 :: rest) (grant + charge)
        [((0x80 : U256).toNat, (0x24 : U256).toNat), ((0x80 : U256).toNat, (0x20 : U256).toNat)]⟩
  let pending : Pending := ⟨.call (0x80 : U256).toNat (0x20 : U256).toNat, false⟩
  have spawning : step ⟨0x2ffc, ctx, s⟩ = .ok (.spawn child pending 0x2ffd) := spawn
  have enoughGrant : 859 ≤ child.message.gas := by
    have margin : 900 ≤ remaining := by dsimp only [remaining]; omega
    exact Nat.le_trans (by decide : 859 ≤ except64th 900) (except64th_mono margin)
  have installedAtChild : child.message.context.code = PoolManager.code := installed
  obtain ⟨running, out, meter, sub, trail, entered, ⟨childRun⟩, settled⟩ :=
    PoolManager.GasUnlock.exttload_call (f := child) (key := lockSlot) rfl rfl notPrecompile
      installedAtChild fork rfl rfl enoughGrant
  have savedWorld : child.checkpoint.world = W := ready.world
  rw [savedWorld] at settled childRun
  let result : Frame.Result := .success output (grant - 859) meter W sub trail
  let saved := child.checkpoint
  let resumed := resumedState ctx.block.rules pending saved result
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change (0x80 :: rest).length < 1024
    simp only [List.length_cons]
    omega
  have resumedOK := resume_success ctx.block.rules pending saved output (grant - 859)
    meter W sub trail fits (by rw [noStateGas]; intro impossible; cases impossible)
  have success : resumeCaller ctx.block.rules child pending (.ok result) = .ok resumed := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from resumedOK]
    rfl
  have exitResult : settle child (.finished output out) = .ok result := settled
  have restart : resumeCaller ctx.block.rules child pending
      (.ok (.finished output out) >>= settle child) = .ok resumed := by
    change resumeCaller ctx.block.rules child pending (settle child (.finished output out)) = .ok resumed
    rw [exitResult]
    exact success
  have charged : saved.gasLeft + (grant - 859) = G - (c + charge + 859) := by
    change s.machine.gasLeft - (grant + charge) + (grant - 859) = _
    rw [ready.gas]
    have fitsGrant : grant ≤ remaining := except64th_le _
    change 859 ≤ grant at enoughGrant
    dsimp only [remaining] at fitsGrant
    omega
  have length : output.length = 32 := U256.length_toBytes word
  let m0 := saved.memory.write 0x80 output
  have capped : output.take 32 = output := List.take_of_length_le (by omega)
  have savedSize : saved.memory.size = 192 := by
    change memorySizeAfterAccesses s.machine.memory.size
      [((0x80 : U256).toNat, (0x24 : U256).toNat), ((0x80 : U256).toNat, (0x20 : U256).toNat)] = 192
    rw [ready.memory, um2_extension]
  have m0Size : m0.size = 192 :=
    size_write_of_inside savedSize (by decide) 0x80 output (by rw [length]; decide)
  have m0Word : m0.wordAt (U256.toNat 0x80) = word := wordAt_mstore saved.memory 0x80 word
  have current : Sh W resumed (1 :: 0x80 :: rest) m0 (saved.gasLeft + (grant - 859)) 0 := by
    dsimp only [resumed, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨?_, ?_, ?_, Nat.zero_le _, rfl⟩
    · rfl
    · change saved.memory.write 0x80 (output.take 32) = m0
      rw [capped]
    · change saved.gasLeft + (grant - 859) = saved.gasLeft + (grant - 859) - 0
      rw [Nat.sub_zero]
  have readData : resumed.machine.returnData = output := by
    dsimp only [resumed, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    rfl
  obtain ⟨done, ⟨continuation⟩, atEnd, sameContext, final⟩ :=
    query_reply hc fork current readData length (by rw [charged]; omega) (by omega)
  exact ⟨done, ⟨.callRan spawning entered childRun restart continuation⟩, atEnd, sameContext,
    charge, m0, bounded, m0Size, m0Word, final.regas (by omega) (by rw [charged]; omega)⟩

end Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

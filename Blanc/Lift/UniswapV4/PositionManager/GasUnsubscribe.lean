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
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (takeNativeAccess accessDelegation_of_some
  accessDelegation_of_off)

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

/-- **The lock query as a call made**: a call made in `ctx`, whose code ran, to the PoolManager,
on `exttload(lockSlot)`'s call data, and making no call itself. -/
def LockQuery (ctx : CallContext) (made : Blanc.Chain.CallView.Call)
    (inside : List Blanc.Chain.CallView.Item) : Prop :=
  made.caller = some ctx ∧ made.ranCode = true ∧
    made.message.context.recipient = managerWord.toAddress ∧
    made.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ lockSlot.toBytes ∧
    Blanc.Chain.CallView.CallsAre (Blanc.Chain.CallView.calls inside) []

/-- **The lock query, run.** From the prepared `STATICCALL`, the deployed PoolManager's
`exttload` runs and the position manager resumes at `0x3019` with the lock's transient word at
`0x80` of its memory. The world is unchanged; only the access charge varies. The one call made
on the way is the query (`LockQuery`). -/
theorem query_roundTrip {s : Frame.State} {rest : List U256} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (ready : Sh W s ((G - c).toU256 :: managerWord :: 0x80 :: 0x24 :: 0x80 :: 0x20 :: 0x80 :: rest)
      um2 G c)
    (gas : c + 3600 ≤ G) (width : G < 2 ^ 256) (room : rest.length + 10 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    ReachKeeps ⟨0x2ffc, ctx, s⟩ (Blanc.Chain.CallView.CallsAre · [LockQuery ctx])
      fun r => r.pc = 0x3019 ∧ r.context = ctx ∧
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
  obtain ⟨running, out, meter, sub, trail, entered, childKeeps, settled⟩ :=
    PoolManager.GasUnlock.exttload_callKeeps (f := child) (key := lockSlot) rfl rfl notPrecompile
      installedAtChild fork rfl rfl enoughGrant
  have savedWorld : child.checkpoint.world = W := ready.world
  rw [savedWorld] at settled childKeeps
  obtain ⟨childRun, queryQuiet⟩ := childKeeps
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
  refine ⟨done, .callRan spawning entered childRun restart continuation.1, ?_, atEnd, sameContext,
    charge, m0, bounded, m0Size, m0Word, final.regas (by omega) (by rw [charged]; omega)⟩
  have calls := Blanc.Chain.CallView.calls_tried_callRan spawning entered childRun restart
    continuation.1
  rw [Blanc.Chain.CallView.calls_tried_callFree continuation.1 continuation.2] at calls
  rw [calls]
  exact ⟨⟨rfl, rfl, rfl, rfl, queryQuiet⟩, trivial⟩

/-! ### The memory at the end of the approval check -/

theorem qm3_w40 (m0 : Memory) (v : Vals) : (qm3 m0 v).wordAt (U256.toNat 0x40) = 0xa0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ _ _

theorem am5_w40 (m0 : Memory) (v : Vals) : (am5 m0 v).wordAt (U256.toNat 0x40) = 0xa0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    qm3_w40 m0 v

theorem om11_w40 (m0 : Memory) (v : Vals) : (om11 m0 v).wordAt (U256.toNat 0x40) = 0xa0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    qm3_w40 m0 v

/-- The approval check, whichever of the three ways the caller is allowed. -/
theorem approval_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (Rd : Reads W ctx v) (F : Facts v) (A : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (h0 : m0.size = 192)
    (h : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff), v.t, v.cw,
      (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t, 0xad0b27fb] (qm3 m0 v) G 0)
    (hg : 6818 ≤ G)
    (k : ∀ s' m1 G', G ≤ G' → G' ≤ G + 6818 → m1.size = 192 →
      m1.wordAt (U256.toNat 0x40) = 0xa0 →
      Sh W s' [0x0, v.t, 0xad0b27fb] m1 G' 6818 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  rcases A with B | B | B
  · exact holder_walk R B h (by omega) fun s' h' =>
      k s' _ (G + 6752) (by omega) (by omega) (qm3_size m0 v h0) (qm3_w40 m0 v)
        (h'.regas (by omega) (by omega))
  · exact approved_walk R Rd B h0 h (by omega) fun s' G' l u h' =>
      k s' _ (G' + 4542) (by omega) (by omega) (am5_size m0 v h0) (am5_w40 m0 v)
        (h'.regas (by omega) (by omega))
  · exact operator_walk R Rd F B h0 h (by omega) fun s' G' l u h' =>
      k s' _ G' l (by omega) (om11_size m0 v h0) (om11_w40 m0 v) h'

/-! ### Generic steps -/

/-- The gas word compared with the notification's bound `150000` (`0x249f0`). -/
theorem gas_ltCheck {g : Nat} (hg : 150000 ≤ g) (hw : g < 2 ^ 256) :
    U256.ltCheck g.toU256 0x249f0 = 0 := by
  have below : ¬ g < (0x249f0 : U256).toNat := by
    rw [show (0x249f0 : U256).toNat = 150000 by decide]
    omega
  rw [WordBits.ltCheck_eq, U256.toNat_toU256_of_lt hw, ite_eq_right_iff.mpr (fun c => absurd c below)]
  decide

/-- `EXTCODESIZE` at `pc`, priced cold (`2600`) and refunding the difference when warm. -/
theorem codeSize_step {pc : Nat} {s : Frame.State} {callee : U256} {S : List U256} {m : Memory}
    {G c : Nat} (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (hdec : nextAt code pc (.plain .extcodesize) = true)
    (h : Sh W s (callee :: S) m G c) (gas : c + 2600 ≤ G) (room : S.length < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2500 →
      Sh W t ((W.state.get callee.toAddress).code.size.toU256 :: S) m G' (c + 2600) →
      Reach ⟨pc + 1, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
  have access : ctx.block.rules.access = .eip2929 := (forks_access _ fork).2
  have decoded : NextOp.At ctx.code pc (.plain .extcodesize) := dec_plain hc hdec
  have enough : 2600 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  have stack := h.stack
  let stk := (s.world.state.get callee.toAddress).code.size.toU256 :: S
  have finish : ∀ (t : Frame.State) (charge : Nat), (charge = 100 ∨ charge = 2600) →
      step ⟨pc, ctx, s⟩ = .ok (.next (pc + 1) t) → t.machine.stack = stk →
      t.machine.memory = s.machine.memory → t.machine.gasLeft = s.machine.gasLeft - charge →
      t.world = s.world → Reach ⟨pc, ctx, s⟩ P := by
    intro t charge price next stk' mem left world
    have bounds : 100 ≤ charge ∧ charge ≤ 2600 := by rcases price with rfl | rfl <;> omega
    refine Reach.next next (k t (G + (2600 - charge)) (by omega) (by omega) ⟨?_, ?_, ?_, by omega, ?_⟩)
    · rw [stk']
      show (s.world.state.get callee.toAddress).code.size.toU256 :: S = _
      rw [h.world]
    · exact mem.trans h.memory
    · rw [left, h.gas]; omega
    · exact world.trans h.world
  by_cases warm : callee.toAddress ∈ s.accessedAddresses
  · exact finish _ 100 (.inl rfl)
      (GasCallback.positionCodeSizeWarmStep decoded fork stack room (by omega) warm) rfl rfl rfl rfl
  · let t := Frame.State.recordAccountRead ctx.block.rules callee.toAddress
      ((wordPost s stk 2600).addAccessedAddress callee.toAddress)
    refine finish t 2600 (.inr rfl) ?_ rfl rfl rfl rfl
    rw [step_of_next (r := ⟨pc, ctx, s⟩) decoded]
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, Machine.popToAddress, ReadPrice.quote, ReadResult.finish,
      ReadTarget.readKey, Frame.State.liftRead, Frame.State.readView, NextOp.size, access,
      warm, schedule, Machine.pop, stack, Frame.State.withMachine, Machine.chargeGas,
      safeSub, Machine.push, room, Step.ofHalt, Bool.not_true, Bool.false_eq_true,
      pragueGasSchedule, Nat.add_zero, enough, ↓reduceIte]
    rfl

/-- **A call that returned, then a stretch that keeps `Ps`**: the call comes first, as the child's
item (`ChildCall`, read as `C`), whether the child completed at entry or its code ran. -/
theorem reachKeeps_spawn {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {x : Except Fault Frame.Result} {res : Frame.Result} {s' : Frame.State}
    {C : Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    (hs : step r = .ok (.spawn child pending pc)) (hres : Frame.ChildResult child x)
    (hx : x = .ok res)
    (resumed : resumeCaller r.context.block.rules child pending (.ok res) = .ok s')
    (row : ∀ made inside, ChildCall r.context child made inside → C made inside)
    (rest : ReachKeeps ⟨pc, r.context, s'⟩ (Blanc.Chain.CallView.CallsAre · Ps) P) :
    ReachKeeps r (Blanc.Chain.CallView.CallsAre · (C :: Ps)) P := by
  cases hres with
  | done he' =>
    subst hx
    exact ReachKeeps.doneAre hs he' resumed (row _ _ ⟨rfl, rfl, .inl ⟨rfl, he', rfl, rfl⟩⟩) rest
  | @ran cr he' =>
    obtain ⟨run⟩ := Frame.Run.nonempty cr
    exact ReachKeeps.ranAre (Qc := fun _ => True) hs he' ⟨run, trivial⟩ (by rw [hx]; exact resumed)
      (fun c _ => row _ _ ⟨rfl, rfl, .inr ⟨rfl, cr, _, c, he', rfl, rfl, rfl⟩⟩) rest

/-- A child opened by `step` whose result is a `Frame.Result` (no fault), whichever way it is
produced (at entry, or by a run of its frame), hands the caller on to its resumption. -/
theorem reach_spawn {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {x : Except Fault Frame.Result} {res : Frame.Result} {s' : Frame.State}
    (hs : step r = .ok (.spawn child pending pc)) (hres : Frame.ChildResult child x)
    (hx : x = .ok res)
    (resumed : resumeCaller r.context.block.rules child pending (.ok res) = .ok s')
    (rest : ReachAny ⟨pc, r.context, s'⟩ P) : ReachAny r P := by
  obtain ⟨e, ⟨p⟩, he⟩ := rest
  cases hres with
  | done he' =>
    subst hx
    exact ⟨e, ⟨.callDone hs he' resumed p⟩, he⟩
  | @ran cr he' =>
    obtain ⟨run⟩ := Frame.Run.nonempty cr
    exact ⟨e, ⟨.callRan hs he' run (by rw [hx]; exact resumed) p⟩, he⟩

theorem extends_of_inside {m : Memory} {pairs : List (Nat × Nat)}
    (h : memorySizeAfterAccesses m.size pairs = m.size) : m.extends pairs = m := by
  obtain ⟨d, n, wf⟩ := m
  change Memory.mk d (memorySizeAfterAccesses n pairs) _ = Memory.mk d n wf
  rw [Memory.mk.injEq]
  exact ⟨rfl, h⟩

/-! ### The two writes -/

/-- The world after the first `SSTORE`: `positionInfo[t]` with its subscriber flag cleared. -/
def world1 (W : World) (ctx : CallContext) (v : Vals) : World :=
  sstoreWorld W ctx.recipient (keccakTwoWords v.t 0x9)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 v.info)

/-- The world after the second `SSTORE`: `_subscriber[t]` with its address cleared. -/
def world2 (W : World) (ctx : CallContext) (v : Vals) : World :=
  sstoreWorld (world1 W ctx v) ctx.recipient (keccakTwoWords v.t 0x7)
    (U256.and 0xffffffffffffffffffffffff0000000000000000000000000000000000000000 v.sw2)

/-- The notification's operands at the `CALL` (pc `0x326a`). -/
abbrev callStack (v : Vals) : List U256 :=
  [0x249f0, v.subWord, 0x0, 0xa0, 0x24, 0xa0, 0x0, 0xa0, v.t, v.subWord, 0x20, 0xad0b27fb]

/-- The `Unsubscription` log's operands (pc `0x31f6`). -/
abbrev logStack (v : Vals) : List U256 :=
  [0x0, 0x0, 0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t,
    v.subWord, 0x20, 0xad0b27fb]

/-! ### From pc `0` to the notification or, without subscriber code, to the log -/

/-- **From pc `0` to the end of the approval check** (pc `0x1c70`): the entry, the lock query,
the owner read and the approval check. `Gr` is the gas left, at least `G` less the worst-case
price `13789`. -/
theorem toApproved {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (F : Facts v)
    (A : IsHolder v ∨ IsApproved v ∨ IsOperator v) (hcd : ctx.calldata.length = 36)
    (hsel : SelectorIs ctx.calldata)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (h : Sh W s [] Memory.empty G 0) (gas : 20000 ≤ G) (width : G < 2 ^ 256) :
    ReachKeeps ⟨0, ctx, s⟩ (Blanc.Chain.CallView.CallsAre · [LockQuery ctx])
      fun r => r.pc = 0x1c70 ∧ r.context = ctx ∧ ∃ m1 Gr, m1.size = 192 ∧
      m1.wordAt (U256.toNat 0x40) = 0xa0 ∧ G ≤ Gr + 13789 ∧ Gr ≤ G ∧
      Sh W r.state [0x0, v.t, 0xad0b27fb] m1 Gr 0 := by
  have hc := R.code
  have fork := R.fork
  have walked : Reach ⟨0, ctx, s⟩ fun q => ReachKeeps q
      (Blanc.Chain.CallView.CallsAre · [LockQuery ctx]) fun r => r.pc = 0x1c70 ∧ r.context = ctx ∧
        ∃ m1 Gr, m1.size = 192 ∧ m1.wordAt (U256.toNat 0x40) = 0xa0 ∧ G ≤ Gr + 13789 ∧ Gr ≤ G ∧
          Sh W r.state [0x0, v.t, 0xad0b27fb] m1 Gr 0 := by
    refine entry_walk hc fork hcd hsel h (by omega) fun s1 h1 => ?_
    refine head_walk R h1 (by omega) fun s2 h2 => ?_
    have room : ([0x1c60, v.t, 0xad0b27fb] : List U256).length + 10 < 1024 := by
      simp only [List.length_cons, List.length_nil]; omega
    refine Reach.here (((query_roundTrip hc fork h2 (by omega) width room installed depth).transAre
      (Ps' := []) ?_).mono (fun _ q => by rw [List.append_nil] at q; exact q) fun _ q => q)
    rintro ⟨pc, context, s3⟩ ⟨hpc, hctx, charge, m0, bounded, h0, hret, h3⟩
    change pc = 0x3019 at hpc
    change context = ctx at hctx
    subst pc context
    rw [lock] at hret
    refine Reach.keeps ?_
    refine query_walk R Rd F h0 hret (h3.regas (G' := G - (905 + charge + 913)) (c' := 0) (by omega)
      (by omega)) (by omega) fun s4 G4 l4 u4 h4 => ?_
    refine approval_walk R Rd F A h0 (h4.regas (G' := G4 - 2553) (c' := 0) (by omega) (by omega))
      (by omega) fun s5 m1 G5 l5 u5 size1 free1 h5 => ?_
    have lo : G ≤ G5 - 6818 + 13789 := by clear * - gas bounded l4 u4 l5 u5; omega
    have up : G5 - 6818 ≤ G :=
      Nat.sub_le_iff_le_add.mpr (by clear * - gas bounded l4 u4 l5 u5; omega)
    exact Reach.here ⟨rfl, rfl, m1, G5 - 6818, size1, free1, lo, up,
      h5.regas (by omega) (by omega)⟩
  obtain ⟨q, ⟨p⟩, hq⟩ := walked
  exact ReachKeeps.prefix p hq

/-- **The two writes and the first code read** (pc `0x1c70` to `0x31ce`): the subscriber read,
`positionInfo[t]`'s flag cleared, `_subscriber[t]`'s address cleared, and the subscriber's code
size read in the written world `world2`. At most `53469` gas. -/
theorem toCodeCheck {s : Frame.State} {m1 : Memory} {Gr : Nat} (R : Req ctx v)
    (Rd : Reads W ctx v) (F : Facts v) (Re : Reads1 (world1 W ctx v) ctx v)
    (notStatic : ctx.isStatic = false) (size1 : m1.size = 192)
    (h : Sh W s [0x0, v.t, 0xad0b27fb] m1 Gr 0) (gas : 60000 ≤ Gr) :
    Reach ⟨0x1c70, ctx, s⟩ fun r => r.pc = 0x31ce ∧ r.context = ctx ∧ ∃ Gq,
      Gr ≤ Gq + 53469 ∧ Gq ≤ Gr ∧
      Sh (world2 W ctx v) r.state
        (((world2 W ctx v).state.get v.subWord.toAddress).code.size.toU256 ::
          [v.t, v.subWord, 0x20, 0xad0b27fb]) (tm6 m1 v) Gq 0 := by
  have hc := R.code
  have fork := R.fork
  refine clear_walk R Rd F size1 h (by omega) fun s6 G6 l6 u6 h6 => ?_
  have h6' := h6.regas (G' := G6 - 4463) (c' := 0) (by omega) (by omega)
  have b6 : Gr ≤ G6 - 4463 + 4463 ∧ G6 - 4463 ≤ Gr :=
    ⟨by clear * - gas l6 u6; omega, Nat.sub_le_iff_le_add.mpr (by clear * - gas l6 u6; omega)⟩
  generalize G6 - 4463 = a6 at h6' b6
  clear l6 u6 h6
  refine h6'.sstore hc (nextAt_trie (by decide +kernel)) fork notStatic (by omega) 22100 rfl
    fun s7 G7 l7 u7 h7 => ?_
  refine unset_walk R Re size1 (h7.regas (G' := G7 - 22100) (c' := 0) (by omega) (by omega))
    (by omega) fun s8 G8 l8 u8 h8 => ?_
  have h8' := h8.regas (G' := G8 - 2194) (c' := 0) (by omega) (by omega)
  have b8 : Gr ≤ G8 - 2194 + 28757 ∧ G8 - 2194 ≤ Gr :=
    ⟨by clear * - gas b6 l7 u7 l8 u8; omega,
      Nat.sub_le_iff_le_add.mpr (by clear * - gas b6 l7 u7 l8 u8; omega)⟩
  generalize G8 - 2194 = a8 at h8' b8
  clear l7 u7 h7 l8 u8 h8 h6' b6
  refine h8'.sstore hc (nextAt_trie (by decide +kernel)) fork notStatic (by omega) 22100 rfl
    fun s9 G9 l9 u9 h9 => ?_
  refine codecheck_walk R (h9.regas (G' := G9 - 22100) (c' := 0) (by omega) (by omega))
    (by omega) fun s10 h10 => ?_
  refine codeSize_step hc fork (nextAt_trie (by decide +kernel)) h10 (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) fun s11 G11 l11 u11 h11 => ?_
  have lo : Gr ≤ G11 - 2612 + 53469 := by clear * - gas b8 l9 u9 l11 u11; omega
  have up : G11 - 2612 ≤ Gr :=
    Nat.sub_le_iff_le_add.mpr (by clear * - gas b8 l9 u9 l11 u11; omega)
  exact Reach.here ⟨rfl, rfl, G11 - 2612, lo, up, h11.regas (by omega) (by omega)⟩

/-- **The code test, the gas test and the notification's operands** (pc `0x31ce` to the `CALL` at
`0x326a`, or, without code, to the log at `0x31f6`). -/
theorem toNotify {s : Frame.State} {m1 : Memory} {Gq : Nat} {W2 : World} (R : Req ctx v)
    (size1 : m1.size = 192) (free1 : m1.wordAt (U256.toNat 0x40) = 0xa0)
    (h : Sh W2 s ((W2.state.get v.subWord.toAddress).code.size.toU256 ::
      [v.t, v.subWord, 0x20, 0xad0b27fb]) (tm6 m1 v) Gq 0)
    (gas : 160000 ≤ Gq) (width : Gq < 2 ^ 256)
    (kCall : ∀ s' Gr, Gq ≤ Gr + 2766 → Gr ≤ Gq →
      (W2.state.get v.subWord.toAddress).code.size.toU256 ≠ 0 →
      Sh W2 s' (callStack v) (tm8 m1 v) Gr 0 → Reach ⟨0x326a, ctx, s'⟩ P)
    (kNone : ∀ s' Gr, Gq ≤ Gr + 22 → Gr ≤ Gq →
      (W2.state.get v.subWord.toAddress).code.size.toU256 = 0 →
      Sh W2 s' (logStack v) (tm6 m1 v) Gr 0 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x31ce, ctx, s⟩ P := by
  have hc := R.code
  have fork := R.fork
  refine h.push hc (pc := 0x31ce) [0x31, 0xf8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl) 0x31f8 3 (by decide +kernel) rfl
    fun s12 h12 => ?_
  by_cases present : (W2.state.get v.subWord.toAddress).code.size.toU256 = 0
  · refine (h12.snd_eq present).jumpi_fall hc (pc := 0x31d1) (jumpAt_trie (by decide +kernel))
      (by omega) 13 rfl fun s13 h13 => ?_
    refine noCode_walk R (h13.regas (G' := Gq - 13) (c' := 0) (by omega) (by omega))
      (by omega) fun s14 h14 => ?_
    exact kNone s14 (Gq - 13 - 9) (by omega) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
      present (h14.regas (by omega) (by omega))
  · refine h12.jumpi_taken hc (pc := 0x31d1) (jumpAt_trie (by decide +kernel)) present
      (by decide +kernel) (by omega) 0x31f8 13 (by decide +kernel) rfl fun s13 h13 => ?_
    refine td0 R (gas_ltCheck (g := Gq - 13 - 3) (by omega) (by omega))
      (h13.regas (G' := Gq - 13) (c' := 0) (by omega) (by omega)) (by omega) fun s14 h14 => ?_
    refine codeSize_step hc fork (nextAt_trie (by decide +kernel)) h14 (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega) fun s15 G15 l15 u15 h15 => ?_
    refine h15.un hc (op := .iszero) rfl (pc := 0x3224) (nextAt_trie (by decide +kernel)) (by omega)
      (of_decide_eq_true rfl) 0x0 (ite_eq_right_iff.mpr fun c => absurd c present) (31 + 2600 + 3) rfl fun s16 h16 => ?_
    refine h16.push hc (pc := 0x3225) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (of_decide_eq_true rfl) 0x2a6 (31 + 2600 + 6) (by decide +kernel) rfl
      fun s17 h17 => ?_
    refine h17.jumpi_fall hc (pc := 0x3228) (jumpAt_trie (by decide +kernel)) (by omega)
      (31 + 2600 + 16) rfl fun s18 h18 => ?_
    refine notifyArgs_walk R size1 free1 (h18.regas (G' := G15 - (31 + 2600 + 16)) (c' := 0)
      (by omega) (by omega)) (by omega) fun s19 h19 => ?_
    have lo : Gq ≤ G15 - (31 + 2600 + 16) - 89 + 2766 := by clear * - gas l15 u15; omega
    have up : G15 - (31 + 2600 + 16) - 89 ≤ Gq :=
      Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add.mpr (by clear * - gas l15 u15; omega))
    exact kCall s19 (G15 - (31 + 2600 + 16) - 89) lo up present (h19.regas (by omega) (by omega))

/-! ### The notification and the end -/

/-- The delegate's charge of a code access (EIP-7702) is at most the cold access price under the
walks' rules: none without a designator (or with delegation off), the delegate's access price with
one. -/
theorem takeNativeAccess_delegate_le {ctx : CallContext} (fork : WalkRules ctx.block.fork)
    (s : Frame.State) (callee : Address) : (takeNativeAccess ctx s callee).2.2.2.1 ≤ 2600 := by
  unfold takeNativeAccess
  cases on : ctx.block.rules.delegationEnabled with
  | false =>
    rw [accessDelegation_of_off _ _ _ on]
    exact Nat.zero_le _
  | true =>
    cases h : getDelegatedCodeAddress ((s.addAccessedAddress callee).code callee) with
    | none =>
      rw [accessDelegation_of_none _ _ _ h]
      exact Nat.zero_le _
    | some d =>
      have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
      rw [accessDelegation_of_some _ _ _ _ on h]
      change ctx.block.rules.gas.accessCost d _ ≤ 2600
      rw [schedule]
      exact accessCost_le_cold _ _

/-- With the code access not delegated, the code runs at the callee itself and precompiles stay
enabled. -/
theorem takeNativeAccess_address_of_plain {ctx : CallContext} {s : Frame.State} {callee : Address}
    (plain : (takeNativeAccess ctx s callee).1 = false) :
    (takeNativeAccess ctx s callee).2.1 = callee := by
  revert plain
  unfold takeNativeAccess
  cases on : ctx.block.rules.delegationEnabled with
  | false =>
    rw [accessDelegation_of_off _ _ _ on]
    exact fun _ => rfl
  | true =>
    cases h : getDelegatedCodeAddress ((s.addAccessedAddress callee).code callee) with
    | none =>
      rw [accessDelegation_of_none _ _ _ h]
      exact fun _ => rfl
    | some d =>
      rw [accessDelegation_of_some _ _ _ _ on h]
      exact fun no => by cases no

/-- **A `CALL` with no value opens its child, the callee's code resolved** (EIP-7702): as
`Forward.step_call`, for any callee. The access resolves the callee's code as `takeNativeAccess`
does (a delegation designator runs its delegate's code, charging the delegate's access and warming
it, with precompiles disabled); the caller pays the callee's access, the delegate's and the
extension, and its checkpoint keeps the warmed addresses. -/
theorem step_call_resolved {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.message .call))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    {gas callee inI inS outI outS : U256} {rest : List U256}
    (hs : r.state.machine.stack = gas :: callee :: 0 :: inI :: inS :: outI :: outS :: rest)
    (hdepth : r.context.depthLeft ≠ 0)
    {ext : Nat} (hext : calculateMemoryGasCost (memorySizeAfterAccesses r.state.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size = ext)
    (hpay : r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses +
      (takeNativeAccess r.context r.state callee.toAddress).2.2.2.1 + ext ≤ r.state.machine.gasLeft)
    {cost grant : Nat}
    (hq : MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses +
        (takeNativeAccess r.context r.state callee.toAddress).2.2.2.1) = (cost, grant)) :
    step r = .ok (.spawn
      ⟨callMessage r.context grant 0 r.context.recipient callee.toAddress
        (takeNativeAccess r.context r.state callee.toAddress).2.1 true false
        (Array.sliceD r.state.machine.memory.data inI.toNat inS.toNat 0)
        (takeNativeAccess r.context r.state callee.toAddress).2.2.1
        (takeNativeAccess r.context r.state callee.toAddress).1,
        { callCheckpoint r.state callee.toAddress rest (cost + ext)
            [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)] with
          substate := (takeNativeAccess r.context r.state callee.toAddress).2.2.2.2.substate }⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (r.pc + 1)) := by
  obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses, takeNativeAccess] at hdec hsg hacc hs hdepth hext hpay hq ⊢
  subst hs
  have resolve : ∃ dis ca cd dc sub', ∀ machine : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨machine, w, sub, tr⟩ callee.toAddress) callee.toAddress =
        ⟨dis, ca, cd, dc, ⟨machine, w, sub', tr⟩⟩ := by
    cases on : ctx.block.rules.delegationEnabled with
    | false =>
      exact ⟨false, callee.toAddress, (w.state.get callee.toAddress).code, 0,
        sub.addAccessedAddress callee.toAddress, fun machine => accessDelegation_of_off _ _ _ on⟩
    | true =>
      cases h : getDelegatedCodeAddress (w.state.get callee.toAddress).code with
      | none =>
        exact ⟨false, callee.toAddress, (w.state.get callee.toAddress).code, 0,
          sub.addAccessedAddress callee.toAddress, fun machine => accessDelegation_of_none _ _ _ h⟩
      | some d =>
        exact ⟨true, d, (w.state.get d).code,
          ctx.block.rules.gas.accessCost d (sub.addAccessedAddress callee.toAddress).accessedAddresses,
          (sub.addAccessedAddress callee.toAddress).addAccessedAddress d,
          fun machine => accessDelegation_of_some _ _ _ _ on h⟩
  obtain ⟨dis, ca, cd, dc, sub', resolved⟩ := resolve
  simp only [resolved] at hpay hq ⊢
  have e1 : cost = (MessageCall.gasCostAndChildGas 0 gas.toNat gl ext
      (ctx.block.rules.gas.accessCost callee.toAddress sub.accessedAddresses + dc)).1 := by
    rw [hq]
  have e2 : grant = (MessageCall.gasCostAndChildGas 0 gas.toNat gl ext
      (ctx.block.rules.gas.accessCost callee.toAddress sub.accessedAddresses + dc)).2 := by
    rw [hq]
  subst e1 e2
  clear hq
  have hcost := callCost_le (gas := gas.toNat) (cs := Gas.callStipend)
    (Nat.add_comm _ _ ▸ Nat.add_comm _ _ ▸ hpay)
  have hbal : ∀ b : U256, ¬ b < 0 := fun b h => by
    have := U256.lt_iff_toNat_lt_toNat.mp h
    rw [U256.toNat_zero] at this
    omega
  rw [step_of_next hdec]
  simp only [NextOp.step, MessageOp.step, hsg, hacc, MessageOp.Outcome.ofExcept,
    MessageOp.Outcome.toStep, NextOp.size, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
    Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, resolved]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Machine.memoryExpansionCost, hext, U256.toNat_zero, or_true, ↓reduceIte, Nat.add_zero, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, hcost, Frame.State.withMachine,
    Except.assert, hbal, prepareCall.step, hdepth]
  rfl

/-- **The subscriber's code access** at the notification (EIP-7702): `takeNativeAccess` at the
subscriber's address. With a delegation designator in the subscriber's code it runs the
delegate's code, charging the delegate's access. -/
abbrev notifyAccess (ctx : CallContext) (s : Frame.State) (v : Vals) :
    Bool × Address × ByteArray × Nat × Frame.State :=
  takeNativeAccess ctx s v.subWord.toAddress

/-- The bounded `notifyUnsubscribe(t)` child the `CALL` at `0x326a` opens: no value, the
36 bytes at `0xa0` as call data, run at the subscriber's address with the code its access resolves
to (`notifyAccess`: its own, or its delegate's), and `grant` gas (at most `150000`); the caller's
checkpoint keeps the warmed addresses. -/
def notifyChild (ctx : CallContext) (s : Frame.State) (v : Vals) (m1 : Memory)
    (grant access : Nat) : Frame :=
  ⟨callMessage ctx grant 0 ctx.recipient v.subWord.toAddress (notifyAccess ctx s v).2.1 true false
      (Array.sliceD (tm8 m1 v).data (0xa0 : U256).toNat (0x24 : U256).toNat 0)
      (notifyAccess ctx s v).2.2.1 (notifyAccess ctx s v).1,
    { callCheckpoint s v.subWord.toAddress [0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] (grant + access)
        [((0xa0 : U256).toNat, (0x24 : U256).toNat), ((0xa0 : U256).toNat, (0 : U256).toNat)] with
      substate := (notifyAccess ctx s v).2.2.2.2.substate }⟩

/-- **The notification as a call made**: a call made in `ctx`, whose item is that of the
subscriber's `notifyUnsubscribe` frame `notifyChild ctx s v m1 grant access` for some caller state,
memory, grant and access charge (`ChildCall`). -/
def NotifyMade (ctx : CallContext) (v : Vals) (made : Blanc.Chain.CallView.Call)
    (inside : List Blanc.Chain.CallView.Item) : Prop :=
  ∃ s m1 grant access, ChildCall ctx (notifyChild ctx s v m1 grant access) made inside

/-- **The notification enters fresh**: with the subscriber not a precompile (or its code
delegated, which disables precompiles), the notification's frame runs its code at pc `0` in its
message's context, with an empty stack and memory, its message's gas, and its checkpoint's world. -/
theorem enter_notify_fresh {s : Frame.State} {m1 : Memory} {grant access : Nat}
    (hp : ¬ ctx.block.rules.isPrecompile v.subWord.toAddress) :
    ∃ cr, enter (notifyChild ctx s v m1 grant access) = .run cr ∧ cr.pc = 0 ∧
      cr.context = (notifyChild ctx s v m1 grant access).message.context ∧
      Sh (notifyChild ctx s v m1 grant access).checkpoint.world cr.state [] Memory.empty
        (notifyChild ctx s v m1 grant access).message.gas 0 := by
  cases plain : (notifyAccess ctx s v).1 with
  | false =>
    exact enter_call_fresh (a := v.subWord.toAddress) rfl rfl
      (by
        change some (takeNativeAccess ctx s v.subWord.toAddress).2.1 = some _
        rw [takeNativeAccess_address_of_plain plain]) hp
  | true =>
    let f := notifyChild ctx s v m1 grant access
    have hw : f.enteredWorld = f.checkpoint.world := by
      unfold Frame.enteredWorld
      rfl
    have transfer : f.message.transfer f.enteredWorld = .ok f.checkpoint.world := by
      unfold Message.transfer
      rw [hw]
      exact ite_eq_right fun h => h.2 rfl
    exact ⟨_, MessageExecution.enterWith_eq_run_of_disablePrecompiles f f.startState
      f.checkpoint.world transfer plain, rfl, rfl, Sh.entered f⟩

/-- **A call whose code is at `a` returns at all.** Every child a frame spawns whose code address
is `a` (for a delegated account, its delegate), under rules without state gas, ends in a result
(success, revert or exceptional halt, out of gas included) rather than a fault of the model (a
precompile's cryptographic failure or a broken internal invariant). The child is a spawned one:
an unfunded value transfer faults at entry, and a spawn has checked the caller's balance. -/
def SubscriberReturns (a : Address) : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat) (x : Except Fault Frame.Result),
    step r = .ok (.spawn child p pc) → child.message.codeAddress = some a →
      r.context.block.rules.stateGas = none → Frame.ChildResult child x → ∃ res, x = .ok res

/-- The `CALL` at `0x326a` opens the notification with the requested `150000` gas, of which the
child gets `grant ≤ 150000`; the caller pays `grant` and the access, the subscriber's and, for a
delegated subscriber (EIP-7702), its delegate's (`access ≤ 5200`). -/
theorem notify_step {s : Frame.State} {W2 : World} {m1 : Memory} {Gr : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W2 s (callStack v) (tm8 m1 v) Gr 0) (size1 : m1.size = 192)
    (depth : ctx.depthLeft ≠ 0) (gas : 5200 ≤ Gr) :
    ∃ access grant, access ≤ 5200 ∧ grant ≤ 150000 ∧ grant + access ≤ Gr ∧
      step ⟨0x326a, ctx, s⟩ = .ok (.spawn (notifyChild ctx s v m1 grant access)
        ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩ 0x326b) := by
  have decoded : NextOp.At ctx.code 0x326a (.message .call) :=
    dec_next hc (nextAt_trie (by decide +kernel))
  let access := ctx.block.rules.gas.accessCost v.subWord.toAddress s.accessedAddresses +
    (notifyAccess ctx s v).2.2.2.1
  let grant := (MessageCall.gasCostAndChildGas 0 (0x249f0 : U256).toNat s.machine.gasLeft 0
    access).2
  have bounded : access ≤ 5200 := by
    have own : ctx.block.rules.gas.accessCost v.subWord.toAddress s.accessedAddresses ≤ 2600 := by
      rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ fork).1]
      exact accessCost_le_cold _ _
    have delegate := takeNativeAccess_delegate_le fork s v.subWord.toAddress
    change ctx.block.rules.gas.accessCost v.subWord.toAddress s.accessedAddresses +
      (takeNativeAccess ctx s v.subWord.toAddress).2.2.2.1 ≤ 5200
    omega
  have payable : access + 0 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  have quoted : MessageCall.gasCostAndChildGas 0 (0x249f0 : U256).toNat s.machine.gasLeft 0 access =
      (grant + access, grant) :=
    Prod.ext (MessageCall.gasCostAndChildGas_cost_of_zero_value _ _ _ _ _) rfl
  have expansion : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [((0xa0 : U256).toNat, (0x24 : U256).toNat), ((0xa0 : U256).toNat, (0 : U256).toNat)]) -
      calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory, tm8_size m1 v size1]
    decide
  have spawn := step_call_resolved (r := ⟨0x326a, ctx, s⟩) decoded (forks_gas _ fork).2
    (forks_access _ fork).2 h.stack depth expansion payable quoted
  dsimp only [Nat.add_zero] at spawn
  rw [h.memory] at spawn
  have capped := MessageCall.gasCostAndChildGas_child_at_most_requested_of_zero_value
    (0x249f0 : U256).toNat s.machine.gasLeft 0 access Gas.callStipend
  have fits := callCost_le (gas := (0x249f0 : U256).toNat) (cs := Gas.callStipend) payable
  rw [quoted] at fits
  refine ⟨access, grant, bounded, Nat.le_trans capped (by decide), ?_, spawn⟩
  have left : s.machine.gasLeft = Gr := by rw [h.gas, Nat.sub_zero]
  dsimp only at fits
  omega

/-- A successful notification resumes the position manager with the child's world and a `1`. -/
theorem notify_success {s : Frame.State} {W2 : World} {m1 : Memory} {Gr grant access : Nat}
    {res : Frame.Result} (fork : WalkRules ctx.block.fork) (size1 : m1.size = 192)
    (h : Sh W2 s (callStack v) (tm8 m1 v) Gr 0) (hf : res.failed = false) :
    ∃ resumed Wf, resumeCaller ctx.block.rules (notifyChild ctx s v m1 grant access)
      ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩ (.ok res) = .ok resumed ∧
      Sh Wf resumed [0x1, 0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] (tm8 m1 v)
        (Gr - (grant + access) + res.gasLeft) 0 := by
  let child := notifyChild ctx s v m1 grant access
  let pending : Pending := ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩
  let saved := child.checkpoint
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change ([0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] : List U256).length < 1024
    simp only [List.length_cons, List.length_nil]
    omega
  have savedMemory : saved.machine.memory = tm8 m1 v := by
    change s.machine.memory.extends _ = _
    rw [h.memory]
    exact extends_of_inside (by rw [tm8_size m1 v size1]; decide)
  have savedGas : saved.machine.gasLeft = Gr - (grant + access) := by
    change s.machine.gasLeft - (grant + access) = _
    rw [h.gas, Nat.sub_zero]
  cases res with
  | success output childGas meter after sub trail =>
    have resumedOK := resume_success ctx.block.rules pending saved output childGas meter after sub
      trail fits (by rw [noStateGas]; intro impossible; cases impossible)
    refine ⟨resumedState ctx.block.rules pending saved
      (.success output childGas meter after sub trail), after, ?_, ?_⟩
    · show resumeCaller ctx.block.rules child pending
        (.ok (.success output childGas meter after sub trail)) = _
      simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint
        (.success output childGas meter after sub trail) = _ from resumedOK]
      rfl
    · dsimp only [resumedState, returnedMachine, absorbMeters]
      rw [noStateGas]
      refine ⟨rfl, ?_, ?_, Nat.zero_le _, rfl⟩
      · exact savedMemory
      · change saved.machine.gasLeft + childGas = _
        rw [savedGas, Nat.sub_zero]
        rfl
  | revert => exact absurd hf (by simp only [Frame.Result.failed]; decide)
  | halt => exact absurd hf (by simp only [Frame.Result.failed]; decide)

/-- A failed notification (revert or exceptional halt) resumes the position manager with the
world it had at the call and a `0`. -/
theorem notify_failure {s : Frame.State} {W2 : World} {m1 : Memory} {Gr grant access : Nat}
    {res : Frame.Result} (fork : WalkRules ctx.block.fork) (size1 : m1.size = 192)
    (h : Sh W2 s (callStack v) (tm8 m1 v) Gr 0) (hf : res.failed = true) :
    ∃ resumed, resumeCaller ctx.block.rules (notifyChild ctx s v m1 grant access)
      ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩ (.ok res) = .ok resumed ∧
      Sh W2 resumed [0x0, 0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] (tm8 m1 v)
        (Gr - (grant + access) + res.gasLeft) 0 := by
  let child := notifyChild ctx s v m1 grant access
  let pending : Pending := ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩
  let saved := child.checkpoint
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change ([0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] : List U256).length < 1024
    simp only [List.length_cons, List.length_nil]
    omega
  have savedMemory : saved.machine.memory = tm8 m1 v := by
    change s.machine.memory.extends _ = _
    rw [h.memory]
    exact extends_of_inside (by rw [tm8_size m1 v size1]; decide)
  have savedGas : saved.machine.gasLeft = Gr - (grant + access) := by
    change s.machine.gasLeft - (grant + access) = _
    rw [h.gas, Nat.sub_zero]
  have resumedOK := resume_failed ctx.block.rules pending saved res hf fits
    (by rw [noStateGas]; intro impossible; cases impossible)
  rw [noStateGas] at resumedOK
  let restored : Frame.State :=
    { machine := returnedMachine ctx.block.rules pending saved.machine res
      world := saved.world
      substate := saved.substate.keepTouch res.trail
      trail := saved.trail.absorb res.trail }
  have checked : resumeCaller ctx.block.rules child pending (.ok res) = .ok restored := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint res = _ from resumedOK]
    rfl
  have machine := returnedMachine_failed_call ctx.block.rules pending saved.machine res rfl hf
  rw [noStateGas] at machine
  refine ⟨restored, checked, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
  · change (returnedMachine ctx.block.rules pending saved.machine res).stack = _
    rw [machine]
    rfl
  · change (returnedMachine ctx.block.rules pending saved.machine res).memory = _
    rw [machine]
    exact savedMemory
  · change (returnedMachine ctx.block.rules pending saved.machine res).gasLeft = _
    rw [machine, savedGas, Nat.sub_zero]
  · change s.world = W2
    exact h.world

theorem logPaid {m : Memory} :
    memorySizeAfterAccess m.size (U256.toNat 0) (U256.toNat 0) = m.size := by
  have z : U256.toNat (0 : U256) = 0 := by decide
  simp only [memorySizeAfterAccess, z, ↓reduceIte]

theorem jdStop : jumpdestOk code (0x20 : U256).toNat = true := by decide +kernel

/-- The `Unsubscription(t, subscriber)` log, the jump to the shared stop and the `JUMPDEST`
(pc `0x31f6` to `0x21`, 1509 gas). -/
theorem logStop {s : Frame.State} {Wf : World} {m : Memory} {Gr : Nat}
    (hc : ctx.code = code) (notStatic : ctx.isStatic = false)
    (h : Sh Wf s (logStack v) m Gr 0) (gas : 1509 ≤ Gr) :
    Reach ⟨0x31f6, ctx, s⟩ fun r => r.pc = 0x21 ∧ r.context = ctx ∧
      Sh Wf r.state [0xad0b27fb] m Gr 1509 := by
  refine Sh.log_paid (topics := [0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150,
      v.t, v.subWord]) (S := [0x20, 0xad0b27fb]) (count := 3) (cost := 1500) (pc := 0x31f6) h hc
    (nextAt_trie (by decide +kernel)) notStatic rfl
    logPaid (by decide) (by omega) 1500 rfl
    fun s1 h1 => ?_
  refine h1.jump hc (pc := 0x31f7) (jumpAt_trie (by decide +kernel)) jdStop (by omega) 0x20 1508
    (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.jumpdest hc (pc := 0x20) (jumpAt_trie (by decide +kernel)) (by omega) 1509 rfl
    fun s3 h3 => ?_
  exact Reach.here ⟨rfl, rfl, h3⟩

/-- **From the notification to the stop.** Whatever the subscriber does, provided its frame
returns at all, the position manager resumes, ignores the result, logs, and reaches the `STOP`
at `0x21`. -/
theorem notify_toStop {s : Frame.State} {W2 : World} {m1 : Memory} {Gr : Nat}
    (R : Req ctx v) (notStatic : ctx.isStatic = false) (size1 : m1.size = 192)
    (h : Sh W2 s (callStack v) (tm8 m1 v) Gr 0)
    (depth : ctx.depthLeft ≠ 0) (returns : ∀ a, SubscriberReturns a)
    (gas : 157000 ≤ Gr) :
    ReachAny ⟨0x326a, ctx, s⟩ fun r => r.pc = 0x21 ∧ r.context = ctx ∧
      ∃ Wf m G' c', Sh Wf r.state [0xad0b27fb] m G' c' := by
  have hc := R.code
  have fork := R.fork
  obtain ⟨access, grant, bounded, capped, fits, spawn⟩ :=
    notify_step hc fork h size1 depth (by omega)
  obtain ⟨x, hx⟩ : ∃ x, Frame.ChildResult (notifyChild ctx s v m1 grant access) x := by
    cases he : enter (notifyChild ctx s v m1 grant access) with
    | done res => exact ⟨res, .done he⟩
    | run cr => exact ⟨_, .ran he⟩
  obtain ⟨res, hres⟩ := returns _ _ _ _ _ x spawn rfl (forks_gas _ fork).2 hx
  cases hf : res.failed
  · obtain ⟨resumed, Wf, returned, hr⟩ := notify_success (grant := grant) (access := access)
      fork size1 h hf
    refine reach_spawn spawn hx hres returned (Reach.any ?_)
    refine notifyOk_walk R size1 hr (by omega) fun s1 h1 => ?_
    exact (logStop hc notStatic (h1.regas (G' := Gr - (grant + access) + res.gasLeft - 197)
      (c' := 0) (by omega) (by omega)) (by omega)).mono fun r ⟨a, b, c⟩ => ⟨a, b, _, _, _, _, c⟩
  · obtain ⟨resumed, returned, hr⟩ := notify_failure (grant := grant) (access := access)
      fork size1 h hf
    refine reach_spawn spawn hx hres returned (Reach.any ?_)
    refine notifyFail_walk R hr (by omega) fun s1 h1 => ?_
    exact (logStop hc notStatic (h1.regas (G' := Gr - (grant + access) + res.gasLeft - 36)
      (c' := 0) (by omega) (by omega)) (by omega)).mono fun r ⟨a, b, c⟩ => ⟨a, b, _, _, _, _, c⟩

/-! ### The whole run -/

/-- **`unsubscribe(t)` runs to its `STOP`.** A fresh frame of the deployed position manager (the
call data `unsubscribe(t)`, a covered fork, not static, depth left), whose caller is the token's
owner, its approved address or an operator of its owner, while the PoolManager is locked and the
token has a subscriber, with at least `230000` gas: the frame clears the subscriber flag in
`positionInfo[t]` and the subscriber's address in `_subscriber[t]` (the world `world2`), calls
the subscriber's `notifyUnsubscribe(t)` with at most `150000` gas if it has code, ignores how
that call ends, logs `Unsubscription`, and stops with empty output. The one premise about the
subscriber is that a frame at its address ends in a result rather than a fault of the model; its
code may be a delegation designator (EIP-7702), whose delegate's code then runs. -/
theorem unsubscribe_run {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (A : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (Re : Reads1 (world1 W ctx v) ctx v) (notStatic : ctx.isStatic = false)
    (hcd : ctx.calldata.length = 36) (hsel : SelectorIs ctx.calldata)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (returns : ∀ a, SubscriberReturns a)
    (h : Sh W s [] Memory.empty G 0) (gas : 230000 ≤ G) (width : G < 2 ^ 256) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) := by
  have hc := R.code
  have walk : ReachAny ⟨0, ctx, s⟩ fun r => r.pc = 0x21 ∧ r.context = ctx := by
    refine (toApproved R Rd F A hcd hsel installed depth lock h (by omega) width).any.trans ?_
    rintro ⟨pc, context, s1⟩ ⟨hpc, hctx, m1, Gr, size1, free1, lo, up, h1⟩
    change pc = 0x1c70 at hpc
    change context = ctx at hctx
    subst pc context
    refine (toCodeCheck R Rd F Re notStatic size1 h1 (by omega)).transAny ?_
    rintro ⟨pc, context, s2⟩ ⟨hpc, hctx, Gq, lo2, up2, h2⟩
    change pc = 0x31ce at hpc
    change context = ctx at hctx
    subst pc context
    refine ReachAny.of_reach ?_
    refine toNotify R size1 free1 h2 (by omega) (by omega) ?_ ?_
    · intro s3 Gr3 lo3 _ _ h3
      refine Reach.here ?_
      exact (notify_toStop R notStatic size1 h3 depth returns (by omega)).mono
        fun _ hr => ⟨hr.1, hr.2.1⟩
    · intro s3 Gr3 lo3 _ _ h3
      refine Reach.here (Reach.any ?_)
      exact (logStop hc notStatic h3 (by omega)).mono fun _ hr => ⟨hr.1, hr.2.1⟩
  obtain ⟨⟨pc, actual, out⟩, ⟨path⟩, atStop, sameContext⟩ := walk
  change pc = 0x21 at atStop
  change actual = ctx at sameContext
  subst pc actual
  have decoded : HaltOp.At ctx.code 0x21 .stop := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have halted : step ⟨0x21, ctx, out⟩ = .ok (.exit (.finished [] out)) := by
    rw [step_of_halt (r := ⟨0x21, ctx, out⟩) decoded]; rfl
  exact ⟨out, ⟨Frame.Run.append path (.halt halted)⟩⟩

/-- **The notification is made.** Under the same premises, when the subscriber has code, the run
reaches the `CALL` at `0x326a` in the world `world2` (both writes done) and that step opens the
subscriber's `notifyUnsubscribe` frame with at most `150000` gas. -/
theorem unsubscribe_notifies {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (A : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (Re : Reads1 (world1 W ctx v) ctx v) (notStatic : ctx.isStatic = false)
    (hcd : ctx.calldata.length = 36) (hsel : SelectorIs ctx.calldata)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (present : ((world2 W ctx v).state.get v.subWord.toAddress).code.size.toU256 ≠ 0)
    (h : Sh W s [] Memory.empty G 0) (gas : 230000 ≤ G) (width : G < 2 ^ 256) :
    ReachAny ⟨0, ctx, s⟩ fun r => r.pc = 0x326a ∧ r.context = ctx ∧
      r.state.world = world2 W ctx v ∧ ∃ m1 access grant, grant ≤ 150000 ∧
        step r = .ok (.spawn (notifyChild ctx r.state v m1 grant access)
          ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩ 0x326b) := by
  have hc := R.code
  refine (toApproved R Rd F A hcd hsel installed depth lock h (by omega) width).any.trans ?_
  rintro ⟨pc, context, s1⟩ ⟨hpc, hctx, m1, Gr, size1, free1, lo, up, h1⟩
  change pc = 0x1c70 at hpc
  change context = ctx at hctx
  subst pc context
  refine (toCodeCheck R Rd F Re notStatic size1 h1 (by omega)).transAny ?_
  rintro ⟨pc, context, s2⟩ ⟨hpc, hctx, Gq, lo2, up2, h2⟩
  change pc = 0x31ce at hpc
  change context = ctx at hctx
  subst pc context
  refine Reach.any ?_
  refine toNotify R size1 free1 h2 (by omega) (by omega) ?_ ?_
  · intro s3 Gr3 lo3 _ _ h3
    obtain ⟨access, grant, _, capped, _, spawn⟩ :=
      notify_step hc R.fork h3 size1 depth (by omega)
    exact Reach.here ⟨rfl, rfl, h3.world, m1, access, grant, capped, spawn⟩
  · intro _ _ _ _ absent _
    exact absurd absent present

end Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

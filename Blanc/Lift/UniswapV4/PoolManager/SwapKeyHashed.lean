import Blanc.Lift.SpineHashes
import Blanc.Lift.UniswapV4.PoolManager.KeyWidth
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-!
# Value identity for `swap`: the key's id preimage is hashed before any call or finish

A `swap` frame of the PoolManager hashes its key (`PoolId.toId`, `keccak256(key, 0xa0)` in `c236`)
before its first call and before it finishes. This module walks the frame's prefix, from the
dispatcher `c0` through `c236`'s decode (`c133`), allocation (`c151`), hook-data decode
(`c134`), lock check and delegate-call guard (`c135`), up to that `KECCAK256`, in the hashed-prefix
CPS kit of `Blanc/Lift/SpineHashes.lean`, under the obligation `NodeOb.hashedBefore` of the
calldata key's statement preimage `(V4.calldataKey cd 0).idPre`. Every branch that leaves the
prefix reverts through a quiet tree (`quietEntries`, decided by the kernel), and the internal
callees are quiet entries whose return facts come from their existing `SpineSeg` specifications.

* `swap_frame_hashedBefore`: on a stopping `swap` frame of the lifted code, every call node and
  every finish node of the spine comes after a node that hashed `(V4.calldataKey cd 0).idPre`.
* `managerFrame_swapKey_hashed`: in the interface's form, for a finished manager frame selecting
  `swap`, every call or finish node `m` of its spine has `(frameKey F).idPre ∈ segPreN F m`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-! ### Quiet entries of the certificate -/

/-- The entries whose trees store nothing, call nothing, hash nothing and halt only by `REVERT`,
closed under calls and jumps (the greatest such set). -/
def quietEntries : List Nat :=
  [44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68,
   69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 115, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 137, 138, 140, 142, 143, 144, 145, 147, 151,
   153, 158, 160, 161, 162, 164, 165, 166, 169, 171, 172, 173, 174, 176, 177, 178, 179, 180, 181,
   182, 183, 184, 185, 187, 191, 192, 194, 195, 198, 200, 201, 204, 205, 206]

def quietMask : List Bool := maskOfList cert.prog.length quietEntries

theorem entriesQuietH_ok : entriesQuietH cert.prog quietMask = true := by
  decide +kernel

/-! ### Stepping -/

theorem cpsH_calldataload_w {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {x : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldataload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = calldataWord ctx.calldata x.toNat :: rest →
      nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN :=
  cpsH_calldataload hs hctx hst hmem k

/-- Steps one straight-line instruction (and `SLOAD`, `TLOAD`, `KECCAK256`) in the hashed-prefix
kit, with context variables `hs`, `hc`, `hst`, `hm`. -/
syntax "step_h" : tactic

open Lean in
macro_rules
  | `(tactic| step_h) => do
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
      | (apply cpsH_keccak256 $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_caller $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldatasize $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_callvalue $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldatacopy $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_sload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cpsH_tload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm))

/-- Repeats `step_h` until a branch, call, jump, store or exit. -/
macro "step_h_all" : tactic => `(tactic| repeat step_h)

/-- Like `step_h`, but stops at `MSTORE`. -/
syntax "step_h_nom" : tactic

open Lean in
macro_rules
  | `(tactic| step_h_nom) => do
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
      | (apply cpsH_mload $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_unary (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_pop $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_dest $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_binary_shift (by decide) rfl $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldataload_w $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_caller $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldatasize $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_callvalue $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm))

/-- Repeats `step_h_nom` until `MSTORE` or a control-flow boundary. -/
macro "step_h_nom_all" : tactic => `(tactic| repeat step_h_nom)

/-- An internal call of a quiet entry that preserves memory and returns nothing. -/
theorem cpsH_callNext_noMem_0 {nd : Frame.Run.Node} {kIdx frameLen : Nat} {g : SFunc}
    {f : SFunc} {endN : Option Frame.Run.Node} {O : NodeOb}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {d : U256} {rest post : List U256} {mem : Memory}
    (hg : cert.prog[kIdx]? = some g)
    (hsh : entryShapeOk kIdx frameLen 0 = true)
    (hq : quietMask.getD kIdx false = true)
    (hnw : noMemWriteOnRetMask.getD kIdx false = true)
    (hdrop : rest.drop frameLen = post)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = post → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  refine cpsH_callNext (Qk := fun nx mid => mid.start.state.memory.ByteEq nx.start.state.memory)
    entriesQuietH_ok hq hs hctx hst hmem
    (fun nx g' mid hg' hs' _ _ _ => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs')
    (fun nx mid e he _ _ hm1 hstk hmctx hqk hs2 => by
      obtain ⟨hflen, hrets⟩ := entryShape_of_ok hsh he
      obtain ⟨S1, hS1len, hS1eq⟩ := hstk
      rw [hrets, List.length_eq_zero_iff] at hS1len
      subst hS1len
      rw [List.nil_append, hflen, hdrop] at hS1eq
      exact k mid hs2 hmctx hS1eq (Memory.byteEq_trans hqk hm1))

/-! ### The dispatcher, generic in the obligation -/

theorem c0_swap_dispatchH {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hsel : calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hk : ∀ (nd' : Frame.Run.Node) (sel : U256) (rest : List U256) (m : Memory),
      SFunc.RunSpine cert nd' t_04ff_c236 none → nd'.start.context = ctx →
      nd'.start.state.stack = sel :: rest → nd'.start.state.memory.ByteEq m →
      m.wordAt 0x40 = Nat.toU256 0xa0 → SpineSegH O (fun _ _ => False) H nd' none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  dsimp only [t_0000_c0] at hs
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m0 hs hc hst hm hm0 => ?_
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hm0
  have hm0_40 : m0.wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [Memory.wordAt_eq_of_byteEq hm0, Memory.wordAt_write_self]; decide
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0012_c0] at hs
  step_h_all
  rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl]
    at hst
  rw [hsel] at hst
  norm_stack hst
  refine cpsH_branch hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ hw _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0023_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_002f_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_003a_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0045_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0050_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_005b_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0066_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0071_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_007c_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0087_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0092_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_009d_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00a8_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00b3_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00be_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00c9_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00d4_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00df_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00ea_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00f5_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0100_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_010b_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0116_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0121_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_012c_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0137_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0142_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_014d_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0158_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0163_c0] at hs; step_h_all
  refine cpsH_branchTo hs hc hst hm (fun _ hw _ _ _ _ => absurd hw (by decide)) ?_
  intro nx g _ hg hs hc hst hm
  rw [show cert.prog[236]? = some t_04ff_c236 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact hk _ _ _ _ hs hc hst hm hm0_40


/-! ### `c236`: the prefix up to the pool id's `KECCAK256` -/

/-- The 160 bytes `c236` hashes are the statement preimage of the calldata key, when `c133`'s
width checks passed. -/
theorem idPre_of_words {cd : Bytes}
    (h0 : calldataWord cd 0x04 &&& Nat.toU256 (2 ^ 160 - 1) = calldataWord cd 0x04)
    (h1 : calldataWord cd 0x24 &&& Nat.toU256 (2 ^ 160 - 1) = calldataWord cd 0x24)
    (h2 : calldataWord cd 0x44 &&& Nat.toU256 0xffffff = calldataWord cd 0x44)
    (h3 : U256.signextend 2 (calldataWord cd 0x64) = calldataWord cd 0x64)
    (h4 : calldataWord cd 0x84 &&& Nat.toU256 (2 ^ 160 - 1) = calldataWord cd 0x84) :
    (calldataWord cd 0x04).toBytes ++ (calldataWord cd 0x24).toBytes ++
        (calldataWord cd 0x44).toBytes ++ (calldataWord cd 0x64).toBytes ++
        (calldataWord cd 0x84).toBytes = (V4.calldataKey cd 0).idPre := by
  have hm : Nat.toU256 (2 ^ 160 - 1) = mask160 := by decide
  rw [hm] at h0 h1 h4
  let K : PoolKey := ⟨(calldataWord cd 0x04).toAddress, (calldataWord cd 0x24).toAddress,
    calldataWord cd 0x44, calldataWord cd 0x64, (calldataWord cd 0x84).toAddress⟩
  have a0 := u256_toAddress_of_and_mask160 h0.symm
  have a1 := u256_toAddress_of_and_mask160 h1.symm
  have a4 := u256_toAddress_of_and_mask160 h4.symm
  have hcall : SwapCall cd K := ⟨a0.symm, a1.symm, rfl, rfl, a4.symm⟩
  have hw : K.InWidth := inWidth_of_words h2 h3
  have henc : K.encode160 = (calldataWord cd 0x04).toBytes ++ (calldataWord cd 0x24).toBytes ++
      (calldataWord cd 0x44).toBytes ++ (calldataWord cd 0x64).toBytes ++
      (calldataWord cd 0x84).toBytes := by
    simp only [K, PoolKey.encode160, a0, a1, a4]
  rw [← henc, calldataKey_eq_toV4 hcall, ← encode160_ofV4, ofV4_toV4 hw]

/-- **`c236` hashes the calldata key and lands on `swapTail`** (`t_0609_c236` after `keccak256`) with
that preimage in the hashed prefix `H'`. -/
theorem c236_to_swapTail {O : NodeOb} {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_04ff_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hk : ∀ nx H' w1 w2 w3 w4 w5 w6 rest',
      SFunc.RunSpine cert nx (.next (.plain (.swap 2)) (.next (.plain (.dup 3))
        (.next (.push [] (by decide)) (.next (.plain .mstore) (.next (.push [0x06] (by decide))
        (.next (.push [0x20] (by decide)) (.next (.plain .mstore) (.next (.push [0x40] (by decide))
        (.next (.push [] (by decide)) (.next (.plain .keccak256) (.next (.plain (.swap 0))
        (.next (.push [0x06, 0x23] (by decide)) (.next (.plain (.dup 2))
        (.next (.push [0x35, 0x76] (by decide)) (.callNext 136 t_0623_c236))))))))))))))) none →
      nx.start.context = ctx →
      nx.start.state.stack =
        keccakBytes (V4.calldataKey ctx.calldata 0).idPre :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: rest' →
      (V4.calldataKey ctx.calldata 0).idPre ∈ H' →
      SpineSegH O (fun _ _ => False) H' nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  dsimp only [t_04ff_c236] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_0505_c236] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_0530_c236] at hs
      step_h_all
      refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
        (fun nx' g' mid hg' hs' hc' hst' hm' => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
          obtain ⟨rfl⟩ := Option.some.inj hg'
          exact (c133_spec (P := fun _ => True) hs' hc' hst' hm' (by rw [hfmp]; decide)).2 _ rfl)
        fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
      obtain ⟨hst133, hm133, _, _, hw0, hw1, hw2, hw3, hw4⟩ := hq
      rw [hfmp] at hst133 hm133
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hf1⟩ := c133_words hm133
      clear hm133
      have hs := hs2
      have hc := hmctx
      have hst := hst133
      have hm := Memory.byteEq_refl mid.start.state.memory
      dsimp only [t_0538_c236] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_0563_c236] at hs
        step_h_all
        rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl, hf1] at hst
        norm_stack hst
        refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
          (fun nx' g' mid hg' hs' hc' hst' hm' => by
            rw [show cert.prog[151]? = some t_2df6_c151 from rfl] at hg'
            obtain ⟨rfl⟩ := Option.some.inj hg'
            exact (c151_spec (P := fun _ => True) hs' hc' hst' hm').2 _ rfl)
          fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' => ?_
        obtain ⟨hst151, hm151, _, _⟩ := hq2
        have hs := hs2'
        have hc := hmctx2
        have hst := hst151
        have hm := hm151
        dsimp only [t_056f_c236] at hs
        step_h_all
        clear hst151 hm151
        apply cpsH_branch hs hc hst hm
        · intro nx _ hs hc hst hm
          dsimp only [t_057c_c236] at hs
          step_h_all
          apply cpsH_branch hs hc hst hm
          · intro nx _ hs hc hst hm
            dsimp only [t_05a9_c236] at hs
            step_h_all
            apply cpsH_branch hs hc hst hm
            · intro nx _ hs hc hst hm
              dsimp only [t_05c3_c236] at hs
              step_h_all
              refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
                (fun nx' g' mid hg' hs' hc' hst' hm' => by
                  rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg'
                  obtain ⟨rfl⟩ := Option.some.inj hg'
                  exact (c134_spec (P := fun _ => True) hs' hc' hst' hm').2 _ rfl)
                fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 => ?_
              obtain ⟨hst134, hm134, _⟩ := hq3
              have hs := hs3
              have hc := hmctx3
              have hst := hst134
              have hm := hm134
              dsimp only [t_05d0_c236] at hs
              step_h_all
              apply cpsH_branch hs hc hst hm
              rotate_left
              · intro nx _ hs _ _ _
                exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
              · intro nx _ hs hc hst hm
                dsimp only [t_05fb_c236] at hs
                step_h_all
                refine cpsH_callNext_noMem_0 (frameLen := 1) rfl (by decide +kernel)
                  (by decide +kernel) (by decide +kernel) rfl
                  hs hc hst hm fun nx hs hc hst hm => ?_
                dsimp only [t_0602_c236] at hs
                step_h_all
                apply cpsH_branch hs hc hst hm
                · intro nx _ hs hc hst hm
                  dsimp only [t_0609_c236] at hs
                  apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
                  apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
                  apply cpsH_keccak256 hs hc hst hm; intro nx hs hc hst hm
                  have hpre :
                      ((((((mid.start.state.memory.write 64 (Nat.toU256 320 + Nat.toU256 96).toBytes).write
                          (Nat.toU256 320).toNat
                          (calldataWord ctx.calldata (Bytes.toU256 [164]).toNat).toBytes).write
                          (Nat.toU256 320 + Bytes.toU256 [32]).toNat
                          (calldataWord ctx.calldata (Bytes.toU256 [196]).toNat).toBytes).write
                          (Nat.toU256 320 + Bytes.toU256 [64]).toNat
                          (calldataWord ctx.calldata (Bytes.toU256 [228]).toNat).toBytes).read
                          (Nat.toU256 160).toNat (Bytes.toU256 [160]).toNat).1 =
                        (V4.calldataKey ctx.calldata 0).idPre) := by
                    clear * - hk0 hk1 hk2 hk3 hk4 hw0 hw1 hw2 hw3 hw4
                    have h160 : (Nat.toU256 160).toNat = 0xa0 := by decide
                    have h320 : (Nat.toU256 320).toNat = 0x140 := by decide
                    have h352 : (Nat.toU256 320 + Bytes.toU256 [32]).toNat = 0x160 := by decide
                    have h384 : (Nat.toU256 320 + Bytes.toU256 [64]).toNat = 0x180 := by decide
                    rw [h160, show (Bytes.toU256 [160]).toNat = 0xa0 from rfl, h320, h352, h384]
                    rw [Memory.read_eq_of_agreeOn
                      (Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ 0x180 _ (by omega))
                        (Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ 0x160 _ (by omega))
                          (Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ 0x140 _ (by omega))
                            (Memory.agreeOn_write_of_lt _ _ _ 64 _ (by rw [U256.length_toBytes]; omega))))),
                      Memory.read_five_words_eq _ 0xa0 hk0 hk1 hk2 hk3 hk4]
                    exact idPre_of_words hw0 hw1 hw2 hw3 hw4
                  rw [hpre] at hst ⊢
                  norm_stack hst
                  exact hk nx (H ++ [(V4.calldataKey ctx.calldata 0).idPre]) _ _ _ _ _ _ _ hs hc hst
                    (List.mem_append_right _ (List.mem_singleton_self _))
                · intro nx _ hs _ _ _
                  exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
            · intro nx _ hs _ _ _
              exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
          · intro nx _ hs _ _ _
            exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
        · intro nx _ hs _ _ _
          exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
      · intro nx _ hs _ _ _
        exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
    · intro nx _ hs _ _ _
      exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  · intro nx _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)

/-- **`c236` hashes the calldata key before any call or finish** (for any obligation that holds
outright once the key's preimage is hashed). -/
theorem c236_hashed {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_04ff_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0) :
    SpineSegH (NodeOb.hashedBefore (V4.calldataKey ctx.calldata 0).idPre) (fun _ _ => False) H
      nd none :=
  c236_to_swapTail hs hc hst hm hfmp fun _ _ _ _ _ _ _ _ _ _ _ _ hmem =>
    SpineSegH.hashedBefore_of_mem hmem


/-! ### The selector bridge -/

private theorem toU256_replicate_zero_append (k : Nat) (xs : Bytes) :
    Bytes.toU256 (List.replicate k 0 ++ xs) = Bytes.toU256 xs := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, Bytes.toU256_zero_cons, ih]

private theorem digit_of_toBytes {x : U256} {bs : Bytes} (h : x.toBytes = bs) {i : Nat} (hi : i < 32) :
    (bs.getD i 0).toNat = (x.toNat >>> (248 - 8 * i)) % 256 := by
  subst h
  rw [U256.toNat_getD_toBytes]
  simp only [hi, ↓reduceIte]

/-- **The dispatcher's selector word**: a calldata whose statement selector is `n` has `n` as the
top four bytes of its first word. -/
theorem calldataWord_shr_of_selector {cd : Bytes} {n : Nat}
    (h : Blanc.Chain.calldataSelector cd = n) (hn : n < 2 ^ 32) :
    calldataWord cd 0 >>> 0xe0 = Nat.toU256 n := by
  let b := cd.sliceD 0 32 0
  let l4 := (cd ++ List.replicate 4 0).take 4
  have hbl : b.length = 32 := List.takeD_length _ _ _
  have hl4 : l4.length = 4 := by
    simp only [l4, List.length_take, List.length_append, List.length_replicate]
    omega
  have hx : (calldataWord cd 0).toBytes = b := Bytes.toBytes_toU256 b hbl
  have hy : (Bytes.toU256 l4).toBytes = List.replicate 28 0 ++ l4 := by
    rw [← toU256_replicate_zero_append 28 l4]
    exact Bytes.toBytes_toU256 _ (by simp only [List.length_append, List.length_replicate, hl4])
  have hyn : (Bytes.toU256 l4).toNat = n := h
  have hb_i : ∀ i, i < 4 → b.getD i 0 = l4.getD i 0 := by
    intro i hi
    have hib : i < b.length := by omega
    rw [List.getD_eq_getElem _ _ hib]
    simp only [b, List.sliceD, List.drop_zero]
    rw [Jaune.Keccak.FIPS.takeD_getElem']
    have h4 : l4.getD i 0 = cd.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hl4]; exact hi)]
      simp only [l4]
      rw [List.getElem_take, List.getElem_append]
      split
      · rename_i hlt; rw [List.getD_eq_getElem _ _ hlt]
      · rename_i hge; rw [List.getElem_replicate, List.getD_eq_default _ _ (by omega)]
    exact h4.symm
  have hy_i : ∀ i, i < 4 → (l4.getD i 0).toNat = ((Bytes.toU256 l4).toNat >>> (24 - 8 * i)) % 256 := by
    intro i hi
    have := digit_of_toBytes hy (i := 28 + i) (by omega)
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega),
      List.length_replicate, show 28 + i - 28 = i by omega,
      show 248 - 8 * (28 + i) = 24 - 8 * i by omega] at this
    exact this
  have hx_i : ∀ i, i < 4 →
      (b.getD i 0).toNat = ((calldataWord cd 0).toNat >>> 224 >>> (24 - 8 * i)) % 256 := by
    intro i hi
    rw [digit_of_toBytes hx (by omega), ← Nat.shiftRight_add,
      show 224 + (24 - 8 * i) = 248 - 8 * i by omega]
  have hq : (calldataWord cd 0).toNat >>> 224 < 2 ^ 32 := by
    have := U256.toNat_lt (calldataWord cd 0)
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [← Nat.pow_add]; exact this)
  have e0 := (hx_i 0 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 0 (by omega))).trans
    (hy_i 0 (by omega)))
  have e1 := (hx_i 1 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 1 (by omega))).trans
    (hy_i 1 (by omega)))
  have e2 := (hx_i 2 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 2 (by omega))).trans
    (hy_i 2 (by omega)))
  have e3 := (hx_i 3 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 3 (by omega))).trans
    (hy_i 3 (by omega)))
  rw [hyn] at e0 e1 e2 e3
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt (by omega)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.sub_zero, Nat.mul_one,
    Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.div_one] at e0 e1 e2 e3 hq ⊢
  omega

/-- `swap`'s statement selector. -/
theorem selSwap_eq : V4.selSwap = 0xf3cd914c := by
  decide +kernel

/-! ### Exported: the key is hashed before any call or finish -/

/-- **On a stopping `swap` frame of the lifted code, every call node and every finish node of the
spine comes after a node that hashed the calldata key's statement preimage**
`(V4.calldataKey cd 0).idPre` (`PoolId.toId` at the head of `swap`). -/
theorem swap_frame_hashedBefore {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (NodeOb.hashedBefore (V4.calldataKey r.context.calldata 0).idPre) []
      ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact (c0_swap_dispatchH hsp rfl hst0 (Memory.byteEq_refl _) hsel
    (fun _ _ _ _ hs hc hst hm hfmp => c236_hashed hs hc hst hm hfmp)).spineHist

/-- A node of a spine node's own spine is a node of the frame's spine. -/
theorem mem_spine_trans {F a x : Frame.Run.Node} (ha : a ∈ Frame.Run.spine F.run)
    (hx : x ∈ Frame.Run.spine a.run) : x ∈ Frame.Run.spine F.run := by
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
  rw [Blanc.Chain.spine_drop F.run j a (by rw [List.getElem?_eq_getElem hj, hja])] at hx
  exact List.mem_of_mem_drop hx

/-- **The interface's form**: on a finished manager frame selecting `swap`, every call or finish
node `m` of its spine has the calldata key's preimage among what the frame hashed up to `m`. -/
theorem managerFrame_swapKey_hashed {F m : Frame.Run.Node} (hF : V4.Proof.ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hm : m ∈ Frame.Run.spine F.run) (hcf : (IsCallNode m || IsFinishNode m) = true) :
    (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN F m := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  have hsel' := calldataWord_shr_of_selector (hsel.trans selSwap_eq) (by decide)
  have hh := swap_frame_hashedBefore (hF.code.trans code_eq_managerCode.symm) hF.entered.pc
    (show Stops (.finished o s) from trivial)
    hF.entered.stack hsel' t
  obtain ⟨j, hj, hp⟩ := hh.hashed_before_callOrFinish hm hcf
  have hjl : j < (Frame.Run.spine t).length := (List.getElem?_eq_some_iff.mp hj).1
  have hlen := Blanc.Chain.spine_drop_length t hj
  unfold V4.Proof.segPreN V4.Proof.segNodes
  change _ ∈ ((Frame.Run.spine t).take ((Frame.Run.spine t).length -
    (Frame.Run.spine m.run).length + 1)).filterMap _
  rw [hlen, show (Frame.Run.spine t).length - ((Frame.Run.spine t).length - j) + 1 = j + 1 by omega,
    List.take_add_one, List.filterMap_append]
  exact List.mem_append_left _ hp

/-- The before-callback is a node of the frame's spine. -/
theorem beforeCall_mem {F c : Frame.Run.Node} {sel : Nat} (h : V4.Proof.beforeCall F sel = some c) :
    c ∈ Frame.Run.spine F.run := by
  unfold V4.Proof.beforeCall at h
  split at h
  · next c' hf =>
    split at h
    · split at h
      · obtain ⟨rfl⟩ := Option.some.inj h
        exact List.mem_of_find?_eq_some hf
      · cases h
    · cases h
  · cases h

/-- **An update segment's start is a node of the frame's spine.** -/
theorem isUpdateStart_mem {F n : Frame.Run.Node} {sel : Nat} {prev : Option Frame.Run.Node}
    (h : V4.Proof.IsUpdateStart F sel prev n) : n ∈ Frame.Run.spine F.run := by
  unfold V4.Proof.IsUpdateStart at h
  split at h
  · next c hb =>
    have hc := beforeCall_mem hb
    by_cases hr : IsRanCall c = true
    · simp only [hr, ↓reduceIte] at h
      refine mem_spine_trans hc ?_
      rw [spine_of_parentNext_some h.2]
      exact List.mem_cons_of_mem _ (spine_self_mem n)
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      rw [h.2]; exact hc
  · rw [h.2]; exact spine_self_mem F

/-- **`SwapKeyHashedStatement`'s conclusion**, from the finished manager frame selecting `swap`
and the update segment `n … m` (the static-call and size antecedents are not needed). -/
theorem managerFrame_swapKey_hashed_seg {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hst : V4.Proof.IsUpdateStart F V4.selBeforeSwap prev n) (hend : V4.Proof.SegEndN n m) :
    (V4.Proof.frameKey F).idPre ∈ V4.Proof.segPreN F m :=
  managerFrame_swapKey_hashed hF hfin hsel (mem_spine_trans (isUpdateStart_mem hst) hend.1) hend.2.1

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.SwapWorldKit

/-!
# Slice 3 (`swap`): the bitmap search `nextInitializedTickWithinOneWord` on the bytes

The swap loop's body (`c89`, from pc `0x4ae1`) runs `TickBitmap.nextInitializedTickWithinOneWord`
inlined: it compresses the tick (`SDIV`, `SMOD`, `SLT`), reads one bitmap word, masks it, and finds
the most significant set bit (a call of `c176`, searching at or below) or the least significant one
(an inlined de Bruijn lookup, searching above), and joins at `c91` (pc `0x4bc9`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation

variable [origin : SpineOrigin]

/-! ### Stepping combinators that also carry the world

The CPS combinators of `ModifyLiquidityHelpers` thread the context, the stack and memory. Up to the
bitmap's `SLOAD` the search also needs the world, so that the loaded word is the stored one. -/

section CpsWorld

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory} {W : Jaune.World}

theorem cpsW_push {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_push hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_dup {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', hw'⟩ := step_dup hv' hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_swap {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_swap hst hy hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_pop {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_pop hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_unary {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_unary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_binary {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_binary_shift {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hne : op ≠ .sstore)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary_shift hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_mload {i : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [Memory.wordAt_eq_of_byteEq hmem i.toNat] at hst'
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' (Memory.byteEq_trans hmem' hmem) (hw'.trans hw))

theorem cpsW_mstore {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans (Memory.byteEq_write_congr hmem i.toNat x.toBytes j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn (k _ hs' hc' hst' hmw (hw'.trans hw))

theorem cpsW_mstore_opaque {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (mem' : Memory), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem' →
      nx.start.state.world = W → mem'.ByteEq (mem.write i.toNat x.toBytes) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN :=
  cpsW_mstore hs hctx hst hmem hw fun nx hs' hc' hst' hm' hw' =>
    k nx (mem.write i.toNat x.toBytes) hs' hc' hst' hm' hw' (fun _ => rfl)

theorem cpsW_keccak256 {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .keccak256) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = i :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_keccak256 hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [Memory.read_eq_of_byteEq hmem i.toNat sz.toNat] at hst'
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' (Memory.byteEq_trans hmem' hmem) (hw'.trans hw))

/-- `SLOAD` reads the word stored at the key in the world carried so far. -/
theorem cpsW_sload {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (Jaune.State.get W.state ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hw, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsW_dest
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx) {st : List U256}
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hs1 : _ := (Burn.stack_eq hb).trans hst
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (Burn.memory_eq hb)).trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (k _ hs' hc' hs1 hm1 ((Burn.world_eq hb).trans hw))

theorem cpsW_branch {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

end CpsWorld

syntax "step_cpsw" : tactic

open Lean in
macro_rules
  | `(tactic| step_cpsw) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    let mo := mkIdent `mo
    let hmo := mkIdent `hmo
    `(tactic|
      first
      | (apply cpsW_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_mstore_opaque $hs $hc $hst $hm $hw; intro $nx $mo $hs $hc $hst $hm $hw $hmo)
      | (apply cpsW_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_keccak256 $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_sload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

syntax "step_cpsw_nom" : tactic

open Lean in
macro_rules
  | `(tactic| step_cpsw_nom) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    let mo := mkIdent `mo
    let hmo := mkIdent `hmo
    `(tactic|
      first
      | (apply cpsW_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_keccak256 $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_sload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

/-- Repeats `step_cpsw_nom` until an `MSTORE` or a control-flow boundary. -/
macro "step_cpsw_nom_all" : tactic => `(tactic| repeat step_cpsw_nom)

/-- Repeats `step_cpsw` until a branch, call, jump or exit. -/
macro "step_cpsw_all" : tactic => `(tactic| repeat step_cpsw)

/-! ### The bitmap search on the bytes -/

/-- The pool's tick bitmap as `Blanc/CL` reads it: word position `w` ↦ the word stored at
`self.tickBitmap[int16(w)]` of the pool whose state starts at slot `pSlot`. -/
def bitmapAt (W : Jaune.World) (a : Address) (pSlot : U256) (w : Int) : Nat :=
  ((Jaune.State.get W.state a).storage.get (tickBitmapSlot pSlot (wordOfInt w))).toNat

/-- The constant word `MIN_TICK` (`-887272`) the loop keeps on the stack. -/
abbrev minTickW : U256 := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 242, 118, 24]

/-- The constant word `2 ^ 128 - 1` the loop keeps on the stack. -/
abbrev q128W : U256 := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

/-- The `address` mask `2 ^ 160 - 1`. -/
abbrev mask160W : U256 := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

/-- **The bitmap search `TickBitmap.nextInitializedTickWithinOneWord` on the bytes.**

From pc `0x4ae1` (the swap loop's body, after the `while` test of `c190`), with the loop frame
`[s0, …, s11]` (`s11` the `SwapResult` pointer, `s9` the `StepComputations` pointer, `s2` the
`SwapParams` pointer, `s10` the pool's base slot, `s8 = 0` exactly when searching at or below), the
run reaches `c91` (pc `0x4bc9`) with the returned tick and the initialised flag on top of the stack,
equal to `Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord` of the pool's bitmap in the world, the
tick `int24(result.tick)` and the spacing `int24(params.tickSpacing)`: both directions, a set bit
found or the word's last tick in that direction (a word boundary at an uninitialised tick). The
only memory written below `0x40` is the scratch; above it, only `step.sqrtPriceStartX96`. -/
theorem bitmapSearch_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 tw sw : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4ae1_c89 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hp11 : s11.toNat + 32 < 2 ^ 256) (hp2 : s2.toNat + 32 < 2 ^ 256)
    (hd11 : s9.toNat + 32 ≤ s11.toNat + 32 ∨ s11.toNat + 32 + 32 ≤ s9.toNat)
    (hd2 : s9.toNat + 32 ≤ s2.toNat + 32 ∨ s2.toNat + 32 + 32 ≤ s9.toNat)
    (htw : mem.wordAt (s11.toNat + 32) = tw) (hsw : mem.wordAt (s2.toNat + 32) = sw)
    (hsp : 0 < Blanc.CL.wrapI 24 sw.toNat)
    (k : ∀ nx (initW tickW : U256) (mem' : Memory), SFunc.RunSpine cert nx t_4bc9_c91 endN →
      nx.start.context = ctx →
      nx.start.state.stack = initW :: tickW :: minTickW :: s9 :: Bytes.toU256 [96] ::
        Bytes.toU256 [1] :: Bytes.toU256 [64] :: q128W :: s11 :: s5 :: s8 ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq mem' → nx.start.state.world = W →
      (∀ j, 0x40 ≤ j → mem'.byteAt j =
        (mem.write s9.toNat (U256.and (mem.wordAt s11.toNat) mask160W).toBytes).byteAt j) →
      tickW.toInt = (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord (bitmapAt W ctx.recipient s10)
        (Blanc.CL.wrapI 24 tw.toNat) (Blanc.CL.wrapI 24 sw.toNat) (decide (s8 = 0))).1 →
      (initW ≠ 0 ↔ (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord (bitmapAt W ctx.recipient s10)
        (Blanc.CL.wrapI 24 tw.toNat) (Blanc.CL.wrapI 24 sw.toNat) (decide (s8 = 0))).2 = true) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4ae1_c89] at hs
  step_cpsw_nom_all
  refine cpsW_mstore_opaque hs hc hst hm hw fun nx m1 hs hc hst hm hw hm1 => ?_
  step_cpsw_nom_all
  have h32 : Bytes.toU256 [32] = Nat.toU256 32 := by decide
  have htw' : m1.wordAt (s11 + Bytes.toU256 [32]).toNat = tw := by
    rw [h32, U256.toNat_add_toU256_of_lt hp11, Memory.wordAt_eq_of_byteEq hm1,
      Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; exact hd11), htw]
  have hsw' : m1.wordAt (s2 + Bytes.toU256 [32]).toNat = sw := by
    rw [h32, U256.toNat_add_toU256_of_lt hp2, Memory.wordAt_eq_of_byteEq hm1,
      Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; exact hd2), hsw]
  rw [htw', hsw'] at hst
  norm_stack hst
  -- the tick, the spacing and the compressed tick
  have hT' : (U256.signextend (Bytes.toU256 [2]) tw).toInt = Blanc.CL.wrapI 24 tw.toNat :=
    toInt_sx2_eq_wrapI tw
  have hS' : (U256.signextend (Bytes.toU256 [2]) sw).toInt = Blanc.CL.wrapI 24 sw.toNat :=
    toInt_sx2_eq_wrapI sw
  have htb := Blanc.CL.wrapI_inI (n := 24) (by decide) (tw.toNat : Int)
  have hsb := Blanc.CL.wrapI_inI (n := 24) (by decide) (sw.toNat : Int)
  unfold Blanc.CL.InI at htb hsb
  norm_num only at htb hsb
  generalize Blanc.CL.wrapI 24 tw.toNat = t at hT' htb k
  generalize Blanc.CL.wrapI 24 sw.toNat = sp at hS' hsb hsp k
  generalize hbm : bitmapAt W ctx.recipient s10 = bm at k
  generalize hT : U256.signextend (Bytes.toU256 [2]) tw = T at hst hT'
  generalize hS : U256.signextend (Bytes.toU256 [2]) sw = S at hst hS'
  obtain ⟨hCc, hcb1, hcb2⟩ := toInt_compress (T := T) (S := S) (by rw [hT']; norm_num only; omega)
    (by rw [hT']; norm_num only; omega) (by rw [hS']; exact hsp) (by rw [hS']; norm_num only; omega)
  rw [hT', hS'] at hCc hcb1 hcb2
  generalize hC : T.sdiv S - (T.smod S).sltCheck (Bytes.toU256 []) = C at hst hCc
  rw [← hCc] at hcb1 hcb2
  have hCb : (C.toInt).bmod (2 ^ 24) = C.toInt := bmod_eq_self (k := 24) (by decide) (by norm_num only; omega)
    (by norm_num only; omega)
  have h5 : Bytes.toU256 [5] = 5 := by decide
  apply cpsW_branch hs hc hst hm hw
  · -- searching at or below (`s8 = 0`)
    intro nx hz hs hc hst hm hw
    have hs8 : s8 = 0 := by
      rw [eqCheck_zero_left] at hz
      by_contra h
      have : s8.eqCheck 0 = 0 := by unfold U256.eqCheck; rw [if_neg h]
      rw [if_pos this] at hz
      exact absurd hz (by decide)
    rw [decide_eq_true hs8] at k
    dsimp only [t_4b22_c89] at hs
    step_cpsw_nom_all
    refine cpsW_mstore_opaque hs hc hst hm hw fun nx m2 hs hc hst hm hw hm2 => ?_
    step_cpsw_nom_all
    refine cpsW_mstore_opaque hs hc hst hm hw fun nx m3 hs hc hst hm hw hm3 => ?_
    step_cpsw_nom_all
    norm_stack hst
    have hwp := eq_wordOfInt ((toInt_wordPos C).trans (by rw [hCb, hCc]))
    rw [keccak_scratch hm2 hm3, h5, ← tickBitmapSlot, hwp] at hst
    have hV : ((Jaune.State.get W.state ctx.recipient).storage.get
        (tickBitmapSlot s10 (wordOfInt (Blanc.CL.TickBitmap.compress t sp >>> 8)))).toNat =
        bm (Blanc.CL.TickBitmap.compress t sp >>> 8) := by rw [← hbm]; rfl
    generalize (Jaune.State.get W.state ctx.recipient).storage.get
        (tickBitmapSlot s10 (wordOfInt (Blanc.CL.TickBitmap.compress t sp >>> 8))) = V at hst hV
    apply cpsW_branch hs hc hst hm hw
    · intro nx hM0 hs hc hst hm hw
      have hMne := (flag_eq_zero _).mp hM0
      dsimp only [t_4bac_c89] at hs
      step_cpsw_all
      refine cpsW_callNext (by decide +kernel) hs hc hst hm hw
        (fun nx' g' endK hg' hs' hc' hst' hm' => by
          rw [show cert.prog[176]? = some t_5bdb_c176 from rfl] at hg'
          obtain ⟨rfl⟩ := Option.some.inj hg'
          exact c176_spec hs' hc' hst' hm' hMne)
        fun nx' mid _ _ _ _ _ _ hmctx hq hmw hs2 => ?_
      obtain ⟨r, hr, hst176, hm176⟩ := hq
      have hs := hs2
      have hc := hmctx
      have hst := hst176
      have hm := hm176
      have hw := hmw
      dsimp only [t_4bb7_c89] at hs
      iterate 13 step_cpsw
      dsimp only [t_4bc7_c90] at hs
      iterate 2 step_cpsw
      norm_stack hst
      obtain ⟨e1, e2⟩ := lte_found bm hCc hS' hV hMne hr
      refine k nx _ _ _ hs hc hst hm hw (scratch_agree hm1 hm2 hm3) e1 ?_
      rw [e2, iszero_iszero, if_neg hMne]
      exact ⟨fun _ => rfl, fun _ => by decide⟩
    · intro nx hM0 hs hc hst hm hw
      have hMz := (flag_ne_zero _).mp hM0
      dsimp only [t_5263_c89] at hs
      step_cpsw_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[90]? = some t_4bc7_c90 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_4bc7_c90] at hs
      iterate 2 step_cpsw
      norm_stack hst
      obtain ⟨e1, e2⟩ := lte_empty bm hCc hS' hV hMz
      refine k nx _ _ _ hs hc hst hm hw (scratch_agree hm1 hm2 hm3) e1 ?_
      rw [e2, iszero_iszero, if_pos hMz]
      exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
  · -- searching above (`s8 ≠ 0`)
    intro nx hnz hs hc hst hm hw
    have hs8 : s8 ≠ 0 := by
      intro h
      apply hnz
      rw [h]
      decide
    rw [decide_eq_false hs8] at k
    have hc1 : -2 ^ 23 ≤ Blanc.CL.TickBitmap.compress t sp := hCc ▸ hcb1
    have hc2 : Blanc.CL.TickBitmap.compress t sp < 2 ^ 23 := hCc ▸ hcb2
    obtain ⟨-, -, -, e4⟩ := gt_prefix hCc hc1 hc2
    dsimp only [t_5275_c89] at hs
    step_cpsw_nom_all
    refine cpsW_mstore_opaque hs hc hst hm hw fun nx m2 hs hc hst hm hw hm2 => ?_
    step_cpsw_nom_all
    refine cpsW_mstore_opaque hs hc hst hm hw fun nx m3 hs hc hst hm hw hm3 => ?_
    step_cpsw_nom_all
    norm_stack hst
    have hwp := eq_wordOfInt ((toInt_wordPos (C + Bytes.toU256 [1])).trans (by rw [e4]))
    rw [keccak_scratch hm2 hm3, h5, ← tickBitmapSlot, hwp] at hst
    have hV : ((Jaune.State.get W.state ctx.recipient).storage.get
        (tickBitmapSlot s10 (wordOfInt (Blanc.CL.wrapI 24 (Blanc.CL.TickBitmap.compress t sp + 1) >>> 8)))).toNat =
        bm (Blanc.CL.wrapI 24 (Blanc.CL.TickBitmap.compress t sp + 1) >>> 8) := by rw [← hbm]; rfl
    generalize (Jaune.State.get W.state ctx.recipient).storage.get
        (tickBitmapSlot s10 (wordOfInt (Blanc.CL.wrapI 24 (Blanc.CL.TickBitmap.compress t sp + 1) >>> 8))) = V
      at hst hV
    apply cpsW_branch hs hc hst hm hw
    · intro nx hM0 hs hc hst hm hw
      have hMne := (flag_eq_zero _).mp hM0
      dsimp only [t_52d5_c89] at hs
      step_cpsw_all
      apply cpsW_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_52dd_c89] at hs
        step_cpsw_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[91]? = some t_4bc9_c91 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        rw [← ffsR.eq_1, ← ffsBytes.eq_1] at hst
        norm_stack hst
        obtain ⟨e1, e2⟩ := gt_found bm hCc hc1 hc2 hS' hV hMne
        refine k nx _ _ _ hs hc hst hm hw (scratch_agree hm1 hm2 hm3) e1 ?_
        rw [e2, iszero_iszero, if_neg hMne]
        exact ⟨fun _ => rfl, fun _ => by decide⟩
      · intro nx hz _ _ _ _ _
        exact absurd hz (by unfold U256.eqCheck; rw [if_neg hMne]; decide)
    · intro nx hM0 hs hc hst hm hw
      have hMz := (flag_ne_zero _).mp hM0
      dsimp only [t_53c1_c89] at hs
      step_cpsw_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[113]? = some t_53bb_c113 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_53bb_c113] at hs
      step_cpsw_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[91]? = some t_4bc9_c91 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      norm_stack hst
      obtain ⟨e1, e2⟩ := gt_empty bm hCc hc1 hc2 hS' hV hMz
      refine k nx _ _ _ hs hc hst hm hw (scratch_agree hm1 hm2 hm3) e1 ?_
      rw [e2, iszero_iszero, if_pos hMz]
      exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩

end Blanc.Lift.UniswapV4.PoolManager

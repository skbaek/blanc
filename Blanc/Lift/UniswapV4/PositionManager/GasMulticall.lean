import Blanc.Lift.GasDelegate
import Blanc.Lift.BytesWindow
import Blanc.Lift.UniswapV4.PositionManager.GasMulticallBlocksA
import Blanc.Lift.UniswapV4.PositionManager.GasMulticallBlocksB
import Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

/-!
# The position manager's `multicall(bytes[])` for a two-call bundle

The deployed position manager's `multicall(bytes[] data)` runs each element of `data` as a
`DELEGATECALL` of its own code (`address(this).delegatecall(data[i])`) and returns the list of the
replies. This file walks it for the two-element bundle whose first element is 36 bytes long and
whose second is 676 bytes long (the shapes of `unsubscribe(t)` and of a withdrawal's
`modifyLiquidities(unlockData, deadline)`), when both calls succeed with empty replies:

* `bundleCalldata a b`: the call data (the selector `0xac9650d8`, the ABI head of the two-element
  `bytes[]`, and the elements `a` and `b`, each padded to a word); `bundle_req` reads `MReq` from
  it, `bundle_first` and `bundle_second` read the elements back out of it.
* `bundle_toFirst`: from the frame's start to the first `DELEGATECALL` (pc `0x1be1`, 1700 gas).
* `bundle_dcStep`: the `DELEGATECALL` at `0x1be1` opens `bundleChild`: the frame's own code (the
  code at its own address) run in the frame's context on the element's bytes, which the loop
  copied to `0xe0` (`mc7_input`, `mc10_input`).
* `bundle_dcResume`: a successful child resumes the loop with its world, its unused gas and its
  reply.
* `bundle_toSecond`: an empty reply takes the loop from the first call to the second (pc
  `0x1be1` again, 688 gas).
* `bundle_toReturn`: an empty reply takes the loop from the second call to the `RETURN`, which
  ends the frame with `bundleResults` (the ABI encoding of two empty `bytes`), in the second
  child's world, having spent 911 gas since the call.

The straight-line stretches are the generated blocks of `GasMulticallBlocksA.lean` and
`GasMulticallBlocksB.lean`; the memory they leave is `GasMulticallKit.lean`'s.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasMulticall

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)
open Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe (extends_of_inside)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-! ### Byte windows (contract-neutral) -/

/-- A window inside the first of two lists reads the first alone (`Blanc.Lift.bytes_window_left`). -/
theorem bytes_window_left {A B : Bytes} {m n : Nat} (h : m + n ≤ A.length) (d : UInt8) :
    (A ++ B).sliceD m n d = A.sliceD m n d :=
  Blanc.Lift.bytes_window_left h d

/-- A window past the first of two lists reads the second. -/
theorem bytes_window_skip (A B : Bytes) (m n : Nat) (d : UInt8) :
    (A ++ B).sliceD (A.length + m) n d = B.sliceD m n d := by
  unfold List.sliceD
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]

/-- The whole of a list, read as a window, is the list. -/
theorem bytes_window_all (A : Bytes) (d : UInt8) : A.sliceD 0 A.length d = A := by
  unfold List.sliceD
  rw [List.drop_zero, List.takeD_eq_take d (Nat.le_refl _), List.take_length]

/-! ### The bundle's call data -/

/-- The bundle's first 164 bytes: `multicall`'s selector, the offset `0x20` of `data`, its length
`2`, the offsets `0x40` and `0xa0` of the two elements, and the first element's length `0x24`. -/
def bundleHead : Bytes :=
  [0xac, 0x96, 0x50, 0xd8] ++ (0x20 : U256).toBytes ++ (0x2 : U256).toBytes ++
    (0x40 : U256).toBytes ++ (0xa0 : U256).toBytes ++ (0x24 : U256).toBytes

theorem bundleHead_length : bundleHead.length = 164 := by decide +kernel

/-- Twenty-eight zero bytes: what pads a 36-byte or a 676-byte element to a word. -/
def pad28 : Bytes := List.replicate 28 0

/-- **The call data of `multicall([a, b])`** for a 36-byte `a` and a 676-byte `b`: the head, `a`
padded to 64 bytes, `b`'s length word `0x2a4`, and `b` padded to 704 bytes (964 bytes). -/
def bundleCalldata (a b : Bytes) : Bytes :=
  bundleHead ++ (a ++ (pad28 ++ ((0x2a4 : U256).toBytes ++ (b ++ pad28))))

theorem bundle_length {a b : Bytes} (ha : a.length = 36) (hb : b.length = 676) :
    (bundleCalldata a b).length = 964 := by
  simp only [bundleCalldata, List.length_append, bundleHead_length, ha, hb, pad28,
    List.length_replicate, U256.length_toBytes]

/-- A word of the bundle's head. -/
theorem bundle_headWord (a b : Bytes) {m : Nat} (h : m + 32 ≤ 164) :
    (bundleCalldata a b).sliceD m 32 0 = bundleHead.sliceD m 32 0 :=
  bytes_window_left (by rw [bundleHead_length]; exact h) 0

/-- The first element read back out of the bundle. -/
theorem bundle_first {a b : Bytes} (ha : a.length = 36) :
    (bundleCalldata a b).sliceD (U256.toNat 0xa4) (U256.toNat 0x24) 0 = a := by
  rw [show U256.toNat 0xa4 = bundleHead.length + 0 by rw [bundleHead_length]; decide +kernel,
    bundleCalldata, bytes_window_skip,
    show U256.toNat 0x24 = a.length by rw [ha]; decide +kernel,
    bytes_window_left (Nat.le_of_eq (Nat.zero_add _)), bytes_window_all]

/-- The second element read back out of the bundle. -/
theorem bundle_second {a b : Bytes} (ha : a.length = 36) (hb : b.length = 676) :
    (bundleCalldata a b).sliceD (U256.toNat 0x104) (U256.toNat 0x2a4) 0 = b := by
  have hw : ((0x2a4 : U256).toBytes).length = 32 := U256.length_toBytes _
  rw [show U256.toNat 0x104 = bundleHead.length + (a.length + (pad28.length +
      (((0x2a4 : U256).toBytes).length + 0))) by
        rw [bundleHead_length, ha, hw]; decide +kernel,
    bundleCalldata, bytes_window_skip, bytes_window_skip, bytes_window_skip, bytes_window_skip,
    show U256.toNat 0x2a4 = b.length by rw [hb]; decide +kernel,
    bytes_window_left (Nat.le_of_eq (Nat.zero_add _)), bytes_window_all]

/-- The second element's length word. -/
theorem bundle_secondLength {a b : Bytes} (ha : a.length = 36) :
    Bytes.toU256 ((bundleCalldata a b).sliceD (U256.toNat 0xe4) 32 0) = 0x2a4 := by
  have hw : ((0x2a4 : U256).toBytes).length = 32 := U256.length_toBytes _
  rw [show U256.toNat 0xe4 = bundleHead.length + (a.length + (pad28.length + 0)) by
        rw [bundleHead_length, ha]; decide +kernel,
    bundleCalldata, bytes_window_skip, bytes_window_skip, bytes_window_skip,
    bytes_window_left (by rw [hw])]
  decide +kernel

/-- **The bundle's call data is what the walk reads**: a frame of the position manager's code,
under a covered fork, as the position manager, entered with `bundleCalldata a b` for a 36-byte
`a` and a 676-byte `b`, meets `MReq`. -/
theorem bundle_req {a b : Bytes} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (self : ctx.recipient.toU256 = 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e)
    (ha : a.length = 36) (hb : b.length = 676) (hcd : ctx.calldata = bundleCalldata a b) :
    MReq ctx where
  code := hc
  fork := hf
  sizeWord := by rw [hcd, bundle_length ha hb]; decide +kernel
  selfWord := self
  w0 := by rw [hcd, bundle_headWord a b (by decide)]; decide +kernel
  w4 := by rw [hcd, bundle_headWord a b (by decide)]; decide +kernel
  w24 := by rw [hcd, bundle_headWord a b (by decide)]; decide +kernel
  w44 := by rw [hcd, bundle_headWord a b (by decide)]; decide +kernel
  w64 := by rw [hcd, bundle_headWord a b (by decide)]; decide +kernel
  w84 := by rw [hcd, bundle_headWord a b (by decide)]; decide +kernel
  we4 := by rw [hcd]; exact bundle_secondLength ha

/-! ### The two calls -/

/-- The bytes at `0xe0` the first call sends are the call data's first element. -/
theorem mc7_input (cd : Bytes) :
    Array.sliceD (mc7 cd).data (0xe0 : U256).toNat (0x24 : U256).toNat 0 =
      cd.sliceD (U256.toNat 0xa4) (U256.toNat 0x24) 0 := by
  rw [← read_fst]
  unfold mc7
  rw [read_write_ne _ _ _ _ _ (Or.inr (by decide +kernel))]
  have h := Memory.read_write_exact mc5 (U256.toNat 0xe0)
    (cd.sliceD (U256.toNat 0xa4) (U256.toNat 0x24) 0)
  rw [sliceD_length] at h
  exact h

/-- The bytes at `0xe0` the second call sends are the call data's second element. -/
theorem mc10_input (cd : Bytes) :
    Array.sliceD (mc10 cd).data (0xe0 : U256).toNat (0x2a4 : U256).toNat 0 =
      cd.sliceD (U256.toNat 0x104) (U256.toNat 0x2a4) 0 := by
  rw [← read_fst]
  unfold mc10
  rw [read_write_ne _ _ _ _ _ (Or.inr (by decide +kernel))]
  have h := Memory.read_write_exact (mc8 cd) (U256.toNat 0xe0)
    (cd.sliceD (U256.toNat 0x104) (U256.toNat 0x2a4) 0)
  rw [sliceD_length] at h
  exact h

/-- **The child a `DELEGATECALL` of the loop opens**: the code at the position manager's address
run in the frame's own context (its caller, recipient and value), moving no value, on the `inS`
bytes at `0xe0` of `m`, with `grant` gas; the caller's checkpoint (`callCheckpoint`, the stack
`S` under the call's operands) has paid `grant` and the access `access`. -/
def bundleChild (ctx : CallContext) (W : World) (s : Frame.State) (S : List U256) (inS : U256)
    (m : Memory) (grant access : Nat) : Frame :=
  ⟨callMessage ctx grant ctx.value ctx.caller ctx.recipient posmWord.toAddress false false
      (Array.sliceD m.data (0xe0 : U256).toNat inS.toNat 0) (W.state.get posmWord.toAddress).code
      false,
    callCheckpoint s posmWord.toAddress S (grant + access)
      [((0xe0 : U256).toNat, inS.toNat), ((0 : U256).toNat, (0 : U256).toNat)]⟩

section ChildFields

variable {ctx : CallContext} {W : World} {s : Frame.State} {S : List U256} {inS : U256}
  {m : Memory} {grant access : Nat}

/-! The fields of `bundleChild`, read off with its arguments abstract (so that no comparison
ever evaluates a concrete memory). -/

theorem bundleChild_kind : (bundleChild ctx W s S inS m grant access).message.kind = .call := rfl
theorem bundleChild_transfersValue :
    (bundleChild ctx W s S inS m grant access).message.transfersValue = false := rfl
theorem bundleChild_codeAddress :
    (bundleChild ctx W s S inS m grant access).message.codeAddress = some posmWord.toAddress := rfl
theorem bundleChild_gas : (bundleChild ctx W s S inS m grant access).message.gas = grant := rfl
theorem bundleChild_world :
    (bundleChild ctx W s S inS m grant access).checkpoint.world = s.world := rfl
theorem bundleChild_caller :
    (bundleChild ctx W s S inS m grant access).message.context.caller = ctx.caller := rfl
theorem bundleChild_recipient :
    (bundleChild ctx W s S inS m grant access).message.context.recipient = ctx.recipient := rfl
theorem bundleChild_value :
    (bundleChild ctx W s S inS m grant access).message.context.value = ctx.value := rfl
theorem bundleChild_code : (bundleChild ctx W s S inS m grant access).message.context.code =
    (W.state.get posmWord.toAddress).code := rfl
theorem bundleChild_calldata :
    (bundleChild ctx W s S inS m grant access).message.context.calldata =
      Array.sliceD m.data (0xe0 : U256).toNat inS.toNat 0 := rfl
theorem bundleChild_static :
    (bundleChild ctx W s S inS m grant access).message.context.isStatic = ctx.isStatic := rfl
theorem bundleChild_depth :
    (bundleChild ctx W s S inS m grant access).message.context.depthLeft = ctx.depthLeft - 1 :=
  rfl
theorem bundleChild_block :
    (bundleChild ctx W s S inS m grant access).message.context.block = ctx.block := rfl

end ChildFields

/-- **The `DELEGATECALL` at `0x1be1`.** At an `Sh` whose stack holds the `GAS` word, the
position manager's address, the input window `0xe0`, `inS` and an empty output window, inside
the memory, with the position manager's code not a delegation designator, depth left and
`c + 2600 ≤ G < 2^256`: the step opens `bundleChild` with `except64th (G − c − access)` gas for an
access price `access ≤ 2600`. -/
theorem bundle_dcStep {s : Frame.State} {S : List U256} {inS : U256} {m : Memory} {G c : Nat}
    (R : MReq ctx)
    (h : Sh W s ((G - c).toU256 :: posmWord :: 0xe0 :: inS :: 0 :: 0 :: S) m G c)
    (inside : memorySizeAfterAccesses m.size
      [((0xe0 : U256).toNat, inS.toNat), ((0 : U256).toNat, (0 : U256).toNat)] = m.size)
    (hnd : getDelegatedCodeAddress (W.state.get posmWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0) (hg : c + 2600 ≤ G) (hG : G < 2 ^ 256) :
    ∃ access, access ≤ 2600 ∧ step ⟨0x1be1, ctx, s⟩ = .ok (.spawn
      (bundleChild ctx W s S inS m (except64th (G - c - access)) access)
      ⟨.call (0 : U256).toNat (0 : U256).toNat, false⟩ 0x1be2) := by
  obtain ⟨access, bounded, spawned⟩ := Sh.delegatecall_step (pc := 0x1be1) h R.code
    (nextAt_trie (by decide +kernel)) R.fork hnd depth (by rw [inside, Nat.sub_self]) hg hG
  exact ⟨access, bounded, spawned⟩

/-- **A successful child resumes the loop** with its world, a `1` on the stack under-laid by `S`,
the memory of the call, the gas left at the call less what it paid plus the child's unused gas,
and the child's reply as the return data. -/
theorem bundle_dcResume {s : Frame.State} {S X : List U256} {inS : U256} {m : Memory}
    {G c grant access : Nat} {output : Bytes} {g : Nat} {meter : StateGasMeter} {Wr : World}
    {sub : Substate} {trail : Trail} (R : MReq ctx) (h : Sh W s X m G c)
    (inside : memorySizeAfterAccesses m.size
      [((0xe0 : U256).toNat, inS.toNat), ((0 : U256).toNat, (0 : U256).toNat)] = m.size)
    (room : S.length < 1024) :
    ∃ resumed, resumeCaller ctx.block.rules (bundleChild ctx W s S inS m grant access)
      ⟨.call (0 : U256).toNat (0 : U256).toNat, false⟩
        (.ok (.success output g meter Wr sub trail)) = .ok resumed ∧
      Sh Wr resumed (1 :: S) m (G - c - (grant + access) + g) 0 ∧
      resumed.machine.returnData = output := by
  obtain ⟨resumed, restarted, after, reply⟩ :=
    resumeCallSuccessNoCopy (child := bundleChild ctx W s S inS m grant access) (W := Wr)
      (offset := (0 : U256).toNat) (output := output) (returnedGas := g) (meter := meter)
      (sub := sub) (trail := trail) R.fork rfl room
  refine ⟨resumed, restarted, ?_, reply⟩
  have savedMemory : (bundleChild ctx W s S inS m grant access).checkpoint.memory = m := by
    change s.machine.memory.extends _ = m
    rw [h.memory]
    exact extends_of_inside inside
  have savedGas : (bundleChild ctx W s S inS m grant access).checkpoint.gasLeft =
      G - c - (grant + access) := by
    change s.machine.gasLeft - (grant + access) = _
    rw [h.gas]
  rw [savedMemory, savedGas] at after
  exact after

theorem jd2466 : jumpdestOk code (0x2466 : U256).toNat = true := by decide +kernel

/-- **From a call's empty reply to the loop's next round** (pc `0x1be2` to `0x2468`, 17 gas):
`PUSH2 0x1be9`, `PUSH2 0x2466`, `JUMP`, `JUMPDEST`, `RETURNDATASIZE` (which pushes the empty
reply's `0`). -/
theorem bundle_afterReply {s : Frame.State} {S : List U256} {m : Memory} {G : Nat} {Wr : World}
    (R : MReq ctx) (h : Sh Wr s (1 :: S) m G 0) (reply : s.machine.returnData = [])
    (room : S.length + 4 < 1024) (hg : 17 ≤ G)
    (k : ∀ s', Sh Wr s' (0 :: 0x1be9 :: 1 :: S) m G 17 → Reach ⟨0x2468, ctx, s'⟩ P) :
    Reach ⟨0x1be2, ctx, s⟩ P := by
  have hc := R.code
  refine replyWordStep (pc := 0x1be2) (nextPc := 0x1be5) (post := 0x1be9 :: 1 :: S) (cost := 3)
    (spent := 3) h reply ?_ (by omega) rfl fun s1 h1 r1 => ?_
  · have adv := Forward.step_push (r := ⟨0x1be2, ctx, s⟩) (bs := [0x1b, 0xe9]) (hb := by decide)
      (dec_push hc (nextAt_trie (pc := 0x1be2) (by decide +kernel))) (by decide)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega)
      (by dsimp only; rw [h.stack]; simp only [List.length_cons]; omega)
    dsimp only at adv
    rw [h.stack] at adv
    exact adv
  refine replyWordStep (pc := 0x1be5) (nextPc := 0x1be8) (post := 0x2466 :: 0x1be9 :: 1 :: S)
    (cost := 3) (spent := 6) h1 r1 ?_ (by omega) rfl fun s2 h2 r2 => ?_
  · have adv := Forward.step_push (r := ⟨0x1be5, ctx, s1⟩) (bs := [0x24, 0x66]) (hb := by decide)
      (dec_push hc (nextAt_trie (pc := 0x1be5) (by decide +kernel))) (by decide)
      (by dsimp only; rw [h1.gas]; unfold Gas.veryLow; omega)
      (by dsimp only; rw [h1.stack]; simp only [List.length_cons]; omega)
    dsimp only at adv
    rw [h1.stack] at adv
    exact adv
  have target : (0x2466 : U256).toNat = 0x2466 := by decide +kernel
  refine replyWordStep (pc := 0x1be8) (nextPc := 0x2466) (post := 0x1be9 :: 1 :: S)
    (cost := 8) (spent := 14) h2 r2 ?_ (by omega) rfl fun s3 h3 r3 => ?_
  · have adv := Forward.step_jump (r := ⟨0x1be8, ctx, s2⟩)
      (dec_jump hc (jumpAt_trie (pc := 0x1be8) (by decide +kernel))) h2.stack (jumpable_of hc jd2466)
      (by dsimp only; rw [h2.gas]; unfold Gas.mid; omega)
    dsimp only at adv
    rw [target] at adv
    exact adv
  refine replyWordStep (pc := 0x2466) (nextPc := 0x2467) (post := 0x1be9 :: 1 :: S)
    (cost := 1) (spent := 15) h3 r3 ?_ (by omega) rfl fun s4 h4 r4 => ?_
  · have adv := Forward.step_jumpdest (r := ⟨0x2466, ctx, s3⟩)
      (dec_jump hc (jumpAt_trie (pc := 0x2466) (by decide +kernel)))
      (by dsimp only; rw [h3.gas]; unfold Gas.jumpdest; omega)
    dsimp only at adv
    rw [h3.stack] at adv
    exact adv
  refine replyWordStep (pc := 0x2467) (nextPc := 0x2468) (post := 0 :: 0x1be9 :: 1 :: S)
    (cost := 2) (spent := 17) h4 r4 ?_ (by omega) rfl fun s5 h5 _ => k s5 h5
  have adv := Forward.step_context (r := ⟨0x2467, ctx, s4⟩) (op := .returndatasize) rfl
    (dec_plain hc (nextAt_trie (pc := 0x2467) (by decide +kernel)))
    (by change 2 ≤ s4.machine.gasLeft; rw [h4.gas]; omega)
    (by change s4.machine.stack.length < 1024; rw [h4.stack]; simp only [List.length_cons]; omega)
  dsimp only at adv
  rw [r4, h4.stack] at adv
  exact adv

/-! ### The walk -/

/-- **From the start to the first call** (1700 gas). -/
theorem bundle_toFirst {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h : Sh W s [] Memory.empty G 0) (hg : 1700 ≤ G) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x1be1 ∧ q.context = ctx ∧
      Sh W q.state ((G - 1700).toU256 :: posmWord :: 0xe0 :: 0x24 :: 0 :: 0 ::
        [0x0, 0x2, 0x44, 0x80, 0xac9650d8]) (mc7 ctx.calldata) G 1700 :=
  wa_walk R h hg fun _ h' => Reach.here ⟨rfl, rfl, h'⟩

/-- **From the first call's empty reply to the second call** (688 gas from the call). -/
theorem bundle_toSecond {s : Frame.State} {G : Nat} {Wr : World} (R : MReq ctx)
    (h : Sh Wr s (1 :: [0x0, 0x2, 0x44, 0x80, 0xac9650d8]) (mc7 ctx.calldata) G 0)
    (reply : s.machine.returnData = []) (hg : 688 ≤ G) :
    Reach ⟨0x1be2, ctx, s⟩ fun q => q.pc = 0x1be1 ∧ q.context = ctx ∧
      Sh Wr q.state ((G - 688).toU256 :: posmWord :: 0xe0 :: 0x2a4 :: 0 :: 0 ::
        [0x1, 0x2, 0x44, 0x80, 0xac9650d8]) (mc10 ctx.calldata) G 688 :=
  bundle_afterReply R h reply (by decide) (by omega) fun _ h1 =>
    wb_walk R h1 hg fun _ h' => Reach.here ⟨rfl, rfl, h'⟩

/-- **The `bytes[]` of two empty replies**, ABI-encoded: the offset `0x20`, the count `2`, the
element offsets `0x40` and `0x60`, and two zero lengths. -/
def bundleResults : Bytes :=
  (0x20 : U256).toBytes ++ (0x2 : U256).toBytes ++ (0x40 : U256).toBytes ++
    (0x60 : U256).toBytes ++ (0x0 : U256).toBytes ++ (0x0 : U256).toBytes

/-- The six words at `0xe0` of the final memory are `bundleResults`. -/
theorem mc19_results (cd : Bytes) :
    ((mc19 cd).read (0xe0 : U256).toNat (0xc0 : U256).toNat).1 = bundleResults := by
  have word : ∀ (i : U256) (n : Nat) (j : U256), i.toNat + 32 = j.toNat →
      ((mc19 cd).read i.toNat (32 + n)).1 =
        ((mc19 cd).wordAt i.toNat).toBytes ++ ((mc19 cd).read j.toNat n).1 := by
    intro i n j e
    rw [Memory.read_append, Memory.read_wordAt_bytes, e]
  rw [show (0xc0 : U256).toNat = 32 + (32 + (32 + (32 + (32 + 32)))) by decide +kernel,
    word 0xe0 _ 0x100 (by decide +kernel), word 0x100 _ 0x120 (by decide +kernel),
    word 0x120 _ 0x140 (by decide +kernel), word 0x140 _ 0x160 (by decide +kernel),
    word 0x160 _ 0x180 (by decide +kernel), Memory.read_wordAt_bytes,
    mc19_we0, mc19_w100, mc19_w120, mc19_w140, mc19_w160, mc19_w180]
  simp only [bundleResults, List.append_assoc]

/-- **A run whose first instruction halts tried no call.** -/
theorem calls_tried_of_haltOp {r : Frame.Running} {l : HaltOp} {e : Except Fault Frame.Exit}
    (h : HaltOp.At r.context.code r.pc l) (t : Frame.Run r (.exit e)) :
    Blanc.Chain.CallView.CallsAre (Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried t)) [] := by
  have hs := step_of_halt h
  cases t with
  | halt _ =>
    unfold Blanc.Chain.CallView.tried
    trivial
  | next hn _ =>
    rw [hs] at hn
    revert hn
    cases HaltOp.step r.context r.state l <;> intro hn <;> cases hn
  | callDone hn _ _ _ =>
    rw [hs] at hn
    revert hn
    cases HaltOp.step r.context r.state l <;> intro hn <;> cases hn
  | callRan hn _ _ _ _ =>
    rw [hs] at hn
    revert hn
    cases HaltOp.step r.context r.state l <;> intro hn <;> cases hn
  | callDoneEnd hn _ _ =>
    rw [hs] at hn
    revert hn
    cases HaltOp.step r.context r.state l <;> intro hn <;> cases hn
  | callRanEnd hn _ _ _ =>
    rw [hs] at hn
    revert hn
    cases HaltOp.step r.context r.state l <;> intro hn <;> cases hn

/-- **From the second call's empty reply to the end**: the loop's last round and the results'
encoding (911 gas from the call), and the `RETURN` at `0x4f6`, which ends the frame with
`bundleResults` in the world it was handed. -/
theorem bundle_toReturn {s : Frame.State} {G : Nat} {Wr : World} (R : MReq ctx)
    (h : Sh Wr s (1 :: [0x1, 0x2, 0x44, 0x80, 0xac9650d8]) (mc10 ctx.calldata) G 0)
    (reply : s.machine.returnData = []) (hg : 911 ≤ G) :
    ∃ out, ∃ run : Frame.Run ⟨0x1be2, ctx, s⟩ (.exit (.ok (.finished bundleResults out))),
      Blanc.Chain.CallView.CallsAre (Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried run)) [] ∧
      out.world = Wr ∧ out.machine.gasLeft = G - 911 := by
  have walk : Reach ⟨0x1be2, ctx, s⟩ fun q => q.pc = 0x4f6 ∧ q.context = ctx ∧
      Sh Wr q.state [0xe0, 0xc0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8] (mc19 ctx.calldata) G 911 :=
    bundle_afterReply R h reply (by decide) (by omega) fun _ h1 =>
      wc_walk R h1 hg fun _ h' => Reach.here ⟨rfl, rfl, h'⟩
  obtain ⟨⟨pc, actual, st⟩, ⟨path⟩, atReturn, sameContext, hf⟩ := walk
  change pc = 0x4f6 at atReturn
  change actual = ctx at sameContext
  subst pc actual
  have decoded : HaltOp.At ctx.code 0x4f6 .return_ := by
    rw [HaltOp.At, R.code, ← getOpT_eq codeTrie]
    rfl
  obtain ⟨out, ⟨tail⟩, world, gas⟩ := Sh.returnBytes hf decoded
    (by rw [mc19_size]; decide) (mc19_results ctx.calldata)
  refine ⟨out, Frame.Run.append path.1 tail, ?_, world, gas⟩
  rw [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append,
    Blanc.Chain.CallView.calls_tried_callFree path.1 path.2, List.nil_append]
  exact calls_tried_of_haltOp decoded tail


end Blanc.Lift.UniswapV4.PositionManager.GasMulticall

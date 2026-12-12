import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeWalk
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalNonce
import Blanc.Lift.CallBoundary

/-! # What one walk of the deployed `permit` and `permitForAll` proves

The predicates the walks (`permitBody`, `permitForAllBody`) establish of every store and every spawn
of a frame of either entry, and the generic steps they use that the shared kits do not have. -/

namespace Blanc.Lift.UniswapV4.PositionManager.PermitWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk

/-- **A spawn of either entry**: a static call, to the `ecrecover` precompile (address `1`) or with
data whose first byte (zero when empty) is that of `isValidSignature(bytes32,bytes)`. -/
def PermitCall (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  s.child.message.context.isStatic = true ∧
    (s.child.message.context.recipient = (1 : U256).toAddress ∨
      s.child.message.context.calldata.headD 0 ∈ ([0x16, 0] : List UInt8))

/-- The frame makes no call from `x` on. -/
def QuietFrom (x : Frame.Run.Node) : Prop :=
  ∀ y ∈ Frame.Run.spine x.run, ∀ s, nodeSpawn y ≠ some s

/-- The `k`-th ABI word of the frame's call data, as `CALLDATALOAD` reads it. -/
def argWord (F : Frame.Run.Node) (k : Nat) : U256 :=
  Bytes.toU256 (F.start.context.calldata.sliceD (4 + 32 * k) 32 0)

/-- **`permit`'s approval store**: the key hashes the call's token id (argument 1) with base `4`;
at a node of the frame at or before the store, the owner word of that token reads nonzero or address
zero has code; and the frame makes no call from the store on. -/
def ApproveWrite (F w : Frame.Run.Node) : Prop :=
  (argWord F 1).toBytes ++ (4 : U256).toBytes ∈ hashed F ∧
    SStoreKey w = keccakTwoWords (argWord F 1) 4 ∧
    (∃ g ∈ Frame.Run.spine F.run, w ∈ Frame.Run.spine g.run ∧
      (loadedOwner F.start.context g.start.state.world (argWord F 1) ≠ 0 ∨
        (g.start.state.world.state.get 0).code.size ≠ 0)) ∧
    QuietFrom w

/-- **`permitForAll`'s operator store**: the key is `isApprovedForAll[owner][operator]` for the
operator (argument 1) and owner (argument 0), which is not zero or else address zero has code in the frame's
world; a cleared flag (argument 2) stores a word whose low byte is zero; and the frame makes no call
from the store on. -/
def OperatorPermitWrite (F w : Frame.Run.Node) : Prop :=
  ∃ op : U256, (argWord F 0).toAddress.toU256 = argWord F 0 ∧
    ((argWord F 0).toAddress ≠ 0 ∨ (F.start.state.world.state.get 0).code.size ≠ 0) ∧
    (argWord F 0).toAddress.toU256.toBytes ++ (5 : U256).toBytes ∈ hashed F ∧
    op.toBytes ++ (keccakTwoWords (argWord F 0).toAddress.toU256 5).toBytes ∈ hashed F ∧
    SStoreKey w = keccakTwoWords op (keccakTwoWords (argWord F 0).toAddress.toU256 5) ∧
    (argWord F 2 = 0 → (SStoreVal w).toNat % 256 = 0) ∧
    QuietFrom w ∧ op = (argWord F 1).toAddress.toU256

/-- Entries of the two walks that neither store nor send a message. -/
def quietMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [6, 29, 116, 118, 127, 128, 140, 153, 155, 157, 158, 166, 169, 172, 173, 202, 208, 221, 222,
      223, 224, 225, 256, 257].contains i

theorem quiet_checked : entriesAheadQuiet cert.prog quietMask = true := by decide +kernel

/-- Entries of the two walks that halt in the frame with neither a store nor a message. -/
def closedMask : List Bool :=
  (List.range cert.prog.length).map fun i => [6, 116, 140, 208, 256, 257].contains i

theorem closed_checked : entriesAheadClosed cert.prog quietMask closedMask = true := by decide +kernel

/-- The quiet entries but the log-and-return tail `202`: none writes the world. -/
def worldMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [6, 29, 116, 118, 127, 128, 140, 153, 155, 157, 158, 166, 169, 172, 173, 208, 221, 222, 223, 224,
      225, 256, 257].contains i

theorem quiet_world : entriesNoWorldWrite cert.prog worldMask = true := by decide +kernel

/-! ### Steps the shared kits do not cover -/

theorem step_timestamp {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .timestamp) s') :
    s'.stack = ctx.block.timestamp :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .timestamp) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_chainid {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .chainid) s') :
    s'.stack = ctx.block.chainId.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .chainid) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

/-- `EXTCODESIZE` pushes the code size of the account its operand names. -/
theorem step_extcodesize_eq {ctx : CallContext} {s s' : Frame.State} {a : U256} {rest : List U256}
    (hs : s.stack = a :: rest) (run : NextOp.Run ctx s (.plain .extcodesize) s') :
    s'.stack = Nat.toU256 (s.world.state.get a.toAddress).code.size :: rest ∧
      s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, -, -, hdone⟩ := ReadRow.step_ok hm
    simp only [ReadTarget.pop, Machine.popToAddress] at hpop
    split at hpop
    · cases hpop
    rename_i x m' hp
    cases hpop
    obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hp
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    have hs1 : s.stack = x :: rest' := hs'
    rw [hs] at hs1
    obtain ⟨rfl, rfl⟩ := List.cons.inj hs1
    refine ⟨?_, ?_, hkeeps.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1]
      rfl
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

section
variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] [cutR : SpineCut R]
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {ctx : CallContext} {mem : Memory} {W : World}

theorem cpsPre_extcodesize_eq {a : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .extcodesize) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 (W.state.get a.toAddress).code.size :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_extcodesize_eq hst hrun
    rw [hw] at hst'
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

end

/-- Masking a word to its low 160 bits keeps its address. -/
theorem maskedAddress (x : U256) :
    (x.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])).toAddress = x.toAddress := by
  have h := ApprovalWalk.stackAddressMask x
  change (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and x = _ at h
  rw [show x.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) =
      (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and x from
      WordBits.U256.and_comm _ _, h, toAddress_toU256]

/-- A straight step (forgetting what a memory store wrote), a read of the call's inputs, or of the
block's time, chain id or the running account's address. -/
syntax "permit_step" : tactic

open Lean in
macro_rules
  | `(tactic| permit_step) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_spine_input
      | (apply cpsPre_contextWord (by decide) (word := fun cx => cx.block.timestamp) step_timestamp $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_contextWord (by decide) (word := fun cx => cx.block.chainId.toU256) step_chainid $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_contextWord (by decide) (word := fun cx => cx.recipient.toU256) step_address $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

/-- `permit_step`, forgetting what a memory store wrote. -/
syntax "permit_forget" : tactic

open Lean in
macro_rules
  | `(tactic| permit_forget) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsPre_mstore_opaque $hs $hc $hst $hm $hw; intro $nx _ $hs $hc $hst $hm $hw _)
      | permit_step)

section
variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- Fix the current node `nd` as a node of `F`: every store ahead of it is ahead of `nd`. -/
theorem Ahead.here {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    (k : nd ∈ Frame.Run.spine F.run → Ahead F (fun x => x ∈ Frame.Run.spine nd.run → S x) C nd e) :
    Ahead F S C nd e := by
  intro loc x hx
  obtain ⟨store, spawn⟩ := k (loc.subset (spine_self_mem nd)) loc x hx
  exact ⟨fun st => store st hx, spawn⟩

/-- Pass an internal helper of `quietMask` whose result is not tracked: it stores nothing, sends
nothing and keeps the world; the caller resumes with the helper's declared number of results above
the helper's frame. What it wrote to memory is forgotten. -/
theorem Ahead.callQuiet {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {W : World} {d : U256}
    {rest : List U256} (found : cert.prog[idx]? = some g) (entry : cert.entries[idx]? = some e)
    (marked : worldMask.getD idx false = true) (quiet : g.aheadQuiet quietMask = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hw : nd.start.state.world = W)
    (k : ∀ mid (out : List U256), out.length = e.rets → SFunc.RunPrefix cert mid f endN →
      mid.start.context = ctx → mid.start.state.stack = out ++ rest.drop e.frame.length →
      mid.start.state.memory.ByteEq mid.start.state.memory → mid.start.state.world = W →
      Ahead F S C mid endN) : Ahead F S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (subrun.ahead_of_quiet quiet_checked quiet (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    have enterCtx := (parentNext_context next).1.trans hc
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans enterCtx
    have midWorld := (subrun.toSpine.world_eq_of_entry quiet_world marked hg).trans (burn.world_eq.trans hw)
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (SFunc.RunPrefix.ahead_of_quiet (endN := some mid) quiet_checked subrun quiet (fun _ h => by
        cases Option.some.inj h
        exact k mid out len cont midCtx stack (fun _ => rfl) midWorld))

/-- Pass a `STATICCALL` as `Ahead.staticcall`, the spawn also known to be static and sent to the
popped target. -/
theorem Ahead.staticcallTo {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix cert nd (.next (.message .staticcall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true →
      s.child.message.context.recipient = target.toAddress →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    obtain ⟨_, static, _, recipient, data, _⟩ := message_step_spawn_eq_of_staticcall hst (hc ▸ hn) actual
    exact atNode s sp static recipient (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.staticcall_run_effects hst step
    exact k nx flag bytes tail ((parentNext_context next).1.trans hc) stack len
      (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))

/-- Pass an `SSTORE`, knowing at the store node that the frame calls nothing from it on. -/
theorem Ahead.storeQuiet {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd (.next (.plain .sstore) f) endN)
    (tail : ∀ nx, SFunc.RunPrefix cert nx f endN → Ahead F (fun _ => True) (fun _ _ => False) nx endN)
    (atNode : IsSStoreNode nd → QuietFrom nd → S nd)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state →
      SFunc.RunPrefix cert nx f endN → Ahead F S C nx endN) : Ahead F S C nd endN := by
  intro loc x hx
  have whole := run
  cases run with
  | cut hop hpn =>
    have q : QuietFrom nd := by
      intro y hy s sp
      rw [spine_of_parentNext_none hpn] at hy
      cases List.mem_singleton.mp hy
      obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
      cases hop.symm.trans hm
    exact Ahead.store whole (fun st => atNode st q) k loc x hx
  | next hop hrun hpn _ hs' =>
    have q : QuietFrom nd := by
      intro y hy s sp
      rw [spine_of_parentNext_some hpn] at hy loc
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
        cases hop.symm.trans hm
      · exact (tail _ hs' ((List.suffix_cons _ _).trans loc) y hy).2 s sp
    exact Ahead.store whole (fun st => atNode st q) k loc x hx

/-- The nonce bitmap update at `0x2a54`: its one store is a `NonceWrite`, and it returns with the
caller's stack below its frame. -/
theorem aheadNonce {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} {owner nonce ret : U256} {rest : List U256}
    (hS : ∀ x, NonceWrite F x → S x)
    (hs : SFunc.RunPrefix cert nd t_2a54_c154 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = owner :: nonce :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      Ahead F S C mid none) : Ahead F S C nd ek := by
  dsimp only [t_2a54_c154] at hs
  iterate 21 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw inner
  show Ahead F S C nx ek
  iterate 9 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw outer
  show Ahead F S C nx ek
  step_spine_all
  try simp only [List.set] at hst
  refine Ahead.store hs (fun _ => hS _ ⟨_, _, inner, outer, ?_⟩) ?_
  · rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [6] = (6 : U256) from rfl]
  intro nx hpn run hs
  obtain ⟨hst, hm'⟩ := step_sstore hst run
  have hc : nx.start.context = ctx := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  obtain ⟨W1, hw⟩ : ∃ W1, nx.start.state.world = W1 := ⟨_, rfl⟩
  show Ahead F S C nx ek
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2a8c_c154] at hs
    refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
    intro mid same hc hst _ _
    exact k mid same hc hst
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- The approval store at `0x2ab5` (`_approve`): its one store writes `getApproved[tok]` for the
token word `tok`, and no call follows it before the frame's end. -/
theorem aheadApprove {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} {a0 a1 a2 ret : U256} {rest : List U256}
    (hS : ∀ x, (a2.toBytes ++ (4 : U256).toBytes ∈ hashed F) → SStoreKey x = keccakTwoWords a2 4 →
      QuietFrom x → S x)
    (hs : SFunc.RunPrefix cert nd t_2ab5_c119 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (after : ∀ mid, ek = some mid → Ahead F (fun _ => True) (fun _ _ => False) mid none)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      Ahead F S C mid none) : Ahead F S C nd ek := by
  dsimp only [t_2ab5_c119] at hs
  iterate 19 step_spine
  try simp only [List.set] at hst
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen
  show Ahead F S C nx ek
  step_spine_all
  try simp only [List.set] at hst
  refine Ahead.storeQuiet hs ?_ (fun _ q => hS _ seen ?_ q) ?_
  · intro nx hs
    exact hs.ahead_of_quiet quiet_checked (by decide +kernel) after
  · rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [4] = (4 : U256) from rfl]
  intro nx hpn run hs
  obtain ⟨hst, hm'⟩ := step_sstore hst run
  have hc : nx.start.context = ctx := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  obtain ⟨W1, hw⟩ : ∃ W1, nx.start.state.world = W1 := ⟨_, rfl⟩
  show Ahead F S C nx ek
  apply cpsPre_jump (R := fun n e => Ahead F S C n e)
    (show cert.prog[202]? = some t_2b03_c202 from rfl) hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_2b03_c202] at hs
  repeat step_spine_input
  clear * - hs hc hst hm hw k
  simp only [List.set] at hst
  refine Blanc.Lift.cpsPre_log (R := fun n e => Ahead F S C n e) (topics := [_, _, _, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
  intro mid same hc hst _ _
  exact k mid same hc hst

/-- The address validator at `0x0295` returns only for a word that is an address; it keeps the
caller's stack below its argument, memory and world. -/
theorem aheadAddressCheck {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {d arg ret : U256} {rest : List U256}
    (run : SFunc.RunPrefix cert nd (.callNext 155 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: arg :: ret :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      arg.toAddress.toU256 = arg → Ahead F S C mid endN) : Ahead F S C nd endN := by
  refine Ahead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) run hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_0295_c155] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_ ?_
  · intro nx same hs hc hst hm hw
    refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
    intro mid eq hc hst hm hw
    subst eq
    refine k mid (cont mid rfl) hc hst hm hw ?_
    rw [← stackAddressMask arg]
    have h := WordBits.U256.sub_eq_zero_iff'.mp same
    exact (WordBits.U256.and_comm _ arg).trans h
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- The `bytes calldata` decoder at `0x02b7` returns two words, the second below `2^64` (the
length), keeping memory and world. -/
theorem aheadDecodeBytes {nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_02b7_c157 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (off len : U256), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = len :: off :: rest → mid.start.state.memory.ByteEq mem →
      mid.start.state.world = W → len.toNat < 2 ^ 64 → Ahead F S C mid none) : Ahead F S C nd ek := by
  dsimp only [t_02b7_c157] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_02c4_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx small hs hc hst hm hw
  dsimp only [t_02d6_c157] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  try simp only [List.set] at hst
  refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  refine k mid _ _ same hc hst hm hw (PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero ?_)
  rw [← small]
  rfl

/-- The `ecrecover` tail of the signature check (`0x2c48`): one static call to address `1`, then
a return only if the recovered signer is nonzero and equals the claimed one. -/
theorem ecdsaTail {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} {a0 a1 a2 a3 a4 a5 a6 claimed ret : U256} {rest : List U256}
    (hn : ctx.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_2c48_c28 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: claimed :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      claimed.toAddress ≠ 0 → Ahead F S PermitCall mid none) : Ahead F S PermitCall nd ek := by
  dsimp only [t_2c48_c28] at hs
  repeat permit_forget
  clear * - hs hc hst hm hw hn k
  try simp only [List.set] at hst
  apply cpsPre_jump (R := fun n e => Ahead F S PermitCall n e)
    (show cert.prog[136]? = some t_2c6e_c136 from rfl) hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_2c6e_c136] at hs
  repeat permit_forget
  apply cpsPre_gas hs hc hst hm hw
  intro nx gas hs hc hst hm hw
  refine Ahead.staticcallTo hn hs hc hst hm ?_ ?_
  · intro s _ static recipient _
    exact ⟨static, Or.inl recipient⟩
  intro nx flag bytes hs hc hst _ hm
  clear * - hs hc hst hm hn k
  obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_2c7d_c136] at hs
  repeat permit_step
  try simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx signer hs hc hst hm hw
  dsimp only [t_2c8f_c136] at hs
  repeat permit_step
  refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx same hs hc hst hm hw
  dsimp only [t_2c9d_c136] at hs
  refine cpsPre_ret (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_
  intro mid hmid hc hst _ _
  refine k mid hmid hc hst ?_
  clear * - signer same
  intro h
  have e := WordBits.U256.sub_eq_zero_iff'.mp same
  rw [ApprovalWalk.stackAddressMask, h, show (0 : Address).toU256 = 0 by decide] at e
  exact U256.eqCheck_eq_zero_iff.mp signer e.symm

/-- The `(bytes32, bytes)` encoder at `0x2495`, called with pointer `p + 4` and a length below
`2^64`, keeps the byte at `p`: every write lands at or above `p + 4`, or wraps far below `p`. -/
theorem aheadEncode {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} {p d o L r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2495_c169 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = (p + Bytes.toU256 [4]) :: d :: o :: L :: r :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hL : L.toNat < 2 ^ 64)
    (k : ∀ mid (e : U256) (M : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = e :: rest → mid.start.state.memory.ByteEq M →
      M.byteAt p.toNat = mem.byteAt p.toNat → mid.start.state.world = W →
      Ahead F S C mid none) : Ahead F S C nd ek := by
  dsimp only [t_2495_c169] at hs
  repeat permit_step
  try simp only [List.set] at hst
  refine Ahead.enterCall (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F S C nx ek'
  dsimp only [t_23c0_c166] at hs
  repeat permit_step
  try simp only [List.set] at hst
  apply cpsPre_calldatacopy hs hc hst hm hw
  intro nx hs hc hst hm hw
  repeat permit_step
  try simp only [List.set] at hst
  refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S C mid ek
  dsimp only [t_0339_c2] at hs
  repeat permit_step
  refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  refine k mid _ _ same hc hst hm ?_ hw
  clear * - hL
  have hp := U256.toNat_lt (x := p)
  have wrap : ∀ (x y : U256), x.toNat < 2 ^ 256 → y.toNat < 2 ^ 65 →
      (x + y).toNat = x.toNat + y.toNat ∨ (x + y).toNat + 2 ^ 256 = x.toNat + y.toNat := by
    intro x y hx hy
    rw [WordBits.toNat_add_lt]
    by_cases h : x.toNat + y.toNat < 2 ^ 256
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have n4 : (Bytes.toU256 [4]).toNat = 4 := rfl
  have n32 : (Bytes.toU256 [32]).toNat = 32 := rfl
  have n64 : (Bytes.toU256 [64]).toNat = 64 := rfl
  have w1 := wrap p (Bytes.toU256 [4]) hp (by omega)
  have w2 := wrap (p + Bytes.toU256 [4]) (Bytes.toU256 [32]) (U256.toNat_lt _) (by omega)
  have w3 := wrap (p + Bytes.toU256 [4]) (Bytes.toU256 [64]) (U256.toNat_lt _) (by omega)
  have w4 := wrap (p + Bytes.toU256 [4] + Bytes.toU256 [64]) (Bytes.toU256 [32]) (U256.toNat_lt _) (by omega)
  have w5 := wrap (p + Bytes.toU256 [4] + Bytes.toU256 [64]) L (U256.toNat_lt _) (by omega)
  have w6 := wrap (p + Bytes.toU256 [4] + Bytes.toU256 [64] + L) (Bytes.toU256 [32]) (U256.toNat_lt _) (by omega)
  have b1 := U256.toNat_lt (x := p + Bytes.toU256 [4])
  have b3 := U256.toNat_lt (x := p + Bytes.toU256 [4] + Bytes.toU256 [64])
  have b5 := U256.toNat_lt (x := p + Bytes.toU256 [4] + Bytes.toU256 [64] + L)
  have slice : (List.sliceD ctx.calldata o.toNat L.toNat 0).length = L.toNat := by
    simp only [List.sliceD, List.takeD_length]
  rw [n4] at w1
  rw [n32] at w2 w4 w6
  rw [n64] at w3
  clear wrap
  have skip : ∀ (m : Memory) (i : Nat) (bs : Bytes) (j : Nat), ¬(i ≤ j ∧ j < i + bs.length) →
      (m.write i bs).byteAt j = m.byteAt j := by
    intro m i bs j h
    rw [Memory.byteAt_write]
    exact ite_eq_right_of_eq_false _ _ (eq_false h)
  generalize (p + Bytes.toU256 [4]).toNat = q1 at *
  generalize (p + Bytes.toU256 [4] + Bytes.toU256 [32]).toNat = q2 at *
  generalize (p + Bytes.toU256 [4] + Bytes.toU256 [64]).toNat = q3 at *
  generalize (p + Bytes.toU256 [4] + Bytes.toU256 [64] + Bytes.toU256 [32]).toNat = q4 at *
  generalize (p + Bytes.toU256 [4] + Bytes.toU256 [64] + L).toNat = q5 at *
  generalize (p + Bytes.toU256 [4] + Bytes.toU256 [64] + L + Bytes.toU256 [32]).toNat = q6 at *
  rw [skip _ _ _ _ (by rw [U256.length_toBytes]; omega), skip _ _ _ _ (by rw [slice]; omega),
    skip _ _ _ _ (by rw [U256.length_toBytes]; omega), skip _ _ _ _ (by rw [U256.length_toBytes]; omega),
    skip _ _ _ _ (by rw [U256.length_toBytes]; omega)]

/-- The magic-value check at `0x2e18` returns to the caller or reverts. -/
theorem magicTail {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} {x0 x1 x2 x3 ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2e18_c29 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      Ahead F S C mid none) : Ahead F S C nd ek := by
  dsimp only [t_2e18_c29] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_2e20_c29] at hs
  refine cpsPre_ret (R := fun n e => Ahead F S C n e) hs hc hst hm hw ?_
  intro mid same hc hst _ _
  exact k mid same hc hst

/-- **Signature check** (`0x2be5`): every call it makes is a `PermitCall`, it stores nothing, and
it returns only if the claimed signer is a nonzero address or address `0` has code: the ERC-1271
route is taken for a signer with code, and does not check the signer is nonzero. -/
theorem aheadVerify {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} {a sigLen b claimed ret : U256} {rest : List U256}
    (hn : ctx.block.rules.stateGas = none) (small : sigLen.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_2be5_c159 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: sigLen :: b :: claimed :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      (claimed.toAddress ≠ 0 ∨ (W.state.get 0).code.size ≠ 0) → Ahead F S PermitCall mid none) :
    Ahead F S PermitCall nd ek := by
  dsimp only [t_2be5_c159] at hs
  step_spine_all
  apply cpsPre_extcodesize_eq hs hc hst hm hw
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
  · intro nx eoa hs hc hst hm hw
    clear * - hs hc hst hm hw hn k
    dsimp only [t_2bed_c159] at hs
    step_spine_all
    refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_2bf5_c159] at hs
      step_spine_all
      try simp only [List.set] at hst
      refine Ahead.callQuiet (show cert.prog[221]? = some t_2b7c_c221 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      clear * - hs hc hst hm hw hn k hlen
      obtain ⟨o1, o2, rfl⟩ : ∃ o1 o2, out = [o1, o2] := by
        match out, hlen with
        | [o1, o2], _ => exact ⟨o1, o2, rfl⟩
      dsimp only [t_2c12_c159] at hs
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      step_spine_all
      try simp only [List.set] at hst
      refine Ahead.callQuiet (show cert.prog[222]? = some t_2bd6_c222 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      obtain ⟨o3, rfl⟩ : ∃ o3, out = [o3] := by
        match out, hlen with
        | [o3], _ => exact ⟨o3, rfl⟩
      dsimp only [t_2c1a_c159] at hs
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      repeat step_spine_input
      try simp only [List.set] at hst
      refine Ahead.callQuiet (show cert.prog[223]? = some t_2c40_c223 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      obtain ⟨o4, rfl⟩ : ∃ o4, out = [o4] := by
        match out, hlen with
        | [o4], _ => exact ⟨o4, rfl⟩
      dsimp only [t_2c46_c159] at hs
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      step_spine
      step_spine
      try simp only [List.set] at hst
      exact ecdsaTail hn hs hc hst hm hw fun mid same hc hst ne => k mid same hc hst (Or.inl ne)
    · intro nx _ hs hc hst hm hw
      clear * - hs hc hst hm hw hn k
      dsimp only [t_2cee_c159] at hs
      step_spine_all
      refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
      swap
      · intro nx _ hs _ _ _ _
        exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
      intro nx _ hs hc hst hm hw
      dsimp only [t_2cf8_c159] at hs
      step_spine_all
      try simp only [List.set] at hst
      refine Ahead.callQuiet (show cert.prog[221]? = some t_2b7c_c221 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      clear * - hs hc hst hm hw hn k hlen
      obtain ⟨o1, o2, rfl⟩ : ∃ o1 o2, out = [o1, o2] := by
        match out, hlen with
        | [o1, o2], _ => exact ⟨o1, o2, rfl⟩
      dsimp only [t_2d0b_c159] at hs
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      step_spine_all
      try simp only [List.set] at hst
      refine Ahead.callQuiet (show cert.prog[224]? = some t_2d41_c224 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      clear * - hs hc hst hm hw hn k hlen
      obtain ⟨o3, rfl⟩ : ∃ o3, out = [o3] := by
        match out, hlen with
        | [o3], _ => exact ⟨o3, rfl⟩
      dsimp only [t_2d47_c159] at hs
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      step_spine_all
      refine Ahead.callQuiet (show cert.prog[225]? = some t_2bbf_c225 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      clear * - hs hc hst hm hw hn k hlen
      obtain ⟨o4, rfl⟩ : ∃ o4, out = [o4] := by
        match out, hlen with
        | [o4], _ => exact ⟨o4, rfl⟩
      dsimp only [t_2d4c_c159] at hs
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      step_spine
      step_spine
      step_spine
      try simp only [List.set] at hst
      apply cpsPre_jump (R := fun n e => Ahead F S PermitCall n e)
        (show cert.prog[28]? = some t_2c48_c28 from rfl) hs hc hst hm hw
      intro nx hs hc hst hm hw
      exact ecdsaTail hn hs hc hst hm hw fun mid same hc hst ne => k mid same hc hst (Or.inl ne)
  · intro nx contract hs hc hst hm hw
    have ne : claimed.toAddress ≠ 0 ∨ (W.state.get 0).code.size ≠ 0 := by
      by_cases h : claimed.toAddress = 0
      · refine Or.inr fun z => ?_
        rw [h, z] at contract
        exact contract rfl
      · exact Or.inl h
    clear * - hs hc hst hm hw ne small hn k
    show Ahead F S PermitCall nx ek
    try simp only [List.set] at hst
    dsimp only [t_2d7a_c159] at hs
    repeat permit_step
    try simp only [List.set] at hst
    clear * - hs hc hst hm hw ne small hn k
    generalize mem.wordAt (Bytes.toU256 [64]).toNat = p at hst hm
    refine Ahead.enterCall (show cert.prog[169]? = some t_2495_c169 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    show Ahead F S PermitCall nx ek'
    refine aheadEncode hs hc hst hm hw small ?_
    intro mid e M same hc hst hm below hw
    have hs := cont mid same
    show Ahead F S PermitCall mid ek
    have head : M.byteAt p.toNat = 0x16 := by
      rw [below, Memory.byteAt_write_in (le_refl _) (by rw [U256.length_toBytes]; omega),
        Nat.sub_self]
      decide
    clear * - hs hc hst hm hw ne hn k head
    have inst : SpineStep (fun (n : Frame.Run.Node) {e : Option Frame.Run.Node} => Ahead F S PermitCall n e) :=
      inferInstanceAs (SpineStep (Ahead F S PermitCall))
    have instCut : SpineCut (fun (n : Frame.Run.Node) {e : Option Frame.Run.Node} => Ahead F S PermitCall n e) :=
      inferInstanceAs (SpineCut (Ahead F S PermitCall))
    dsimp only [t_2dc1_c159] at hs
    repeat permit_step
    try simp only [List.set] at hst
    apply cpsPre_gas hs hc hst hm hw
    intro nx gas hs hc hst hm hw
    clear * - hs hc hst hm hw ne hn k head inst instCut
    refine Ahead.staticcallTo hn hs hc hst hm ?_ ?_
    · intro s _ static _ data
      refine ⟨static, Or.inr ?_⟩
      rw [data, Memory.read_headD]
      split
      · decide
      · rw [head]
        decide
    intro nx flag bytes hs hc hst _ hm
    clear * - hs hc hst hm hn k ne inst instCut
    obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
    repeat permit_forget
    refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
    swap
    · intro nx _ hs _ _ _ _
      exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
    intro nx _ hs hc hst hm hw
    dsimp only [t_2dce_c159] at hs
    repeat permit_forget
    try simp only [List.set] at hst
    clear * - hs hc hst hm hw hn k ne inst instCut
    have k' : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
        Ahead F S PermitCall mid none := fun mid same hc hst => k mid same hc hst ne
    clear k
    refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      exact magicTail hs hc hst hm hw k'
    intro nx _ hs hc hst hm hw
    dsimp only [t_2e49_c159] at hs
    step_spine_all
    try simp only [List.set] at hst
    clear * - hs hc hst hm hw hn k' inst instCut
    apply cpsPre_returndatasize hs hc hst hm hw
    intro nx r hs hc hst hm hw
    step_spine_all
    have tail : ∀ nx (x1 x2 x3 : U256), SFunc.RunPrefix cert nx t_2e62_c159 ek →
        nx.start.context = ctx → nx.start.state.stack = x1 :: x2 :: x3 :: ret :: rest →
        Ahead F S PermitCall nx ek := by
      intro nx x1 x2 x3 hs hc hst
      obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
      have hm : nx.start.state.memory.ByteEq nx.start.state.memory := fun _ => rfl
      clear * - hs hc hst hm hw k' inst instCut
      dsimp only [t_2e62_c159] at hs
      step_spine_all
      apply cpsPre_jump (R := fun n e => Ahead F S PermitCall n e)
        (show cert.prog[29]? = some t_2e18_c29 from rfl) hs hc hst hm hw
      intro nx hs hc hst hm hw
      exact magicTail hs hc hst hm hw k'
    refine cpsPre_branch (R := fun n e => Ahead F S PermitCall n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_2e59_c159] at hs
      step_spine_all
      refine Ahead.callQuiet (show cert.prog[118]? = some t_06ae_c118 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      clear * - hs hc hst hm hw hn k' inst instCut hlen tail
      obtain rfl : out = [] := List.eq_nil_of_length_eq_zero hlen
      dsimp only [t_13b4_c159] at hs
      try simp only [List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      step_spine_all
      refine Ahead.callQuiet (show cert.prog[127]? = some t_2569_c127 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      obtain ⟨o, rfl⟩ : ∃ o, out = [o] := by
        match out, hlen with
        | [o], _ => exact ⟨o, rfl⟩
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons] at hst
      clear * - hs hc hst tail
      exact tail _ _ _ _ hs hc hst
    · intro nx _ hs hc hst hm hw
      dsimp only [t_13c2_c159] at hs
      step_spine_all
      apply cpsPre_returndatasize hs hc hst hm hw
      intro nx r hs hc hst hm hw
      step_spine_all
      refine Ahead.callQuiet (show cert.prog[128]? = some t_13aa_c128 from rfl) rfl
        (by decide +kernel) (by decide +kernel) hs hc hst hw ?_
      intro nx out hlen hs hc hst hm hw
      obtain ⟨o, rfl⟩ : ∃ o, out = [o] := by
        match out, hlen with
        | [o], _ => exact ⟨o, rfl⟩
      try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero] at hst
      clear * - hs hc hst tail
      exact tail _ _ _ _ hs hc hst

end

section
variable {F : Frame.Run.Node}

abbrev PWalk (F : Frame.Run.Node) := Ahead F (fun w => NonceWrite F w ∨ ApproveWrite F w) PermitCall

theorem permitBody {nd : Frame.Run.Node} {mem : Memory} {W : World} {sel : U256}
    (hn : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0272_c337 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : PWalk F nd none := by
  dsimp only [t_0272_c337] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[78]? = some t_08e0_c78 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_08e0_c78] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => PWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_08ed_c78] at hs
  repeat step_spine_input
  refine aheadAddressCheck hs hc hst hm hw ?_
  intro nx hs hc hst hm hw spender
  dsimp only [t_08f8_c78] at hs
  repeat step_spine_input
  try simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => PWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_0916_c78] at hs
  repeat step_spine_input
  refine Ahead.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  refine aheadDecodeBytes hs hc hst hm hw ?_
  intro mid off len same hc hst hm hw small
  have hs := cont mid same
  dsimp only [t_0923_c78] at hs
  repeat permit_step
  try simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => PWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_092c_c78] at hs
  iterate 26 permit_step
  try simp only [List.set] at hst
  refine Ahead.here (fun gMem => ?_)
  have gw := hw
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seenOwner
  repeat permit_forget
  try simp only [List.set] at hst
  refine Ahead.callQuiet (show cert.prog[158]? = some t_2b2c_c158 from rfl) rfl (by decide +kernel)
    (by decide +kernel)
    hs hc hst hw ?_
  intro nx out hlen hs hc hst hm hw
  clear * - hs hc hst hn hm hw small gMem gw seenOwner hlen
  obtain ⟨dg, rfl⟩ : ∃ dg, out = [dg] := by
    match out, hlen with
    | [dg], _ => exact ⟨dg, rfl⟩
  dsimp only [t_09b6_c78] at hs
  try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
    List.drop_zero] at hst
  step_spine_all
  try simp only [List.set] at hst
  refine Ahead.enterCall (show cert.prog[159]? = some t_2be5_c159 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine aheadVerify (hc ▸ hn) small hs hc hst hm hw ?_
  intro mid same hc hst ownerNZ
  have hs := cont mid same
  obtain ⟨W1, hw⟩ : ∃ W1, mid.start.state.world = W1 := ⟨_, rfl⟩
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  clear cont same
  dsimp only [t_09bc_c78] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[154]? = some t_2a54_c154 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine aheadNonce (fun x h _ => Or.inl h) hs hc hst hm hw ?_
  intro mid same hc hst
  have hs := cont mid same
  obtain ⟨W1, hw⟩ : ∃ W1, mid.start.state.world = W1 := ⟨_, rfl⟩
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  clear cont same
  dsimp only [t_09c2_c78] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[119]? = some t_2ab5_c119 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine aheadApprove ?_ hs hc hst hm hw ?_ ?_
  · intro x seen key quiet inG
    refine Or.inr ⟨seen, key, ⟨_, gMem, inG, ?_⟩, quiet⟩
    clear * - ownerNZ gw
    rw [maskedAddress] at ownerNZ
    rw [gw]
    exact ownerNZ
  · intro mid same
    exact (cont mid same).ahead_of_quiet quiet_checked (by decide +kernel) (fun _ h => by cases h)
  · intro mid same _ _
    exact (cont mid same).ahead_of_closed quiet_checked closed_checked (by decide +kernel)

end

end Blanc.Lift.UniswapV4.PositionManager.PermitWalk

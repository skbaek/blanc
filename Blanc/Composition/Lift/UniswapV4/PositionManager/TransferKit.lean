import Blanc.Composition.Lift.UniswapV4.PositionManager.ApproveStore
import Blanc.Lift.CallBoundary
import Blanc.Lift.SpineCall
import Blanc.Lift.CallKeepSite
import Blanc.Lift.UniswapV4.PositionManager.SubscribeKit

/-!
# Walking the deployed transfers: a goal at one node of the frame

The three transfer entries of the deployed position manager (`transferFrom` and the two
`safeTransferFrom`) are walked forward over the certified trees. Unlike the approval entries,
they store several words after one check, call out after the stores, and run a callee
(`_unsubscribe`) that stores and then calls. The walk therefore proves, for one arbitrary target
node `x` of the frame `F`, what is owed at `x`: a store obligation `S` when `x` is an `SSTORE`
and a call obligation `C` when `x` spawns a child.

* `AtNode F g x S C`: the goal at a node of the walk. `g` is a node at or before it (the walk
  carries `nd ∈ spine g`, so a store can name the node where its check was read); before the
  check `g` is the frame itself.
* The step lemmas: the `SpineStep` instance (quiet operations that are not stores), `SSTORE`,
  `CALL`/`STATICCALL`, the halts, an internal call, an observed hash input, and a close over a
  quiet tree that only reverts. `GAS`, `RETURNDATASIZE`, `EXTCODESIZE`, `CALLDATACOPY` and `LOG`
  are `SubscribeKit`'s `cpsPre_` steps.

The walk is over a prefix run (`SFunc.RunPrefix`, `Blanc/Lift/SpinePrefixRun.lean`), so it covers
every frame, whatever its exit: where the frame stopped (`cut`), the goal is the node's own case
(`AtNode.stop`, the `SpineCut` instance).

Contract-neutral but for the masks, which are this certificate's.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk

open Jaune Blanc.Lift Blanc.Chain

/-- The byte strings the frame's own steps hash. -/
def hashes (F : Frame.Run.Node) : List Bytes :=
  (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y))

/-- **The goal at node `nd` of a walk of frame `F` aimed at node `x`**: if `nd` lies on the spine
of `g` and on `F`'s, and `x` lies on `nd`'s spine, then `x` meets the store obligation `S` if it
is an `SSTORE`, and `C` of the child it spawns, if any. -/
def AtNode (F g x : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C : Frame.Run.Node → Spawn → Prop) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
    x ∈ Frame.Run.spine nd.run → (IsSStoreNode x → S x) ∧ ∀ s, nodeSpawn x = some s → C x s

/-- A node that spawns is a call node. -/
theorem isCallNode_of_nodeSpawn {w : Frame.Run.Node} {s : Spawn} (h : nodeSpawn w = some s) :
    IsCallNode w = true := by
  cases hc : IsCallNode w with
  | true => rfl
  | false =>
    unfold IsCallNode at hc
    unfold nodeSpawn spawnOf bare at h
    cases hh : w.head <;> simp only [hh, reduceCtorEq, Frame.Run.Head.spawned?,
      Option.isSome_some] at h hc

/-- A node after `nd` is still on the spine of the nodes `nd` lies on. -/
private theorem advance {F g nd nx : Frame.Run.Node} (next : nd.parentNext = some nx)
    (inG : nd ∈ Frame.Run.spine g.run) (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run) :
    nx ∈ Frame.Run.spine g.run ∧ Frame.Run.spine nx.run <:+ Frame.Run.spine F.run := by
  have mem : nx ∈ Frame.Run.spine nd.run := by
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ (spine_self_mem nx)
  refine ⟨spine_mem_spine_trans inG mem, ?_⟩
  rw [spine_of_parentNext_some next] at loc
  exact (List.suffix_cons _ _).trans loc

/-- Discharge the goal at a node from the target's case at that node and the goal after it. -/
theorem AtNode.cons {F g x nd nx : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {endN : Option Frame.Run.Node} (next : nd.parentNext = some nx)
    (here : nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
      (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s)
    (rest : AtNode F g x S C nx endN) : AtNode F g x S C nd endN := by
  intro inG loc later
  have ahead := advance next inG loc
  rw [spine_of_parentNext_some next] at later
  rcases List.mem_cons.mp later with rfl | later
  · exact here inG loc
  · exact rest ahead.1 ahead.2 later

instance {F g x : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} : SpineStep (AtNode F g x S C) where
  step {nd _ _ _} hop quiet noStore next k := by
    refine AtNode.cons next (fun _ _ => ⟨fun stored => ?_, fun s spawn => ?_⟩) k
    · exact (noStore (Option.some.inj (hop.symm.trans stored.1))).elim
    · obtain ⟨m, hm⟩ := nodeSpawn_getOp spawn
      have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
      rw [hop'] at hm
      cases Option.some.inj hm
      cases quiet

/-- At the frame's last node, the goal is the target's case at that node. -/
theorem AtNode.stop {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {endN : Option Frame.Run.Node} (last : nd.parentNext = none)
    (here : nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
      (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s) :
    AtNode F g x S C nd endN := by
  intro inG loc later
  rw [spine_of_parentNext_none last, List.mem_singleton] at later
  subst later
  exact here inG loc

/-- A node whose operation neither stores nor sends a message owes nothing. -/
theorem owesNothing {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {nd : Frame.Run.Node} {op : Op} (hop : nd.start.context.code.getOp nd.start.pc = some op)
    (notStore : op ≠ .next (.plain .sstore)) (notMessage : ∀ m, op ≠ .next (.message m)) :
    (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s := by
  refine ⟨fun stored => (notStore (Option.some.inj (hop.symm.trans stored.1))).elim, fun s spawn => ?_⟩
  obtain ⟨m, hm⟩ := nodeSpawn_getOp spawn
  exact (notMessage m (Option.some.inj (hop.symm.trans hm))).elim

instance {F g x : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} : SpineCut (AtNode F g x S C) where
  cut hop quiet noStore last := AtNode.stop last (fun _ _ => owesNothing hop noStore (fun _ h => by
    subst h; cases quiet))

/-- **Fix the check's node**: from here on the walk carries that it is past `nd`. -/
theorem AtNode.from {F x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {endN : Option Frame.Run.Node}
    (k : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → AtNode F nd x S C nd endN) :
    AtNode F F x S C nd endN :=
  fun _ loc later => k loc (spine_self_mem nd) loc later

/-- Use a fact about the node's place on the frame's spine. -/
theorem AtNode.observe {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {endN : Option Frame.Run.Node} {P : Prop}
    (fact : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → P)
    (k : P → AtNode F g x S C nd endN) : AtNode F g x S C nd endN :=
  fun inG loc later => k (fact loc) inG loc later

/-- The input of a hash the walk reaches is among the frame's hashed inputs. -/
theorem keccak_seen {c : Cert} {F nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {i len : U256} {rest : List U256} {mem : Memory}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (stack : nd.start.state.stack = i :: len :: rest) (memory : nd.start.state.memory.ByteEq mem)
    (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run) :
    (mem.read i.toNat len.toNat).1 ∈ hashes F := by
  have observed : nd ∈ Frame.Run.spine F.run := loc.subset (spine_self_mem nd)
  have op : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have raw := nodeHash_keccak op stack
  have readEq : (nd.start.state.memory.read i.toNat len.toNat).1 = (mem.read i.toNat len.toNat).1 :=
    Memory.read_eq_of_agreeOn (memory.agreeOn _ _)
  have input : hashedAt? (bare nd) = some (mem.read i.toNat len.toNat).1 := by
    unfold nodeHash at raw
    cases input : hashedAt? (bare nd) with
    | none => rw [input] at raw; cases raw
    | some bytes =>
      rw [input, Option.toList_some, List.singleton_inj, readEq] at raw
      exact congrArg some raw
  exact List.mem_filterMap.mpr ⟨nd, observed, input⟩

/-- **A mapping hash**: its digest on the stack, and its input among the frame's hashed inputs. -/
theorem AtNode.mappingHash {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashes F →
      AtNode F g x S C nx endN) : AtNode F g x S C nd endN := by
  refine AtNode.observe (fun loc => keccak_seen run hst hm loc) ?_
  intro observed
  change (mem.read 0 64).1 ∈ _ at observed
  rw [input] at observed
  refine cpsPre_keccak256 (R := AtNode F g x S C) run hc hst hm hw ?_
  intro nx next cx stack memory world
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
  rw [input] at stack
  exact k nx next cx stack memory world observed

/-- **`SSTORE`**: the store node meets `S`; the walk goes on in whatever world the store left. -/
theorem AtNode.sstore {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {key val : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = key :: val :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (ob : nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
      IsSStoreNode nd → S nd)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      AtNode F g x S C nx endN) : AtNode F g x S C nd endN := by
  cases run with
  | cut hop hpn =>
    refine AtNode.stop hpn (fun inG loc => ⟨ob inG loc, fun s spawn => ?_⟩)
    obtain ⟨m, hm'⟩ := nodeSpawn_getOp spawn
    have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    rw [hop'] at hm'
    cases Option.some.inj hm'
  | next hop hrun hpn _ tail =>
    obtain ⟨stack, memory⟩ := step_sstore hst hrun
    refine AtNode.cons hpn (fun inG loc => ⟨ob inG loc, fun s spawn => ?_⟩)
      (k _ tail ((parentNext_context hpn).1.trans hc) stack (byteEq_of_eq memory hm))
    obtain ⟨m, hm'⟩ := nodeSpawn_getOp spawn
    have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    rw [hop'] at hm'
    cases Option.some.inj hm'

/-- **`SSTORE` with post-world**: like `AtNode.sstore`, also handing the updated storage slot. -/
theorem AtNode.sstoreWorld {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {key val : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = key :: val :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (ob : nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
      IsSStoreNode nd → S nd)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (nx.start.state.world.state.get ctx.recipient).storage.get key = val →
      AtNode F g x S C nx endN) : AtNode F g x S C nd endN := by
  cases run with
  | cut hop hpn =>
    refine AtNode.stop hpn (fun inG loc => ⟨ob inG loc, fun s spawn => ?_⟩)
    obtain ⟨m, hm'⟩ := nodeSpawn_getOp spawn
    have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    rw [hop'] at hm'
    cases Option.some.inj hm'
  | next hop hrun hpn _ tail =>
    obtain ⟨stack, memory, -, written, -, -, -⟩ := step_sstore_world hst hrun
    rw [hc] at written
    refine AtNode.cons hpn (fun inG loc => ⟨ob inG loc, fun s spawn => ?_⟩)
      (k _ tail ((parentNext_context hpn).1.trans hc) stack (byteEq_of_eq memory hm) written)
    obtain ⟨m, hm'⟩ := nodeSpawn_getOp spawn
    have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    rw [hop'] at hm'
    cases Option.some.inj hm'

/-- A halting leaf neither stores nor spawns. -/
theorem AtNode.last {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {l : HaltOp} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix c nd (.last l) endN) : AtNode F g x S C nd endN := by
  cases run with
  | cut hop hpn => exact AtNode.stop hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
  | last hop _ hpn _ =>
    intro _ _ later
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at later
    subst later
    have hc : x.start.context.code.getOp x.start.pc = some (.halt l) := hop
    refine ⟨fun stored => ?_, fun s spawn => ?_⟩
    · rw [stored.1] at hc; cases hc
    · obtain ⟨m, hm⟩ := nodeSpawn_getOp spawn
      rw [hm] at hc; cases hc

/-- Decides conservatively that no run of `f` returns to its caller, through entries the mask
marks. -/
def _root_.Blanc.Lift.SFunc.haltsVia (mask : List Bool) : SFunc → Bool
  | .next _ f => f.haltsVia mask
  | .pcAt _ f => f.haltsVia mask
  | .dest f => f.haltsVia mask
  | .branch f g => f.haltsVia mask && g.haltsVia mask
  | .branchTo f k => f.haltsVia mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext _ f => f.haltsVia mask
  | .last _ => true
  | .ret => false
  | .undefined => true

/-- Checks that `mask` marks entries, closed under jumps, none of whose runs returns. -/
def entriesHaltVia (fs : List SFunc) (mask : List Bool) : Bool :=
  (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (SFunc.haltsVia mask))

private theorem entry_haltsVia {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesHaltVia fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.haltsVia mask = true := by
  unfold entriesHaltVia at hent
  have pass := List.all_eq_true.mp hent k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1)
  simpa only [hmk, Bool.not_true, Bool.false_or, hg, Option.elim_some] using pass

/-- A run of a tree none of whose runs returns does not return. -/
theorem _root_.Blanc.Lift.SFunc.RunPrefix.false_of_haltsVia {c : Cert} {mask : List Bool}
    (hent : entriesHaltVia c.prog mask = true) {nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix c nd f (some mid)) (hh : f.haltsVia mask = true) : False := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ _ _ ih =>
    simp only [SFunc.haltsVia, Bool.and_eq_true] at hh
    exact ih hh.1 hend
  | succ _ _ _ _ _ _ _ ih =>
    simp only [SFunc.haltsVia, Bool.and_eq_true] at hh
    exact ih hh.2 hend
  | toZero _ _ _ _ _ ih =>
    simp only [SFunc.haltsVia, Bool.and_eq_true] at hh
    exact ih hh.1 hend
  | toSucc _ _ _ hg _ _ _ _ ih =>
    simp only [SFunc.haltsVia, Bool.and_eq_true] at hh
    exact ih (entry_haltsVia hent hh.2 hg) hend
  | last => cases hend
  | next _ _ _ _ _ ih => exact ih hh hend
  | dest _ _ _ _ ih => exact ih hh hend
  | jump _ hg _ _ _ _ ih => exact ih (entry_haltsVia hent hh hg) hend
  | ret => cases hh
  | callHalt => cases hend
  | callRet _ _ _ _ _ _ _ _ _ _ ih2 => exact ih2 hh hend
  | pcAt _ _ _ _ _ _ ih => exact ih hh hend
  | cut => cases hend

/-- An operation that neither stores nor sends a message. -/
def calmOp : NextOp → Bool
  | .plain .sstore => false
  | .message _ => false
  | _ => true

/-- Decides conservatively that no step of a run of `f` stores or sends a message, through
entries the mask marks. -/
def _root_.Blanc.Lift.SFunc.calm (mask : List Bool) : SFunc → Bool
  | .next n f => calmOp n && f.calm mask
  | .pcAt _ f => f.calm mask
  | .dest f => f.calm mask
  | .branch f g => f.calm mask && g.calm mask
  | .branchTo f k => f.calm mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.calm mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries, closed under calls and jumps, that are `calm`. -/
def entriesCalm (fs : List SFunc) (mask : List Bool) : Bool :=
  (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (SFunc.calm mask))

private theorem entry_calm {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesCalm fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.calm mask = true := by
  unfold entriesCalm at hent
  have pass := List.all_eq_true.mp hent k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1)
  simpa only [hmk, Bool.not_true, Bool.false_or, hg, Option.elim_some] using pass

/-- The head operation of a calm tree neither stores nor sends a message. -/
private theorem headCalm {mask : List Bool} {f : SFunc} (hf : f.calm mask = true) :
    ∀ op, f.headOp = some op → op ≠ .next (.plain .sstore) ∧ ∀ m, op ≠ .next (.message m) := by
  intro op hop
  cases f with
  | next n f =>
    simp only [SFunc.headOp, Option.some.injEq] at hop
    subst hop
    simp only [SFunc.calm, Bool.and_eq_true] at hf
    refine ⟨fun h => ?_, fun m h => ?_⟩
    · cases Op.next.inj h
      cases hf.1
    · cases Op.next.inj h
      cases hf.1
  | undefined => simp only [SFunc.headOp, reduceCtorEq] at hop
  | _ =>
    simp only [SFunc.headOp, Option.some.injEq] at hop
    subst hop
    exact ⟨(by intro h; cases h), fun _ h => by cases h⟩

/-- **Close a calm run**: its steps owe nothing, and the goal after it returns is given. -/
theorem AtNode.calm {c : Cert} {mask : List Bool} (hent : entriesCalm c.prog mask = true)
    {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} (run : SFunc.RunPrefix c nd f endN)
    (calm : f.calm mask = true)
    (after : ∀ mid, endN = some mid → AtNode F g x S C mid none) : AtNode F g x S C nd endN := by
  induction run with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih calm.1 after)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih calm.2 after)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih calm.1 after)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih (entry_calm hent calm.2 hg) after)
  | last hop _ hpn _ =>
    intro _ _ later
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at later
    subst later
    exact owesNothing hop (by intro h; cases h) (by intro _ h; cases h)
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    refine AtNode.cons hpn (fun _ _ => owesNothing hAt ?_ ?_) (ih calm.2 after)
    · intro h
      cases Op.next.inj h
      cases calm.1
    · intro m h
      cases Op.next.inj h
      cases calm.1
  | dest hop hpn _ _ ih =>
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih calm after)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.calm] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih (entry_calm hent calm hg) after)
  | ret _ hop hpn _ =>
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (after _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih (entry_calm hent calm.1 hg) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.calm, Bool.and_eq_true] at calm
    exact AtNode.cons hpn (fun _ _ => owesNothing hop (by intro h; cases h) (by intro _ h; cases h))
      (ih1 (entry_calm hent calm.1 hg) (fun _ h => by cases Option.some.inj h; exact ih2 calm.2 after))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact AtNode.cons hpn (fun _ _ => owesNothing hAt (by intro h; cases h) (by intro _ h; cases h))
      (ih calm after)
  | cut hop hpn =>
    refine AtNode.stop hpn (fun _ _ => ⟨fun stored => ?_, fun s spawn => ?_⟩)
    · exact ((headCalm calm _ (hop.symm.trans stored.1)).1 rfl).elim
    · obtain ⟨m, hm⟩ := nodeSpawn_getOp spawn
      exact ((headCalm calm _ (hop.symm.trans hm)).2 m rfl).elim

/-- **Close a calm run that does not return.** -/
theorem AtNode.halts {c : Cert} {calmMask haltMask : List Bool}
    (calmOk : entriesCalm c.prog calmMask = true) (haltOk : entriesHaltVia c.prog haltMask = true)
    {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} (run : SFunc.RunPrefix c nd f endN)
    (calm : f.calm calmMask = true) (halts : f.haltsVia haltMask = true) :
    AtNode F g x S C nd endN :=
  AtNode.calm calmOk run calm (fun mid he => by
    subst he
    exact (run.false_of_haltsVia haltOk halts).elim)

/-- Enter an internal helper, keeping its continuation for when it returns. -/
theorem AtNode.enterCall {c : Cert} {F g' x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {idx : Nat} {g : SFunc} {d : U256} {rest : List U256}
    (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix c nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) → AtNode F g' x S C nx ek) : AtNode F g' x S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := AtNode F g' x S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := AtNode F g' x S C) hop rfl (by intro h; cases h) next
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := AtNode F g' x S C) hop rfl (by intro h; cases h) next
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

/-! ### Calls out -/

/-- **`STATICCALL`**: the child's call data is the memory the stack names; the walk goes on
with the flag on the stack and whatever memory and world the call left. -/
theorem AtNode.staticcall {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {gas target ii size oi os : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN)
    (hc : nd.start.context = ctx) (rules : ctx.block.rules.stateGas = none)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (ob : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true →
      s.child.message.context.recipient = target.toAddress →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx flag, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → AtNode F g x S C nx endN) :
    AtNode F g x S C nd endN := by
  have ctxRules : nd.start.context.block.rules.stateGas = none := hc ▸ rules
  have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have here : (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s := by
    refine ⟨fun stored => ?_, fun s spawn => ?_⟩
    · rw [stored.1] at hop'; cases hop'
    · obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop' spawn
      obtain ⟨_, static, _, recipient, data, _⟩ :=
        message_step_spawn_eq_of_staticcall hst ctxRules actual
      exact ob s spawn static recipient (by rw [data]; exact Memory.read_eq_of_agreeOn (hm.agreeOn _ _))
  cases run with
  | cut _ hpn => exact AtNode.stop hpn (fun _ _ => here)
  | next hop hrun hpn _ tail =>
    have next := (parentNext_context hpn).1.trans hc
    refine AtNode.cons hpn (fun _ _ => here) ?_
    · rcases staticCallNode_effects hop hpn ctxRules hst with ⟨stack, _⟩ | ⟨_, _, _, _, _, _, _, _, stack, _⟩
      · exact k _ _ tail next stack
      · exact k _ _ tail next stack

/-- **`STATICCALL`, keeping its reply**: as `AtNode.staticcall`, but the walk goes on with what
the call left (`staticCallNode_effects`): the flag `0` and the world unchanged, or the flag `1`, the
static child the node spawned with its call data and entered world, the reply window written with
the return data, and the child's success with that return data as output and the world after. -/
theorem AtNode.staticcallReply {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {gas target ii size oi os : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN)
    (hc : nd.start.context = ctx) (rules : ctx.block.rules.stateGas = none)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (ob : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true →
      s.child.message.context.recipient = target.toAddress →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx → nd.parentNext = some nx →
      ((nx.start.state.stack = 0 :: rest ∧ nx.start.state.world = nd.start.state.world) ∨
        ∃ sp, nodeSpawn nd = some sp ∧ sp.child.message.context.isStatic = true ∧
          sp.child.message.context.recipient = target.toAddress ∧
          sp.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 ∧
          sp.child.enteredWorld = nd.start.state.world ∧ nx.start.state.stack = 1 :: rest ∧
          nx.start.state.memory = (nd.start.state.memory.extends
            [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
            (nx.start.state.machine.returnData.take os.toNat) ∧
          ∃ g meter sub trail, sp.result =
            .ok (.success nx.start.state.machine.returnData g meter nx.start.state.world sub trail)) →
      AtNode F g x S C nx endN) :
    AtNode F g x S C nd endN := by
  have ctxRules : nd.start.context.block.rules.stateGas = none := hc ▸ rules
  have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have here : (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s := by
    refine ⟨fun stored => ?_, fun s spawn => ?_⟩
    · rw [stored.1] at hop'; cases hop'
    · obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop' spawn
      obtain ⟨_, static, _, recipient, data, _⟩ :=
        message_step_spawn_eq_of_staticcall hst ctxRules actual
      exact ob s spawn static recipient (by rw [data]; exact Memory.read_eq_of_agreeOn (hm.agreeOn _ _))
  cases run with
  | cut _ hpn => exact AtNode.stop hpn (fun _ _ => here)
  | next hop hrun hpn _ tail =>
    have next := (parentNext_context hpn).1.trans hc
    refine AtNode.cons hpn (fun _ _ => here) ?_
    refine k _ tail next hpn ?_
    rcases staticCallNode_effects hop hpn ctxRules hst with done | ⟨sp, spawn, -, static, -, recipient,
      data, entered, stack, memory, result⟩
    · exact .inl done
    · exact .inr ⟨sp, spawn, static, recipient,
        by rw [data]; exact Memory.read_eq_of_agreeOn (hm.agreeOn _ _), entered, stack, memory, result⟩

/-- **`CALL`**: as `STATICCALL`, the child's call data is the memory the stack names. -/
theorem AtNode.call {c : Cert} {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop}
    {f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {gas target value ii size oi os : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN)
    (hc : nd.start.context = ctx) (rules : ctx.block.rules.stateGas = none)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (ob : nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
      ∀ s, nodeSpawn nd = some s → s.child.message.context.recipient = target.toAddress →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx flag, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → AtNode F g x S C nx endN) :
    AtNode F g x S C nd endN := by
  have ctxRules : nd.start.context.block.rules.stateGas = none := hc ▸ rules
  have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have here : nd ∈ Frame.Run.spine g.run → Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
      (IsSStoreNode nd → S nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s := by
    intro inG loc
    refine ⟨fun stored => ?_, fun s spawn => ?_⟩
    · rw [stored.1] at hop'; cases hop'
    · obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop' spawn
      obtain ⟨_, _, _, recipient, _, data, _⟩ := message_step_spawn_eq_of_call hst ctxRules actual
      exact ob inG loc s spawn recipient (by rw [data]; exact Memory.read_eq_of_agreeOn (hm.agreeOn _ _))
  cases run with
  | cut _ hpn => exact AtNode.stop hpn here
  | next hop hrun hpn _ tail =>
    have next := (parentNext_context hpn).1.trans hc
    refine AtNode.cons hpn here ?_
    · obtain ⟨⟨flag, stack⟩, _⟩ := step_call hst hrun
      exact k _ _ tail next stack



/-! ### The selector a child is sent -/

/-- The selector of a read of at least four bytes is that of its first four. -/
theorem selector_of_read (m : Memory) (p : Nat) {n : Nat} (hn : 4 ≤ n) :
    calldataSelector (m.read p n).1 = (Bytes.toU256 (m.read p 4).1).toNat := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 4 + r := ⟨n - 4, by omega⟩
  rw [Memory.read_append]
  exact calldataSelector_append_four (Memory.read_length _ _ _)

/-- The first four bytes after writing a word there are the word's. -/
theorem read4_write_self (m : Memory) (p : Nat) (w : U256) :
    ((m.write p w.toBytes).read p 4).1 = w.toBytes.take 4 := by
  have written := Memory.read_write_exact m p w.toBytes
  rw [U256.length_toBytes, show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at written
  have firstFour := congrArg (List.take 4) written
  rw [List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])] at firstFour
  exact firstFour

/-- A write at least four bytes past `p` (by word arithmetic, which may wrap) keeps the four bytes
at `p`. -/
theorem read4_write_past (m : Memory) (p k : U256) (bs : Bytes) (four : 4 ≤ k.toNat)
    (fits : k.toNat + bs.length ≤ 2 ^ 256) :
    ((m.write (p + k).toNat bs).read p.toNat 4).1 = (m.read p.toNat 4).1 := by
  apply Memory.read_eq_of_agreeOn
  apply Memory.agreeOn_write_of_disjoint
  have hp := U256.toNat_lt p
  have hk := U256.toNat_lt k
  rw [U256.toNat_add, Nat.lowBits]
  by_cases small : p.toNat + k.toNat < 2 ^ 256
  · right
    rw [Nat.mod_eq_of_lt small]
    omega
  · left
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem read4_write_past' (m : Memory) (p k : U256) (bs : Bytes) (four : 4 ≤ k.toNat)
    (fits : k.toNat + bs.length ≤ 2 ^ 256) :
    ((m.write (k + p).toNat bs).read p.toNat 4).1 = (m.read p.toNat 4).1 := by
  rw [show k + p = p + k from U256.add_comm]
  exact read4_write_past m p k bs four fits


/-- A straight step of a transfer walk that is not a hash (a hash goes through
`AtNode.mappingHash`, which records its input). -/
syntax "xfer_step" : tactic

open Lean in
macro_rules
  | `(tactic| xfer_step) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsPre_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_mstore $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_sload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsPre_caller $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

/-- Record a mapping hash of the scratch words, naming its input's membership, and step past it. -/
syntax "xfer_hash" ident : tactic

open Lean in
macro_rules
  | `(tactic| xfer_hash $seen) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      (apply AtNode.mappingHash $hs $hc $hst $hm $hw (readMapping _ _ _)
       intro $nx $hs $hc $hst $hm $hw $seen))

/-! ===== WALK (split later) ===== -/

open ApprovalWalk (loadedOwner ApproveAllowed)
open PoolManager (SelectorRoute findSelector)

/-! ## The obligations -/

/-- The approved word as the transfers read it. -/
def loadedApproved (ctx : CallContext) (W : World) (token : U256) : Address :=
  ((W.state.get ctx.recipient).storage.get (keccakTwoWords token 4)).toAddress

/-- **The transfers' check**: the sender is the owner as read, or an operator of it, or the
approved address as read. -/
def TransferAllowed (ctx : CallContext) (W : World) (token : U256) : Prop :=
  ApproveAllowed ctx W token ∨ ctx.caller = loadedApproved ctx W token

/-- All of a word but its low byte. -/
def highBytes : U256 := Bytes.toU256 (List.replicate 31 0xff ++ [0x00])

/-- Clearing the low byte with `highBytes` makes the low byte zero. -/
theorem and_highBytes_mod (v : U256) : (v.and highBytes).toNat % 2 ^ 8 = 0 := by
  rw [U256.toNat_and, show highBytes.toNat = 2 ^ 256 - 2 ^ 8 from by decide +kernel]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 8
  · have hb : (2 ^ 256 - 2 ^ 8 : Nat).testBit i = false := by
      rw [show (2 ^ 256 - 2 ^ 8 : Nat) = (2 ^ 248 - 1) * 2 ^ 8 from by decide +kernel,
        Nat.testBit_mul_two_pow]
      simp only [show ¬ 8 ≤ i by omega, decide_false, Bool.false_and]
    rw [hb, Bool.and_false, Bool.and_false]
  · simp only [hi, decide_false, Bool.false_and]

/-- **What a store of a transfer writes.** A store to a word of the token is to the token the
call data names (its third argument word, at byte 68). -/
def TransferStore (F x : Frame.Run.Node) : Prop :=
  (∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ hashes F ∧ SStoreKey x = keccakTwoWords k 3) ∨
    ∃ g token base, g ∈ Frame.Run.spine F.run ∧ x ∈ Frame.Run.spine g.run ∧
      TransferAllowed F.start.context g.start.state.world token ∧
      token = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0) ∧
      token.toBytes ++ base.toBytes ∈ hashes F ∧ SStoreKey x = keccakTwoWords token base ∧
      (base = 2 ∨ base = 4 ∨
        base = 7 ∧ ((x.start.state.world.state.get F.start.context.recipient).storage.get
          (keccakTwoWords token 9)).toNat % 2 ^ 8 = 0 ∨
        base = 9 ∧ SStoreVal x = ((x.start.state.world.state.get F.start.context.recipient).storage.get
          (SStoreKey x)).and highBytes)

/-- The three selectors a transfer sends. -/
def sentSelectors : List Nat := [0xf135baaa, 0xaf45dd14, 0x150b7a02]

/-- **What a call of a transfer sends.** -/
def TransferCall (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata ∈ sentSelectors ∧
    (s.child.message.context.isStatic = true ∨ SpineSStoreP x (fun _ => False))

/-- The goal of a transfer walk. -/
abbrev Goal (F g x : Frame.Run.Node) : Frame.Run.Node → Option Frame.Run.Node → Prop :=
  AtNode F g x (TransferStore F) TransferCall

/-! ## Masks of this certificate -/

private def calmMask : List Bool :=
  (List.range cert.prog.length).map fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 22, 23, 24,
    25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 47, 48, 49, 50, 51, 52, 53,
    54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 79, 80, 85, 88,
    89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 106, 107, 109, 112, 113, 114, 115, 116, 117, 118, 120, 122,
    123, 127, 128, 129, 130, 131, 134, 135, 137, 138, 139, 140, 142, 143, 145, 146, 147, 148, 150, 151,
    152, 153, 155, 157, 158, 160, 162, 165, 166, 167, 169, 171, 172, 173, 176, 178, 179, 180, 182, 183,
    184, 185, 186, 191, 192, 193, 195, 197, 199, 200, 201, 202, 203, 205, 208, 209, 211, 212, 213, 214,
    215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 230, 231, 232, 233, 234, 236,
    241, 242, 243, 244, 246, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258, 259, 261, 263, 266, 267,
    269, 271, 273, 275, 277, 282, 288, 291, 292, 293, 294, 296, 298, 300, 302, 306, 309, 310, 311, 312,
    313, 314, 315, 318, 322, 324, 329, 332, 334, 335, 338, 339, 344, 347, 348, 350, 351, 352, 353, 354,
    355, 356, 357, 359, 365, 366, 368].contains i

private def haltMask : List Bool :=
  (List.range cert.prog.length).map fun i => [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 35, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
    89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110,
    111, 116, 117, 121, 124, 125, 126, 129, 131, 132, 133, 140, 151, 156, 164, 171, 175, 178, 179, 181,
    187, 188, 190, 192, 193, 196, 198, 206, 207, 208, 220, 230, 231, 235, 236, 238, 241, 243, 244, 246,
    247, 253, 254, 256, 257, 271, 293, 306, 313, 314, 315, 329, 332, 333, 334, 335, 336, 337, 338, 339,
    340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359,
    360, 361, 362, 363, 364, 365, 366, 367, 368].contains i


private def storeFreeMask : List Bool :=
  (List.range cert.prog.length).map fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 50,
    51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76,
    79, 80, 81, 83, 85, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 105, 106, 107, 108, 109, 110,
    111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 127, 128, 129, 130, 131, 134, 135, 136, 137,
    138, 139, 140, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 155, 157, 158, 159, 160,
    161, 162, 163, 165, 166, 167, 169, 170, 171, 172, 173, 176, 178, 179, 180, 182, 183, 184, 185, 186,
    187, 188, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 205, 208, 209, 210, 211,
    212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231,
    232, 233, 234, 236, 241, 242, 243, 244, 245, 246, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257,
    258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 269, 271, 273, 274, 275, 276, 277, 278, 279, 280,
    281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300,
    302, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 318, 322, 324, 329, 332, 334, 335,
    338, 339, 340, 342, 344, 347, 348, 350, 351, 352, 353, 354, 355, 356, 357, 359, 361, 364, 365, 366,
    367, 368].contains i

theorem storeFree_checked : entriesNoSStore cert.prog storeFreeMask = true := by decide +kernel

/-- A run of a store-free tree to the frame's end stores nothing. -/
theorem storeFree {nd : Frame.Run.Node} {f : SFunc} (run : SFunc.RunPrefix cert nd f none)
    (free : f.noSStore storeFreeMask = true) : SpineSStoreP nd (fun _ => False) :=
  run.noSStore_of_tree storeFree_checked free (fun _ h => by cases h)

theorem calm_checked : entriesCalm cert.prog calmMask = true := by decide +kernel

theorem halt_checked : entriesHaltVia cert.prog haltMask = true := by decide +kernel

/-- Close a calm subtree that does not return. -/
theorem halts {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd f endN) (calm : f.calm calmMask = true)
    (halt : f.haltsVia haltMask = true) : Goal F g x nd endN :=
  AtNode.halts calm_checked halt_checked run calm halt

/-- `halts` for any obligations: a calm subtree of this certificate that does not return stores
nothing and sends nothing, so it owes nothing whatever `S` and `C` ask. -/
theorem haltsAt {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd f endN) (calm : f.calm calmMask = true)
    (halt : f.haltsVia haltMask = true) : AtNode F g x S C nd endN :=
  AtNode.halts calm_checked halt_checked run calm halt

/-- Close a calm subtree whose return owes nothing more. -/
theorem calmly {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert nd f endN) (calm : f.calm calmMask = true)
    (after : ∀ mid, endN = some mid → Goal F g x mid none) : Goal F g x nd endN :=
  AtNode.calm calm_checked run calm after

/-! ## The entries and the dispatcher -/

/-- The three transfers. -/
inductive TransferEntry where
  | transferFrom | safeTransferFrom | safeTransferFromData

def TransferEntry.selector : TransferEntry → U256
  | .transferFrom => Bytes.toU256 [0x23, 0xb8, 0x72, 0xdd]
  | .safeTransferFrom => Bytes.toU256 [0x42, 0x84, 0x2e, 0x0e]
  | .safeTransferFromData => Bytes.toU256 [0xb8, 0x8d, 0x4f, 0xde]

private def wrapper : TransferEntry → Nat
  | .transferFrom => 341
  | .safeTransferFrom => 346
  | .safeTransferFromData => 363

def wrapperTree : TransferEntry → SFunc
  | .transferFrom => t_025e_c341
  | .safeTransferFrom => t_0245_c346
  | .safeTransferFromData => t_01f0_c363

private theorem routeExists (e : TransferEntry) :
    Nonempty (SelectorRoute e.selector t_0032_c0 (wrapper e)) := by
  have found : (findSelector e.selector 40 t_0032_c0).map Subtype.val = some (wrapper e) := by
    cases e <;> decide +kernel
  cases routeEq : findSelector e.selector 40 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    have eq : route.val = wrapper e := by
      rw [routeEq, Option.map_some, Option.some.injEq] at found; exact found
    exact ⟨eq ▸ route.property⟩

private theorem wrapperChecked (e : TransferEntry) : cert.prog[(wrapper e)]? = some (wrapperTree e) := by
  cases e <;> rfl

private theorem ne_first (e : TransferEntry) : e.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  cases e <;> decide

/-- **Follow the dispatcher to the selected entry's stub.** A short input follows a calm arm. -/
theorem dispatch (e : TransferEntry) {F g x nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {W : World} (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (body : ∀ nx, SFunc.RunPrefix cert nx (wrapperTree e) none → nx.start.context = ctx →
      nx.start.state.stack = [e.selector] →
      nx.start.state.memory.ByteEq (mem.write 64 (Bytes.toU256 [0x80]).toBytes) →
      nx.start.state.world = W → Goal F g x nx none) : Goal F g x nd none := by
  obtain ⟨route⟩ := routeExists e
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ short _ _ _ _
    exact calmly short (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix (wrapperChecked e) hs hc stack hm hw body
    · intro _ nonzero _ _ _ _ _
      exact (ne_first e (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

/-- `dispatch`, for any obligations. -/
theorem dispatchAt (e : TransferEntry) {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {F g x nd : Frame.Run.Node} {ctx : CallContext}
    {mem : Memory} {W : World} (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (body : ∀ nx, SFunc.RunPrefix cert nx (wrapperTree e) none → nx.start.context = ctx →
      nx.start.state.stack = [e.selector] →
      nx.start.state.memory.ByteEq (mem.write 64 (Bytes.toU256 [0x80]).toBytes) →
      nx.start.state.world = W → AtNode F g x S C nx none) : AtNode F g x S C nd none := by
  obtain ⟨route⟩ := routeExists e
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ short _ _ _ _
    exact AtNode.calm calm_checked short (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix (wrapperChecked e) hs hc stack hm hw body
    · intro _ nonzero _ _ _ _ _
      exact (ne_first e (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim



/-! ## Shared helpers -/

/-- The address validator (`0x0295`): it returns with the caller's stack below its operands, or
reverts. -/
theorem addressCheck {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {arg ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 155 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x02, 0x95] :: arg :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0295_c155] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_02a5_c155] at hs
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)

/-- The ABI word at byte offset `o` of the call data. -/
def argWord (ctx : CallContext) (o : Nat) : U256 := Bytes.toU256 (ctx.calldata.sliceD o 32 0)

/-- The decoder of `(address, address, uint256)` (`0x0ab6`). -/
theorem decode3 {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {size ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 162 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x0a, 0xb6] :: size :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = argWord ctx 68 :: argWord ctx 36 :: argWord ctx 4 :: rest →
      mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[162]? = some t_0ab6_c162 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0ab6_c162] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0ac3_c162] at hs
    repeat step_spine_input
    apply addressCheck hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0ace_c162] at hs
    repeat step_spine_input
    apply addressCheck hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0adb_c162] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)


/-- The free-pointer bump (`0x06ae`): it returns with the stack below its operands, or panics. -/
theorem bumpPointer {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 118 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x06, 0xae] :: a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid m', SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq m' → mid.start.state.world = W →
      Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_06ae_c118] at hs
  repeat step_spine_input
  apply cpsPre_branchTo hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_06eb_c118] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid _ (tail mid he) hc hst hm hw
  · intro nx g' _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact halts hs (by decide +kernel) (by decide +kernel)


/-- The one-word reply decoder (`0x2f8d`): it returns the word read, or reverts. -/
theorem replyWord {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 142 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x8d] :: a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid v, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq mem →
      mid.start.state.world = W → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f8d_c142] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f99_c142] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid _ (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)

/-- The sized reply decoder (`0x2f70`): it returns the word read, or reverts. -/
theorem replySized {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 143 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x70] :: a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid m' v, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq m' →
      mid.start.state.world = W → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f70_c143] at hs
  repeat step_spine_input
  apply bumpPointer hs hc hst hm hw
  intro nx m' hs hc hst hm hw
  dsimp only [t_2f7a_c143] at hs
  repeat step_spine_input
  refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_2f8d_c142] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f99_c142] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid _ _ (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)


/-- The lock check's return (`0x300a`). -/
theorem lockReturn {F g x nd : Frame.Run.Node} {f : SFunc} {ek endN : Option Frame.Run.Node}
    {ctx : CallContext} {v w ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_300a_c30 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: w :: ret :: rest)
    (k : ∀ mid v, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → Goal F g x mid endN)
    (tail : ∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) : Goal F g x nd ek := by
  obtain ⟨_, hm⟩ : ∃ m, nd.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
  obtain ⟨_, hw⟩ : ∃ w, nd.start.state.world = w := ⟨_, rfl⟩
  dsimp only [t_300a_c30] at hs
  repeat step_spine_input
  apply cpsPre_ret hs hc hst hm hw
  intro mid he hc hst _ _
  exact k mid _ (tail mid he) hc hst


/-- The address read (`0x0b3b`): the low 160 bits of the word at the key. -/
theorem readAddress {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {key ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 122 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x0b, 0x3b] :: key :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack =
        ((W.state.get ctx.recipient).storage.get key).toAddress.toU256 :: rest →
      mid.start.state.memory.ByteEq mem → mid.start.state.world = W → Goal F g x mid endN) :
    Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[122]? = some t_0b3b_c122 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0b3b_c122] at hs
  repeat step_spine_input
  rw [ApprovalWalk.stackAddressMask] at hst
  apply cpsPre_ret hs hc hst hm hw
  intro mid he hc hst hm hw
  exact k mid (tail mid he) hc hst hm hw

/-- **The lock check** (`0x2f9c`): a static `exttload` of the manager's lock word; it returns a
flag, or reverts. -/
theorem lockCheck {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {target ret : U256} {rest : List U256}
    (rules : ctx.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd (.callNext 163 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x9c] :: target :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid v, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall (show cert.prog[163]? = some t_2f9c_c163 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f9c_c163] at hs
  repeat step_spine_input
  apply cpsPre_gas hs hc hst hm hw
  intro nx v hs hc hst hm hw
  apply AtNode.staticcall hs hc rules hst hm
  · intro s _ static _ data
    refine ⟨?_, Or.inl static⟩
    rw [data, selector_of_read _ _ (by decide), read4_write_past _ _ _ _ (by decide) (by decide),
      read4_write_self]
    decide +kernel
  · intro nx flag hs hc hst
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_3004_c163] at hs
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst _ _
        exact lockReturn hs hc hst k tail
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3010_c163] at hs
        repeat step_spine_input
        apply cpsPre_returndatasize hs hc hst hm hw
        intro nx v hs hc hst hm hw
        repeat step_spine_input
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_3020_c163] at hs
          repeat step_spine_input
          apply bumpPointer hs hc hst hm hw
          intro nx _ hs hc hst hm hw
          dsimp only [t_2f7a_c163] at hs
          repeat step_spine_input
          apply replyWord hs hc hst hm hw
          intro nx _ hs hc hst hm hw
          dsimp only [t_3029_c163] at hs
          repeat step_spine_input
          refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst _ _
          exact lockReturn hs hc hst k tail
        · intro nx _ hs hc hst hm hw
          dsimp only [t_2f86_c163] at hs
          repeat step_spine_input
          apply cpsPre_returndatasize hs hc hst hm hw
          intro nx _ hs hc hst hm hw
          repeat step_spine_input
          apply replySized hs hc hst hm hw
          intro nx _ _ hs hc hst hm hw
          dsimp only [t_3029_c163] at hs
          repeat step_spine_input
          refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst _ _
          exact lockReturn hs hc hst k tail
    · intro nx _ hs _ _ _ _
      exact halts hs (by decide +kernel) (by decide +kernel)



/-- **A `require`** helper (`JUMPDEST ISZERO PUSH BRANCH`): it returns when its condition is not
zero, and otherwise runs a calm revert. -/
theorem require {F g x nd : Frame.Run.Node} {f rv : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {i : Nat} {bs : Bytes} {hb : bs.length ≤ 32}
    {dest cond ret : U256} {rest : List U256}
    (found : cert.prog[i]? = some (.dest (.next (.plain .iszero) (.next (.push bs hb) (.branch .ret rv)))))
    (calm : rv.calm calmMask = true) (halt : rv.haltsVia haltMask = true)
    (hs : SFunc.RunPrefix cert nd (.callNext i f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: cond :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : cond ≠ 0 → ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq mem →
      mid.start.state.world = W → Goal F g x mid endN) : Goal F g x nd endN := by
  apply AtNode.enterCall found hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k (U256.eqCheck_eq_zero_iff.mp zero) mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact halts hs calm halt


/-- The address mask the code applies. -/
abbrev addrMask : U256 := Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat - Bytes.toU256 [1]

/-- The mask on the right keeps the address bits. -/
theorem maskRight (v : U256) : v.and addrMask = v.toAddress.toU256 := by
  have h := ApprovalWalk.stackAddressMask v
  change addrMask &&& v = _ at h
  rw [WordBits.U256.and_comm] at h
  exact h



/-- A store to the word of `token` under `base` after the check at `g`. -/
theorem tokenStore {F g y : Frame.Run.Node} {token base : U256}
    (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : token = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (allowed : TransferAllowed F.start.context g.start.state.world token)
    (seen : token.toBytes ++ base.toBytes ∈ hashes F) (key : SStoreKey y = keccakTwoWords token base)
    (which : base = 2 ∨ base = 4 ∨
      base = 7 ∧ ((y.start.state.world.state.get F.start.context.recipient).storage.get
        (keccakTwoWords token 9)).toNat % 2 ^ 8 = 0 ∨
      base = 9 ∧ SStoreVal y =
      ((y.start.state.world.state.get F.start.context.recipient).storage.get (SStoreKey y)).and highBytes)
    (inG : y ∈ Frame.Run.spine g.run) : TransferStore F y :=
  Or.inr ⟨g, token, base, gF, inG, allowed, tokArg, seen, key, which⟩

/-- Pass a helper that stores once to `key` and returns (`0x0c0e`, `0x0c56`). -/
theorem storeOnce {F g x nd : Frame.Run.Node} {f t : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {i : Nat} {dest key : U256} {args rest : List U256}
    (found : cert.prog[i]? = some t)
    (hs : SFunc.RunPrefix cert nd (.callNext i f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: key :: args ++ rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (walk : ∀ nx ek, SFunc.RunPrefix cert nx t ek → nx.start.context = ctx →
      nx.start.state.stack = key :: args ++ rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → (∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) →
      Goal F g x nx ek) : Goal F g x nd endN :=
  AtNode.enterCall found hs hc hst hm hw walk

/-- The call data span of `notifyUnsubscribe`: four selector bytes and one word. -/
theorem span36 (p : U256) :
    (p + Bytes.toU256 [4] + Bytes.toU256 [32] - p).toNat = (36 : Nat) := by
  rw [U256.toNat_sub, U256.toNat_add, U256.toNat_add, Nat.lowBits_eq, Nat.lowBits_eq, Nat.lowBits_eq]
  have hp := U256.toNat_lt p
  rw [show (Bytes.toU256 [4]).toNat = 4 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl]
  omega

/-- The end of `_unsubscribe` (`0x31d2`): the `Unsubscription` log, and the return. -/
theorem unsubscribed {F g x nd : Frame.Run.Node} {f : SFunc} {ek : Option Frame.Run.Node}
    {mem : Memory} {W : World} {sub tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_31d2_c31 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = sub :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f none → mid.start.context = F.start.context →
      mid.start.state.stack = rest → Goal F g x mid none)
    (tail : ∀ mid, ek = some mid → SFunc.RunPrefix cert mid f none) : Goal F g x nd ek := by
  dsimp only [t_31d2_c31] at hs
  repeat xfer_step
  apply cpsPre_log (topics := [_, _, _]) hs hc hst rfl hm hw
  intro nx hs hc hst hm hw
  apply cpsPre_ret hs hc hst hm hw
  intro mid he hc hst _ _
  exact k mid (tail mid he) hc hst


/-- After the notification (`0x326f`): drop the flag and finish `_unsubscribe`. -/
theorem afterNotify {F g x nd : Frame.Run.Node} {f : SFunc} {ek : Option Frame.Run.Node}
    {mem : Memory} {W : World} {v sub tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_326f_c32 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = v :: sub :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f none → mid.start.context = F.start.context →
      mid.start.state.stack = rest → Goal F g x mid none)
    (tail : ∀ mid, ek = some mid → SFunc.RunPrefix cert mid f none) : Goal F g x nd ek := by
  dsimp only [t_326f_c32] at hs
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[31]? = some t_31d2_c31 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  exact unsubscribed hs hc hst hm hw k tail

/-- **`_unsubscribe`** (`0x315e`) of `tok`: it stores the record word (only its low byte changes)
and the subscriber word after the check, then may call the subscriber's `notifyUnsubscribe`;
nothing after that call stores. -/
theorem unsubscribe {F g x nd : Frame.Run.Node} {f : SFunc} {mem : Memory} {W : World}
    {tok ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd (.callNext 189 f) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = Bytes.toU256 [0x31, 0x5e] :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (allowed : TransferAllowed F.start.context g.start.state.world tok)
    (free : f.noSStore storeFreeMask = true)
    (k : ∀ mid, SFunc.RunPrefix cert mid f none → mid.start.context = F.start.context →
      mid.start.state.stack = rest → Goal F g x mid none) : Goal F g x nd none := by
  apply AtNode.enterCall (show cert.prog[189]? = some t_315e_c189 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_315e_c189] at hs
  repeat xfer_step
  xfer_hash seen7
  repeat xfer_step
  apply readAddress hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_317b_c189] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3184_c189] at hs
    repeat xfer_step
    dsimp only [List.set] at hst
    xfer_hash seen9
    repeat xfer_step
    apply AtNode.sstoreWorld hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen9
      (by rw [SStoreKey, hst]; rfl)
      (Or.inr (Or.inr (Or.inr ⟨rfl, by
        rw [SStoreVal, SStoreKey, hst, hw]
        exact WordBits.U256.and_comm _ _⟩))) inG)
    intro nx hs hc hst hm infoCleared
    obtain ⟨W1, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    rw [hw] at infoCleared
    have infoLow : ((W1.state.get F.start.context.recipient).storage.get (keccakTwoWords tok 9)).toNat % 2 ^ 8 = 0 := by
      rw [show (Bytes.toU256 [9] : U256) = 9 from rfl] at infoCleared
      rw [infoCleared]
      have hcomm : ∀ v : U256, (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]).and v =
        v.and highBytes := fun v => WordBits.U256.and_comm _ v
      rw [hcomm]
      exact and_highBytes_mod _
    change Goal F g x nx ek
    repeat xfer_step
    xfer_hash seen7'
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw
    intro nx ek' hs hc hst hm hw tail'
    dsimp only [t_0c56_c204] at hs
    repeat xfer_step
    apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen7'
      (by rw [SStoreKey, hst]; rfl) (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hw]; exact infoLow⟩))) inG)
    intro nx hs hc hst hm
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail' nx he
    change Goal F g x nx ek
    clear tail' he
    dsimp only [t_31cb_c189] at hs
    repeat xfer_step
    apply cpsPre_extcodesize hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    repeat xfer_step
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      exact unsubscribed hs hc hst hm hw k tail
    · intro nx _ hs hc hst hm hw
      dsimp only [t_31f8_c189] at hs
      repeat xfer_step
      apply cpsPre_gas hs hc hst hm hw
      intro nx _ hs hc hst hm hw
      repeat xfer_step
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3222_c189] at hs
        repeat xfer_step
        apply cpsPre_extcodesize hs hc hst hm hw
        intro nx _ hs hc hst hm hw
        repeat xfer_step
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_3229_c189] at hs
          obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, hm⟩
          repeat xfer_step
          refine cpsPre_jump (show cert.prog[245]? = some t_3267_c245 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          dsimp only [t_3267_c245] at hs
          repeat xfer_step
          dsimp only [List.set] at hst
          apply AtNode.call hs hc rules hst hm
          · intro _ _ s _ _ cd
            refine ⟨?_, Or.inr (hs.noSStore_of_tree storeFree_checked (by decide +kernel)
              (fun mid he => storeFree (tail mid he) free))⟩
            rw [cd, span36, selector_of_read _ _ (by decide), read4_write_past _ _ _ _ (by decide)
              (by rw [U256.length_toBytes]; decide), read4_write_self]
            decide +kernel
          · intro nx _ hs hc hst
            obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
            obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
            repeat xfer_step
            apply cpsPre_branch hs hc hst hm hw
            · intro nx _ hs hc hst hm hw
              exact afterNotify hs hc hst hm hw k tail
            · intro nx _ hs hc hst hm hw
              dsimp only [t_3275_c245] at hs
              repeat xfer_step
              dsimp only [List.set] at hst
              apply bumpPointer hs hc hst hm hw
              intro nx m' hs hc hst hm hw
              dsimp only [t_050e_c245] at hs
              repeat xfer_step
              apply AtNode.enterCall (show cert.prog[139]? = some t_0656_c139 from rfl) hs hc hst hm hw
              intro nx ek' hs hc hst hm hw tail'
              dsimp only [t_0656_c139] at hs
              repeat xfer_step
              apply cpsPre_branch hs hc hst hm hw
              · intro nx _ hs hc hst hm hw
                dsimp only [t_065f_c139] at hs
                apply cpsPre_ret hs hc hst hm hw
                intro nx he hc hst hm hw
                have hs := tail' nx he
                change Goal F g x nx ek
                clear tail' he
                rw [show t_3283_c245 = .dest (.next (.push [] (by decide)) (.next (.push [0x32, 0x6f]
                  (by decide)) (.jump 32))) from rfl] at hs
                repeat xfer_step
                refine cpsPre_jump (show cert.prog[32]? = some t_326f_c32 from rfl) hs hc hst hm hw ?_
                intro nx hs hc hst hm hw
                exact afterNotify hs hc hst hm hw k tail
              · intro nx _ hs _ _ _ _
                exact halts hs (by decide +kernel) (by decide +kernel)
        · intro nx _ hs _ _ _ _
          exact halts hs (by decide +kernel) (by decide +kernel)
      · intro nx _ hs _ _ _ _
        exact halts hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)

/-- **The stores of `transferFrom`** (`0x0bb4`), after the check. -/
theorem fromStores {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {k toW fromM toM tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0bb4_c121 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = keccakTwoWords k (Bytes.toU256 [3]) :: toW ::
      Bytes.toU256 [0x0c, 0x41] :: fromM :: toM :: tok :: tok :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (seen : k.toBytes ++ (Bytes.toU256 [3]).toBytes ∈ hashes F)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (allowed : TransferAllowed F.start.context W tok) : Goal F g x nd none := by
  rw [← gW] at allowed
  dsimp only [t_0bb4_c121] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨k, seen, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen1
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[124]? = some t_0bf5_c124 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0bf5_c124] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨_, seen1, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen2
  repeat xfer_step
  dsimp only [List.set] at hst
  apply AtNode.enterCall (show cert.prog[168]? = some t_0c0e_c168 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0c0e_c168] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen2
    (by rw [SStoreKey, hst]; rfl) (Or.inl rfl) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_0c41_c124] at hs
  repeat xfer_step
  xfer_hash seen3
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0c56_c204] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen3
    (by rw [SStoreKey, hst]; rfl) (Or.inr (Or.inl rfl)) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_0c7e_c124] at hs
  repeat xfer_step
  apply cpsPre_log (topics := [_, _, _, _]) hs hc hst rfl hm hw
  intro nx hs hc hst hm hw
  repeat xfer_step
  xfer_hash seen4
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[205]? = some t_0cb7_c205 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0cb7_c205] at hs
  repeat xfer_step
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_0cbe_c124] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0cc4_c124] at hs
    repeat xfer_step
    dsimp only [List.set] at hst
    exact unsubscribe rules hs hc hst hm hw gF tokArg allowed (by decide +kernel)
      (fun mid hs _ _ => halts hs (by decide +kernel) (by decide +kernel))

/-- **The authorisation join of `transferFrom`** (`0x0b8d`): with a flag that, if not zero, means
the owner-or-operator check passed, every path stores only after the transfer check. -/
theorem fromAuth {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {cond a toW fromM toM tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0b8d_c12 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = cond :: a :: Bytes.toU256 [0x0b, 0xb4] :: toW ::
      Bytes.toU256 [0x0c, 0x41] :: fromM :: toM :: tok :: tok :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (pass : cond ≠ 0 → ApproveAllowed F.start.context W tok) : Goal F g x nd none := by
  dsimp only [t_0b8d_c12] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0b94_c12] at hs
    repeat xfer_step
    apply require (i := 120) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
    intro passed nx hs hc hst hm hw
    dsimp only [t_0b9d_c12] at hs
    repeat xfer_step
    xfer_hash seen
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[121]? = some t_0bb4_c121 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [List.set] at hst
    exact fromStores rules hs hc hst hm hw seen gW gF tokArg (Or.inl (pass passed))
  · intro nx zero hs hc hst hm hw
    dsimp only [t_0ccd_c12] at hs
    repeat xfer_step
    xfer_hash seen0
    repeat xfer_step
    apply readAddress hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0b48_c12] at hs
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[123]? = some t_0ce9_c123 from rfl) hs hc hst hm hw
    intro nx ek hs hc hst hm hw tail
    dsimp only [t_0ce9_c123] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[203]? = some t_0b94_c203 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_0b94_c203] at hs
    repeat xfer_step
    apply require (i := 120) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
    intro passed nx hs hc hst hm hw
    dsimp only [t_0b9d_c203] at hs
    repeat xfer_step
    xfer_hash seen
    repeat xfer_step
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail nx he
    change Goal F g x nx none
    clear tail he
    dsimp only [List.set] at hst
    refine fromStores rules (by exact (show t_0bb4_c12 = t_0bb4_c121 from rfl) ▸ hs) hc hst hm hw seen gW gF tokArg
      (Or.inr ?_)
    have h := U256.eqCheck_ne_zero_iff.mp passed
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))

theorem fromGuard {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {fromW toW tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0b1f_c82 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = fromW :: toW :: tok :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0)) : Goal F g x nd none := by
  dsimp only [t_0b1f_c82] at hs
  repeat xfer_step
  xfer_hash seen0
  repeat xfer_step
  apply readAddress hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_0b48_c82] at hs
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[164]? = some t_0b54_c164 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0b54_c164] at hs
  repeat xfer_step
  clear seen0
  apply require (i := 232) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  intro fromOk nx hs hc hst hm hw
  dsimp only [t_0b6a_c164] at hs
  repeat xfer_step
  apply require (i := 233) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  intro _ nx hs hc hst hm hw
  dsimp only [t_0b83_c164] at hs
  repeat xfer_step
  dsimp only [List.set] at hst
  have owner : fromW.toAddress = loadedOwner F.start.context W tok := by
    have h := U256.eqCheck_ne_zero_iff.mp fromOk
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, maskRight] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    refine fromAuth rules hs hc hst hm hw gW gF tokArg (fun eq => Or.inl ?_)
    have h := U256.eqCheck_ne_zero_iff.mp eq
    rw [maskRight] at h
    rw [← owner]
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0cf2_c164] at hs
    repeat xfer_step
    xfer_hash seen1
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[234]? = some t_0d15_c234 from rfl) hs hc hst hm hw
    intro nx ek hs hc hst hm hw tail
    dsimp only [t_0d15_c234] at hs
    repeat xfer_step
    xfer_hash seen2
    repeat xfer_step
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail nx he
    change Goal F g x nx none
    clear tail he seen1 seen2
    dsimp only [t_0cb7_c164] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[235]? = some t_0d2b_c235 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_0d2b_c235] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[12]? = some t_0b8d_c12 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine fromAuth rules hs hc hst hm hw gW gF tokArg (fun flag => Or.inr ?_)
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, ApprovalWalk.stackAddressMask, owner,
      show Bytes.toU256 [5] = (5 : U256) from rfl] at flag
    change (Bytes.toU256 [255]) &&& _ ≠ 0 at flag
    rw [WordBits.U256.and_comm] at flag
    exact flag




/-! ## The `transferFrom` entry -/

/-- **`transferFrom`** from its wrapper (`0x025e`): the call-value and decoding checks, the lock
read, then the transfer body from the node after the read. -/
theorem transferFrom_body {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_025e_c341 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.transferFrom.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    Goal F F x nd none := by
  dsimp only [t_025e_c341] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[82]? = some t_0ae2_c82 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0ae2_c82] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0ae8_c82] at hs
    repeat step_spine_input
    apply decode3 hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0af0_c82] at hs
    repeat step_spine_input
    apply lockCheck rules hs hc hst hm hw
    intro nx _ hs hc hst
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    dsimp only [t_0b1a_c82] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      apply AtNode.from
      intro loc
      dsimp only [List.set] at hst
      exact fromGuard rules hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl
    · intro nx _ hs _ _ _ _
      exact halts hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk

import Blanc.Lift.UniswapV4.PoolManager.PositionWriteSlice
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-!
# Slice 1 (`modifyLiquidity`) in the hashed-prefix kit: bitmap stores hash their word

Slice 1 (`PositionWriteSlice.lean`) attributes every `SSTORE` of a stopping `modifyLiquidity`
frame to a position word, a tick word, a bitmap word `tickBitmapSlot pSlot wordPos`, or the pool
liquidity word, but names the bitmap word without saying its preimage was hashed. This module
re-walks the path from the dispatcher `c0` to `flipTick` (`c170`) in the hashed-prefix CPS kit
(`Blanc/Lift/SpineHashes.lean`), with an `SSTORE` obligation over the hashed prefix, and records
at `c170`'s store that the bitmap word's preimage `wordPos ‖ pSlot + 5` was hashed (by the
`KECCAK256` a few steps before it). Off-path callees keep their `SpineSeg` specifications, carried
over by `spineSegH_of_seg`.

* `NodeOb.ofStore S`: the obligation `S H w` at `SSTORE` nodes only.
* `spineSegH_of_seg`, `spineSegH_of_segNone`: a `SpineSeg` walk whose stores meet `S` against
  every prefix gives the hashed-prefix walk, using spine-index uniqueness for a returning segment.
* `cpsH_callNextS`, `cpsH_callNextOld`: internal calls with a hashed-prefix or `SpineSeg` callee.
* `ModifyLiquidityWriteSlotH`: slice 1's attribution with the bitmap preimage hashed.
* `modifyLiquidity_spine_hist`: every store of a stopping `modifyLiquidity` spine meets it against
  the bytes the spine hashed before the store.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-! ### The store-only obligation and its bridges from `SpineSeg` -/

/-- The obligation `S H w` at every `SSTORE` node, and none at `TSTORE`, call or finish nodes. -/
def NodeOb.ofStore (S : List Bytes → Frame.Run.Node → Prop) : NodeOb where
  sstore := S

/-- The byte strings a list of nodes hashes, in order. -/
def nodesHash (l : List Frame.Run.Node) : List Bytes := l.flatMap nodeHash

theorem histOk_append {O : NodeOb} :
    ∀ {H : List Bytes} {l₁ l₂ : List Frame.Run.Node},
      HistOk O H l₁ → HistOk O (H ++ nodesHash l₁) l₂ → HistOk O H (l₁ ++ l₂)
  | H, [], l₂, _, h₂ => by simpa only [nodesHash, List.flatMap_nil, List.append_nil, List.nil_append] using h₂
  | H, w :: ws, l₂, h₁, h₂ => by
    refine ⟨h₁.1, histOk_append h₁.2 ?_⟩
    simpa only [nodesHash, List.flatMap_cons, List.append_assoc] using h₂

/-- Stores meeting `S` against every prefix make any list meet `NodeOb.ofStore S`. -/
theorem histOk_ofStore {S : List Bytes → Frame.Run.Node → Prop} :
    ∀ {H : List Bytes} {l : List Frame.Run.Node},
      (∀ w ∈ l, IsSStoreNode w → ∀ Hx, S Hx w) → HistOk (NodeOb.ofStore S) H l
  | _, [], _ => trivial
  | H, w :: _, h =>
    ⟨⟨fun hs => h w List.mem_cons_self hs H, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩,
      histOk_ofStore fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- The store predicate a `SpineSeg` callee meets for the bridge: on the returned node's spine, or
meeting `S` against every prefix. -/
def SegP (S : List Bytes → Frame.Run.Node → Prop) (endN : Option Frame.Run.Node) :
    Frame.Run.Node → Prop :=
  fun w => (∃ mid, endN = some mid ∧ w ∈ Frame.Run.spine mid.run) ∨ ∀ Hx, S Hx w

/-- **From a `SpineSeg` walk to a hashed-prefix walk**: a segment whose stores meet `SegP S` (off
the returned node's spine, `S` against every prefix) meets `NodeOb.ofStore S`. -/
theorem spineSegH_of_seg {S : List Bytes → Frame.Run.Node → Prop} {c : Cert} {nd : Frame.Run.Node}
    {g : SFunc} {endN : Option Frame.Run.Node} {Q : Frame.Run.Node → Prop} {H : List Bytes}
    (hs : SFunc.RunSpine c nd g endN) (h : SpineSeg (SegP S endN) Q nd endN) :
    SpineSegH (NodeOb.ofStore S) (fun _ => Q) H nd endN := by
  cases endN with
  | none =>
    refine ⟨[], fun _ => histOk_ofStore fun w hw hst => ?_, fun _ hm => by cases hm⟩
    rcases h.spineSStore w hw hst with ⟨_, hm, _⟩ | hS
    · cases hm
    · exact hS
  | some mid =>
    have hall := h.1 fun m hm w hw _ => by cases hm; exact .inl ⟨_, rfl, hw⟩
    have start : (⟨some nd⟩ : SpineOrigin).At nd := fun root hr => by
      cases Option.some.inj hr; exact List.suffix_rfl
    obtain ⟨pre, eq⟩ := hs.returnAt start nd rfl
    have hpre : ∀ w ∈ pre, IsSStoreNode w → ∀ Hx, S Hx w := by
      intro w hw hst
      have hwn : w ∈ Frame.Run.spine nd.run := eq ▸ List.mem_append_left _ hw
      rcases hall w hwn hst with ⟨m, hm, hwm⟩ | hS
      · cases Option.some.inj hm
        exfalso
        obtain ⟨i, hi, atI⟩ := List.getElem_of_mem hw
        obtain ⟨j, hj, atJ⟩ := List.getElem_of_mem hwm
        have left : (Frame.Run.spine nd.run)[i]? = some w := by
          rw [← eq, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, atI]
        have right : (Frame.Run.spine nd.run)[pre.length + j]? = some w := by
          rw [← eq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem hj, atJ]
        have := spine_index_unique nd.run left right
        omega
      · exact hS
    refine ⟨H ++ nodesHash pre, fun hend => ?_, fun m hm => ?_⟩
    · unfold SpineHist
      rw [← eq]
      exact histOk_append (histOk_ofStore hpre) (hend mid rfl)
    · cases Option.some.inj hm
      exact h.2 _ rfl

/-- A whole-spine `SpineSeg` walk whose stores meet `S` against every prefix. -/
theorem spineSegH_of_segNone {S : List Bytes → Frame.Run.Node → Prop} {nd : Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {Q' : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    (h : SpineSeg (fun w => ∀ Hx, S Hx w) Q nd none) :
    SpineSegH (NodeOb.ofStore S) Q' H nd none :=
  ⟨[], fun _ => histOk_ofStore fun w hw hst => h.spineSStore w hw hst, fun _ hm => by cases hm⟩

/-! ### Steps for the store-only obligation -/

section Steps

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {S : List Bytes → Frame.Run.Node → Prop} {Q : List Bytes → Frame.Run.Node → Prop}
  {H : List Bytes} {ctx : CallContext} {mem : Memory}

/-- `SSTORE` under `NodeOb.ofStore S`: every store node with this key meets `S H`. -/
theorem cpsH_sstoreS {slot val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = slot :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hp : ∀ w, IsSStoreNode w → SStoreKey w = slot → S H w)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH (NodeOb.ofStore S) Q H nx endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN := by
  have ho : S H nd := by
    cases hs with
    | next hop hrun hpn hstep _ =>
      obtain ⟨hss, key, _, _, hst0, hkey, _⟩ := isSStore_of_runSpine_sstore hop hrun hpn hstep
      rw [hst] at hst0
      obtain ⟨rfl, -⟩ := List.cons.inj hst0
      exact hp nd hss hkey
  exact cpsH_sstore hs hctx hst hmem ho k

/-- `SSTORE` whose store obligation holds against every prefix. -/
theorem cpsH_sstoreF {slot val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = slot :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hp : ∀ w, IsSStoreNode w → SStoreKey w = slot → ∀ Hx, S Hx w)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH (NodeOb.ofStore S) Q H nx endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN :=
  cpsH_sstoreS hs hctx hst hmem (fun w hw hk => hp w hw hk H) k

private theorem cpsH_sstore_at {slot val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = slot :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hp : IsSStoreNode nd → SStoreKey nd = slot → S H nd)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH (NodeOb.ofStore S) Q H nx endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN := by
  have store : IsSStoreNode nd := by
    cases hs with
    | next hop run next step _ => exact (isSStore_of_runSpine_sstore hop run next step).1
  exact cpsH_sstore hs hctx hst hmem (hp store (by simp only [SStoreKey, hst, List.headD_cons])) k

/-- `TSTORE` carries no obligation under `NodeOb.ofStore S`. -/
theorem cpsH_tstoreS {tkey val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .tstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = tkey :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH (NodeOb.ofStore S) Q H nx endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem'⟩ := step_tstore hst hrun
    have hc' := (Blanc.Lift.parentNext_context hpn).1.trans hctx
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .tstore)) := hop
    have hnh : nodeHash nd = [] := nodeHash_of_ne (by rw [hop']; intro h; cases h)
    have hat : (NodeOb.ofStore S).At H nd := by
      refine ⟨fun hss => ?_, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
      rw [hss.1] at hop'; cases hop'
    exact SpineSegH.cons hpn hat
      (by rw [hnh, List.append_nil]; exact k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

/-- **An internal call with a hashed-prefix callee**: the callee's segment meets `O` from the
call's prefix, and the caller continues from whatever prefix the callee returns with. -/
theorem cpsH_callNextS {O : NodeOb} {kIdx : Nat} {Qk : Frame.Run.Node → Frame.Run.Node → Prop}
    {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hcallee : ∀ nx g endK, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      ∀ {Hn : List Bytes}, SpineSegH O (fun _ => Qk nx) Hn nx endK)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid →
      SFunc.RunSpine c mid f endN → ∀ Hm : List Bytes, SpineSegH O Q Hm mid endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    have hc' := (Blanc.Lift.parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq (PopBurn.memory_eq pb) hmem
    have hc := (hcallee _ _ none hg hs' hc' hst1 hm1 (Hn := H)).spineHist
    exact ⟨H, fun _ => spineHist_cons_quiet hpn (quietH_jump hop) hc, fun _ hm => by cases hm⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (Blanc.Lift.parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq (PopBurn.memory_eq pb) hmem
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨Hk, k1, k2⟩ := hcallee _ _ (some mid) hg hs1 hc' hst1 hm1 (Hn := H)
    obtain ⟨Hm, h1, h2⟩ := hcont _ mid e he hc' hst1 hm1 hstk' hmctx (k2 _ rfl) hs2 Hk
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (k1 fun m hm => by cases hm; exact h1 hend), h2⟩

/-- **An internal call with a `SpineSeg` callee** whose stores meet `SegP S`. -/
theorem cpsH_callNextOld {kIdx : Nat} {Qk : Frame.Run.Node → Frame.Run.Node → Prop}
    {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hcallee : ∀ nx g endK, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg (SegP S endK) (Qk nx) nx endK)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid →
      SFunc.RunSpine c mid f endN → ∀ Hm : List Bytes, SpineSegH (NodeOb.ofStore S) Q Hm mid endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN :=
  cpsH_callNextS hs hctx hst hmem
    (fun nx g endK hg hs' hc' hst' hm' => spineSegH_of_seg hs' (hcallee nx g endK hg hs' hc' hst' hm'))
    hcont

end Steps

/-! ### Certificate-specific steps -/

open private spineSeg_of_noSStore from Blanc.Lift.UniswapV4.PoolManager.PositionWriteSlice

theorem spineSegH_of_noSStore {nd : Frame.Run.Node} {f : SFunc}
    {S : List Bytes → Frame.Run.Node → Prop} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    (hf : SFunc.noSStore noSStoreMask f = true) (hs : SFunc.RunSpine cert nd f none) :
    SpineSegH (NodeOb.ofStore S) Q H nd none :=
  spineSegH_of_segNone (Q := fun _ => False) (spineSeg_of_noSStore hf hs)

theorem cpsH_callNext_noSStore_noMem_0 {nd : Frame.Run.Node} {kIdx frameLen : Nat} {g : SFunc}
    {f : SFunc} {endN : Option Frame.Run.Node} {S : List Bytes → Frame.Run.Node → Prop}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {d : U256} {rest post : List U256} {mem : Memory}
    (hg : cert.prog[kIdx]? = some g)
    (hsh : entryShapeOk kIdx frameLen 0 = true)
    (hns : noSStoreMask.getD kIdx false = true)
    (hnw : noMemWriteOnRetMask.getD kIdx false = true)
    (hdrop : rest.drop frameLen = post)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = post → nx.start.state.memory.ByteEq mem →
      ∀ Hm : List Bytes, SpineSegH (NodeOb.ofStore S) Q Hm nx endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN := by
  refine cpsH_callNextOld (Qk := fun nx mid => mid.start.state.memory.ByteEq nx.start.state.memory)
    hs hctx hst hmem
    (fun nx g' endK hg' hs' _ _ _ => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact spineSeg_of_noSStoreEntry hns hg hs' fun mid hm => by
        cases hm
        exact mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs')
    (fun nx mid e he _ _ hm1 hstk hmctx hqk hs2 _ => ?_)
  obtain ⟨hflen, hrets⟩ := entryShape_of_ok hsh he
  obtain ⟨S1, hS1len, hS1eq⟩ := hstk
  rw [hrets, List.length_eq_zero_iff] at hS1len
  subst hS1len
  rw [List.nil_append, hflen, hdrop] at hS1eq
  exact k mid hs2 hmctx hS1eq (Memory.byteEq_trans hqk hm1) _

theorem cpsH_callNext_noSStore_noMem_1 {nd : Frame.Run.Node} {kIdx frameLen : Nat} {g : SFunc}
    {f : SFunc} {endN : Option Frame.Run.Node} {S : List Bytes → Frame.Run.Node → Prop}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {d : U256} {rest post : List U256} {mem : Memory}
    (hg : cert.prog[kIdx]? = some g)
    (hsh : entryShapeOk kIdx frameLen 1 = true)
    (hns : noSStoreMask.getD kIdx false = true)
    (hnw : noMemWriteOnRetMask.getD kIdx false = true)
    (hdrop : rest.drop frameLen = post)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx rv, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rv :: post → nx.start.state.memory.ByteEq mem →
      ∀ Hm : List Bytes, SpineSegH (NodeOb.ofStore S) Q Hm nx endN) :
    SpineSegH (NodeOb.ofStore S) Q H nd endN := by
  refine cpsH_callNextOld (Qk := fun nx mid => mid.start.state.memory.ByteEq nx.start.state.memory)
    hs hctx hst hmem
    (fun nx g' endK hg' hs' _ _ _ => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact spineSeg_of_noSStoreEntry hns hg hs' fun mid hm => by
        cases hm
        exact mem_byteEq_of_noMemWriteOnRetEntry hnw hg hs')
    (fun nx mid e he _ _ hm1 hstk hmctx hqk hs2 _ => ?_)
  obtain ⟨hflen, hrets⟩ := entryShape_of_ok hsh he
  obtain ⟨S1, hS1len, hS1eq⟩ := hstk
  rw [hrets] at hS1len
  rcases S1 with _ | ⟨rv, _ | _⟩
  · cases hS1len
  · rw [List.singleton_append, hflen, hdrop] at hS1eq
    exact k mid rv hs2 hmctx hS1eq (Memory.byteEq_trans hqk hm1) _
  · cases hS1len

/-- Steps one straight-line instruction (and `SLOAD`, `TLOAD`, `TSTORE`, `KECCAK256`,
`CALLDATACOPY`) in the store-only hashed-prefix kit. -/
syntax "step_mh" : tactic

open Lean in
macro_rules
  | `(tactic| step_mh) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_h
      | (apply cpsH_tstoreS $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm))

/-- Repeats `step_mh` until a branch, call, jump, `SSTORE`/`LOG`, or exit. -/
macro "step_mh_all" : tactic => `(tactic| repeat step_mh)

/-- Like `step_mh`, but stops at `MSTORE`. -/
syntax "step_mh_nom" : tactic

open Lean in
macro_rules
  | `(tactic| step_mh_nom) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_h_nom
      | (apply cpsH_keccak256 $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_calldatacopy $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm)
      | (apply cpsH_sload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cpsH_tload $hs $hc $hst $hm; intro $nx _ $hs $hc $hst $hm)
      | (apply cpsH_tstoreS $hs $hc $hst $hm; intro $nx $hs $hc $hst $hm))

/-- Repeats `step_mh_nom` until `MSTORE` or a control-flow boundary. -/
macro "step_mh_nom_all" : tactic => `(tactic| repeat step_mh_nom)

/-! ### `c170` (`flipTick`): the store follows the hash of its word -/

theorem c170H_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {pSlot tick tickSpacing retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_410c_c170 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = (pSlot + 5) :: tick :: tickSpacing :: retAddr :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w) :
    SpineSegH (NodeOb.ofStore S)
      (fun _ mid =>
        mid.start.state.stack = rest ∧
          ∀ j, 0x40 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j)
      H nd endN := by
  dsimp only [t_410c_c170] at hs
  apply cpsH_dest hs hctx hst hmem; intro nx hs hc hst hm
  apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
  apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
  apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
  apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
  apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
  apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_411e_c170] at hs
    apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_binary_shift (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_keccak256 hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_binary_shift (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_sload hs hc hst hm; intro nx sval hs hc hst hm
    apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
    refine cpsH_sstoreS hs hc hst hm ?_ ?_
    rotate_left
    · intro nx hs hc hst hm
      apply cpsH_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨hst', fun j hj => ?_⟩
      rw [hm' j]
      have h32 : 0x20 + (pSlot + 5).toBytes.length ≤ j := by
        rw [U256.length_toBytes]; omega
      rw [show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl, show (Bytes.toU256 []).toNat = 0 from rfl]
      rw [Memory.byteAt_write_of_ge h32]
      exact Memory.byteAt_write_of_ge (index := 0) (by rw [U256.length_toBytes]; omega)
    · intro w hwst hkey
      have hrd : ∀ (M : Memory) (wp : U256), M.wordAt 0 = wp → M.wordAt (0 + 32) = pSlot + 5 →
          (M.read 0 64).1 = wp.toBytes ++ (pSlot + 5).toBytes :=
        fun M _ h0 h1 => Memory.read_two_words_eq M 0 h0 h1
      refine hbitmap
        ((((Bytes.toU256 [2]).signextend tick).sdiv
            ((Bytes.toU256 [2]).signextend tickSpacing)).arithmeticShiftRight 8)
        w hwst ?_ _ ?_
      · rw [hkey]
        rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl,
          show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl,
          show (Bytes.toU256 [0x08]).toNat = 8 from rfl,
          show (Bytes.toU256 []).toNat = 0 from rfl]
        rw [show (0x40 : Nat) = 64 from rfl]
        refine congrArg keccakBytes (hrd _ _ ?_ ?_)
        · rw [Memory.wordAt_write_disjoint _ 0 0x20 _ (Or.inr (by omega)),
            Memory.wordAt_write_self]
        · rw [show (0x20 : Nat) = 0 + 32 from rfl]
          exact Memory.wordAt_write_self _ 0x20 _
      · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
        rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl,
          show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl,
          show (Bytes.toU256 [0x08]).toNat = 8 from rfl,
          show (Bytes.toU256 []).toNat = 0 from rfl]
        rw [show (0x40 : Nat) = 64 from rfl]
        refine (hrd _ _ ?_ ?_).symm
        · rw [Memory.wordAt_write_disjoint _ 0 0x20 _ (Or.inr (by omega)),
            Memory.wordAt_write_self]
        · rw [show (0x20 : Nat) = 0 + 32 from rfl]
          exact Memory.wordAt_write_self _ 0x20 _
  · intro nx _ hs hc hst hm
    dsimp only [t_413a_c170] at hs
    apply cpsH_dest hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_mload hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_swap hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_push hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_dup hs hc hst rfl hm; intro nx hs hc hst hm
    apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_mstore hs hc hst hm; intro nx hs hc hst hm
    apply cpsH_binary (by decide) rfl hs hc hst hm; intro nx hs hc hst hm
    cases endN with
    | none => exact cpsH_last_revert hs
    | some _ => exact False.elim (cps_last_some_false hs)

/-! ### The path from the dispatcher to `c170` -/

open private toNat_add_byte_of_lt toNat_byte_add_of_lt toNat_add_const_of_le toNat_sub_sub_20
  wordAt_eq_of_ge40 wordAt_of_mstore_disjoint wordAt_of_mstore_self tickWord_0 tickWord_1 tickWord_2
  c17_spec from Blanc.Lift.UniswapV4.PoolManager.PositionWriteSlice

private theorem c29H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1c5f_c29 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lt : deltaPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have hd40 : (deltaPtr + Bytes.toU256 [0x40]).toNat = deltaPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt deltaPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  dsimp only [t_1c5f_c29] at hs
  step_mh_all
  rw [hd40] at hst
  apply cpsH_branchTo hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1c6a_c29] at hs
    step_mh_all
    have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
    have h5n : Bytes.toU256 [0x05] = (5 : U256) := rfl
    rw [h80n, hpSlot, h5n] at hst
    refine cpsH_callNextS
      (Qk := fun _ mid =>
        mid.start.state.stack =
          (u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
            tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest) ∧
        ∀ j, 0x40 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[170]? = some t_410c_c170 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c170H_spec hs' hc' hst' hm' hbitmap)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 _ => ?_
    obtain ⟨hst', hmem'⟩ := hq
    have hpSlot' : mid.start.state.memory.wordAt 0x80 = pSlot :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpSlot
    have hpfmp' : mid.start.state.memory.wordAt 0x40 = pFmp :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpfmp
    have hown' : mid.start.state.memory.wordAt posParamsPtr.toNat = owner.toU256 :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hown
    have hsalt' : mid.start.state.memory.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hsalt
    have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
    have hc := hmctx
    have hs := hs2
    have hst := hst'
    dsimp only [t_1c80_c29] at hs
    step_mh_all
    refine cpsH_jump hs hc hst hm fun nx'' g' hg' hs' hc' hst'' hm'' => ?_
    rw [show cert.prog[17]? = some t_165a_c17 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact spineSegH_of_segNone <| c17_spec hs' hc' hst'' hm'' hpSlot' hpfmp' hpfmp_lo hpfmp_hi hown' hsalt' hpos_lo hpos_lt
      hposW htickL htickU hpool
  · intro nx g _ hg hs hc hst hm
    rw [show cert.prog[17]? = some t_165a_c17 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact spineSegH_of_segNone <| c17_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
      hposW htickL htickU hpool

private theorem c28H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1c58_c28 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lt : deltaPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  dsimp only [t_1c58_c28] at hs
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c29H_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt hdelta_lt
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1c85_c28] at hs
    step_mh_all
    have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
    have h5n : Bytes.toU256 [0x05] = (5 : U256) := rfl
    rw [h80n, hpSlot, h5n] at hst
    refine cpsH_callNextS
      (Qk := fun _ mid =>
        mid.start.state.stack =
          (u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
            tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest) ∧
        ∀ j, 0x40 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[170]? = some t_410c_c170 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c170H_spec hs' hc' hst' hm' hbitmap)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 _ => ?_
    obtain ⟨hst', hmem'⟩ := hq
    have hpSlot' : mid.start.state.memory.wordAt 0x80 = pSlot :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpSlot
    have hpfmp' : mid.start.state.memory.wordAt 0x40 = pFmp :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hpfmp
    have hown' : mid.start.state.memory.wordAt posParamsPtr.toNat = owner.toU256 :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hown
    have hsalt' : mid.start.state.memory.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
      (wordAt_eq_of_ge40 hmem' (by omega)).trans hsalt
    have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
    have hc := hmctx
    have hs := hs2
    have hst := hst'
    dsimp only [t_1c9c_c28] at hs
    step_mh_all
    refine cpsH_jump hs hc hst hm fun nx'' g' hg' hs' hc' hst'' hm'' => ?_
    rw [show cert.prog[29]? = some t_1c5f_c29 from rfl] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    exact c29H_spec hs' hc' hst'' hm'' hpSlot' hpfmp' hpfmp_lo hpfmp_hi hown' hsalt' hpos_lo
      hpos_lt hdelta_lt hposW htickL htickU hbitmap hpool

private theorem c27_t1ca1H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1ca1_c27 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x40 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lt : deltaPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  dsimp only [t_1ca1_c27] at hs
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1d20_c27] at hs
    step_mh_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ hs _ _ _
      exact spineSegH_of_noSStore (by decide +kernel) hs
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[28]? = some t_1c58_c28 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c28H_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
        hdelta_lt hposW htickL htickU hbitmap hpool
  · intro nx _ hs _ _ _
    exact spineSegH_of_noSStore (by decide +kernel) hs

private theorem c27H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {sval rv161U isFlipU u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower
      keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1bdc_c27 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      sval :: rv161U :: (tickSlot pSlot tickUpper) :: isFlipU :: u0 :: paramsPtr :: poolId ::
        deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 :: tickLower :: keyPtr ::
        posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have hd60 : (deltaPtr + Bytes.toU256 [0x60]).toNat = deltaPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt deltaPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have hd40 : (deltaPtr + Bytes.toU256 [0x40]).toNat = deltaPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt deltaPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  dsimp only [t_1bdc_c27] at hs
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1c25_c27] at hs
    step_mh_all
    apply cpsH_sstore_at hs hc hst hm (fun hw hkey =>
      htickU 0 _ hw (hkey.trans (tickWord_0 pSlot tickUpper)) (tickStoreKind.packedUpper hs) _)
    intro nx hs hc hst hm
    step_mh_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    rw [hd60] at hm1
    step_mh_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    rw [hd40] at hm2
    step_mh_nom_all
    have hm2_80 : m2.wordAt 0x80 = pSlot :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hpSlot)
    have hm2_40 : m2.wordAt 0x40 = pFmp :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hpfmp)
    have hm2_own : m2.wordAt posParamsPtr.toNat = owner.toU256 :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hown)
    have hm2_salt : m2.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
      (wordAt_of_mstore_disjoint hm2 (Or.inr (by omega))).trans
        ((wordAt_of_mstore_disjoint hm1 (Or.inr (by omega))).trans hsalt)
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c28H_spec hs hc hst hm hm2_80 hm2_40 hpfmp_lo hpfmp_hi hm2_own hm2_salt
        (by omega) hpos_lt (by omega) hposW htickL htickU hbitmap hpool
    · intro nx _ hs hc hst hm
      exact c27_t1ca1H_spec hs hc hst hm hm2_80 hm2_40 hpfmp_lo hpfmp_hi hm2_own hm2_salt
        (by omega) hpos_lt (by omega) hposW htickL htickU hbitmap hpool
  · intro nx _ hs _ _ _
    exact spineSegH_of_noSStore (by decide +kernel) hs

private theorem c26_t1bbcH_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {rv161U oldW0 tickUpperSlot sval u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160
      tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1bbc_c26 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      rv161U :: oldW0 :: tickUpperSlot :: sval :: u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff ::
        hdLen :: tickUpper :: liq160 :: tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (htickU_eq : tickUpperSlot = tickSlot pSlot tickUpper)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  subst htickU_eq
  dsimp only [t_1bbc_c26] at hs
  step_mh_all
  norm_stack hst
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c27H_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
      hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1dc1_c26] at hs
    step_mh_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_1dd2_c26] at hs
      step_mh_all
      apply cpsH_sstoreF hs hc hst hm (fun w hw hkey =>
        htickU 1 w hw (hkey.trans (tickWord_1 pSlot tickUpper)) (.inl (by decide)))
      intro nx hs hc hst hm
      step_mh_all
      apply cpsH_sstoreF hs hc hst hm (fun w hw hkey =>
        htickU 2 w hw (hkey.trans (tickWord_2 pSlot tickUpper)) (.inl (by decide)))
      intro nx hs hc hst hm
      step_mh_all
      refine cpsH_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
      rw [show cert.prog[27]? = some t_1bdc_c27 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c27H_spec hs' hc' hst' hm' hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
        hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[27]? = some t_1bdc_c27 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c27H_spec hs hc hst hm hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt hpos_lo hpos_lt
        hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool

private theorem c26H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {liq160 sval u2 tickLowerSlot liqBeforeL isFlipL pSlot4 u6 paramsPtr poolId deltaPtr
      hdOff hdLen tickUpper liq160' tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1b70_c26 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      liq160 :: sval :: u2 :: tickLowerSlot :: liqBeforeL :: isFlipL :: pSlot4 :: u6 ::
        paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160' ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (htickL_eq : tickLowerSlot = tickSlot pSlot tickLower)
    (hp4_eq : pSlot4 = pSlot + Bytes.toU256 [0x04])
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  subst htickL_eq hp4_eq
  have hpow : (2 : Nat) ^ 64 + 0x100 < 2 ^ 256 := by decide
  have hd20 : (deltaPtr + Bytes.toU256 [0x20]).toNat = deltaPtr.toNat + 0x20 :=
    toNat_add_byte_of_lt deltaPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1b70_c26] at hs
  step_mh_all
  norm_stack hst
  refine cpsH_callNext_noSStore_noMem_1 (kIdx := 169) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv169 hs hc hst hm _ => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1b7e_c26] at hs
  step_mh_all
  norm_stack hst
  apply cpsH_sstore_at hs hc hst hm (fun hw hkey =>
    htickL 0 _ hw (hkey.trans (tickWord_0 pSlot tickLower)) (tickStoreKind.packedLower hs) _)
  intro nx hs hc hst hm
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  rw [hd20] at hm1
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  step_mh_nom_all
  rw [h0n] at hm3 hst
  rw [h20n] at hm4
  rw [h40n] at hst
  have htu : keccakBytes (m4.read 0 0x40).1 = tickSlot pSlot tickUpper := by
    rw [tickSlot]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)), wordAt_of_mstore_self hm3]
      rfl
    · rw [show (0 + 32 : Nat) = 0x20 from rfl, wordAt_of_mstore_self hm4]
      rfl
  have hm4_words : m4.wordAt 0x80 = pSlot ∧ m4.wordAt 0x40 = pFmp ∧
      m4.wordAt posParamsPtr.toNat = owner.toU256 ∧
      m4.wordAt (posParamsPtr.toNat + 0xa0) = salt := by
    have hpre : ∀ (ma mb : Memory) {addr : Nat} {val : U256},
        mb.ByteEq (ma.write addr val.toBytes) →
        (addr + 32 ≤ 0x80 ∨ 0x80 + 32 ≤ addr) →
        (addr + 32 ≤ 0x40 ∨ 0x40 + 32 ≤ addr) →
        (addr + 32 ≤ posParamsPtr.toNat ∨ posParamsPtr.toNat + 32 ≤ addr) →
        (addr + 32 ≤ posParamsPtr.toNat + 0xa0 ∨ posParamsPtr.toNat + 0xa0 + 32 ≤ addr) →
        (ma.wordAt 0x80 = pSlot ∧ ma.wordAt 0x40 = pFmp ∧
          ma.wordAt posParamsPtr.toNat = owner.toU256 ∧
          ma.wordAt (posParamsPtr.toNat + 0xa0) = salt) →
        (mb.wordAt 0x80 = pSlot ∧ mb.wordAt 0x40 = pFmp ∧
          mb.wordAt posParamsPtr.toNat = owner.toU256 ∧
          mb.wordAt (posParamsPtr.toNat + 0xa0) = salt) := by
      intro ma mb addr val hmb h1 h2 h3 h4 ⟨pa, pb, pc, pd⟩
      exact ⟨(wordAt_of_mstore_disjoint hmb h1).trans pa,
        (wordAt_of_mstore_disjoint hmb h2).trans pb,
        (wordAt_of_mstore_disjoint hmb h3).trans pc,
        (wordAt_of_mstore_disjoint hmb h4).trans pd⟩
    refine hpre m3 m4 hm4 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ?_
    refine hpre m2 m3 hm3 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) ?_
    refine hpre m1 m2 hm2 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) ?_
    exact hpre mem m1 hm1 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) ⟨hpSlot, hpfmp, hown, hsalt⟩
  obtain ⟨hpSlot4, hpfmp4, hown4, hsalt4⟩ := hm4_words
  refine cpsH_callNext_noSStore_noMem_1 (kIdx := 161) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv161U hs hc hst hm _ => ?_
  dsimp only [List.drop] at hst
  exact c26_t1bbcH_spec hs hc hst htu hm hpSlot4 hpfmp4 hpfmp_lo hpfmp_hi hown4 hsalt4
    hpos_lo hpos_lt hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool

private theorem c30H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {sval u1 tickLowerSlot liqBeforeL isFlipL pSlot4 u6 paramsPtr poolId deltaPtr hdOff
      hdLen tickUpper liq160 tickLower keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1dff_c30 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      sval :: u1 :: tickLowerSlot :: liqBeforeL :: isFlipL :: pSlot4 :: u6 :: paramsPtr ::
        poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 :: tickLower :: keyPtr ::
        posParamsPtr :: ret0 :: rest)
    (htickL_eq : tickLowerSlot = tickSlot pSlot tickLower)
    (hp4_eq : pSlot4 = pSlot + Bytes.toU256 [0x04])
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  dsimp only [t_1dff_c30] at hs
  step_mh_all
  refine cpsH_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
  rw [show cert.prog[26]? = some t_1b70_c26 from rfl] at hg'
  obtain ⟨rfl⟩ := Option.some.inj hg'
  exact c26H_spec hs' hc' hst' htickL_eq hp4_eq hm' hpSlot hpfmp hpfmp_lo hpfmp_hi hown hsalt
    hpos_lo hpos_lt hdelta_lo hdelta_hi hposW htickL htickU hbitmap hpool

/-! ### Top-level position update (`c16`), hook dispatch (`c31`–`c34`), and entry (`c222`, `c0`) -/

private theorem c16_t1b25H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {u0 paramsPtr poolId deltaPtr hdOff hdLen tickUpper liq160 tickLower keyPtr posParamsPtr
      ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot pFmp : U256} {owner : Address} {salt : U256}
    (hs : SFunc.RunSpine cert nd t_1b25_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: paramsPtr :: poolId :: deltaPtr :: hdOff :: hdLen :: tickUpper :: liq160 ::
        tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpfmp : mem.wordAt 0x40 = pFmp)
    (hpfmp_lo : 0x1c0 ≤ pFmp.toNat) (hpfmp_hi : pFmp.toNat < 2 ^ 64)
    (hown : mem.wordAt posParamsPtr.toNat = owner.toU256)
    (hsalt : mem.wordAt (posParamsPtr.toNat + 0xa0) = salt)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hdelta_lo : posParamsPtr.toNat + 0xc0 ≤ deltaPtr.toNat)
    (hdelta_hi : deltaPtr.toNat + 0x80 ≤ pFmp.toNat)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  have h0n : (Bytes.toU256 []).toNat = 0 := rfl
  have h20n : (Bytes.toU256 [0x20]).toNat = 0x20 := rfl
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1b25_c16] at hs
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_mh_nom_all
  rw [h0n] at hm1 hst
  rw [h20n] at hm2
  rw [h80n] at hm2 hst
  rw [hpSlot] at hm2 hst
  rw [h40n] at hst
  have htl : keccakBytes (m2.read 0 0x40).1 = tickSlot pSlot tickLower := by
    rw [tickSlot]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [wordAt_of_mstore_disjoint hm2 (Or.inr (by omega)), wordAt_of_mstore_self hm1]
      rfl
    · rw [show (0 + 32 : Nat) = 0x20 from rfl, wordAt_of_mstore_self hm2]
      rfl
  have hm2_words : m2.wordAt 0x80 = pSlot ∧ m2.wordAt 0x40 = pFmp ∧
      m2.wordAt posParamsPtr.toNat = owner.toU256 ∧
      m2.wordAt (posParamsPtr.toNat + 0xa0) = salt := by
    have hpre : ∀ (ma mb : Memory) {addr : Nat} {val : U256},
        mb.ByteEq (ma.write addr val.toBytes) → addr + 32 ≤ 0x40 →
        (ma.wordAt 0x80 = pSlot ∧ ma.wordAt 0x40 = pFmp ∧
          ma.wordAt posParamsPtr.toNat = owner.toU256 ∧
          ma.wordAt (posParamsPtr.toNat + 0xa0) = salt) →
        (mb.wordAt 0x80 = pSlot ∧ mb.wordAt 0x40 = pFmp ∧
          mb.wordAt posParamsPtr.toNat = owner.toU256 ∧
          mb.wordAt (posParamsPtr.toNat + 0xa0) = salt) := by
      intro ma mb addr val hmb ha ⟨pa, pb, pc, pd⟩
      exact ⟨(wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pa,
        (wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pb,
        (wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pc,
        (wordAt_of_mstore_disjoint hmb (Or.inl (by omega))).trans pd⟩
    refine hpre m1 m2 hm2 (by omega) ?_
    exact hpre mem m1 hm1 (by omega) ⟨hpSlot, hpfmp, hown, hsalt⟩
  obtain ⟨hpSlot2, hpfmp2, hown2, hsalt2⟩ := hm2_words
  refine cpsH_callNext_noSStore_noMem_1 (kIdx := 161) (frameLen := 3) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx rv161 hs hc hst hm _ => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_1b61_c16] at hs
  step_mh_all
  norm_stack hst
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c26H_spec hs hc hst htl rfl hm hpSlot2 hpfmp2
      hpfmp_lo hpfmp_hi hown2 hsalt2 hpos_lo hpos_lt hdelta_lo hdelta_hi
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1dee_c16] at hs
    step_mh_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c30H_spec hs hc hst htl rfl hm hpSlot2 hpfmp2
        hpfmp_lo hpfmp_hi hown2 hsalt2 hpos_lo hpos_lt hdelta_lo hdelta_hi
        hposW htickL htickU hbitmap hpool
    · intro nx _ hs hc hst hm
      dsimp only [t_1e05_c16] at hs
      step_mh_all
      have hskey1 : keccakBytes (m2.read 0 0x40).1 + Bytes.toU256 [0x01] =
          tickWord pSlot tickLower 1 := by
        rw [htl]; exact tickWord_1 pSlot tickLower
      have hskey2 : keccakBytes (m2.read 0 0x40).1 + Bytes.toU256 [0x02] =
          tickWord pSlot tickLower 2 := by
        rw [htl]; exact tickWord_2 pSlot tickLower
      apply cpsH_sstoreF hs hc hst hm (fun w hw hkey => htickL 1 w hw (hkey.trans hskey1) (.inl (by decide)))
      intro nx hs hc hst hm
      step_mh_all
      apply cpsH_sstoreF hs hc hst hm (fun w hw hkey => htickL 2 w hw (hkey.trans hskey2) (.inl (by decide)))
      intro nx hs hc hst hm
      step_mh_all
      refine cpsH_jump hs hc hst hm fun nx g' hg' hs' hc' hst' hm' => ?_
      rw [show cert.prog[30]? = some t_1dff_c30 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c30H_spec hs' hc' hst' htl rfl hm' hpSlot2
        hpfmp2 hpfmp_lo hpfmp_hi hown2 hsalt2 hpos_lo hpos_lt hdelta_lo hdelta_hi
        hposW htickL htickU hbitmap hpool

private theorem c16_t15d0H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {paramsPtr tickSpacing salt poolId hdLen hdOff tickUpper liq160 tickLower
      keyPtr posParamsPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot : U256}
    (hs : SFunc.RunSpine cert nd t_15d0_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      (Bytes.toU256 [0xc0] + posParamsPtr) :: tickSpacing :: salt :: poolId :: paramsPtr ::
        hdLen :: hdOff :: tickUpper :: liq160 :: tickLower :: keyPtr :: posParamsPtr :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hpos_lo : 0x1c0 ≤ posParamsPtr.toNat) (hpos_lt : posParamsPtr.toNat < 2 ^ 64)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hc0 : (Bytes.toU256 [0xc0] + posParamsPtr).toNat = posParamsPtr.toNat + 0xc0 :=
    toNat_byte_add_of_lt [0xc0] 0xc0 posParamsPtr rfl (Nat.lt_trans (by omega) hpow)
  have h20 : (posParamsPtr + Bytes.toU256 [0x20]).toNat = posParamsPtr.toNat + 0x20 :=
    toNat_add_byte_of_lt posParamsPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have h40 : (posParamsPtr + Bytes.toU256 [0x40]).toNat = posParamsPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt posParamsPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  have h60 : (posParamsPtr + Bytes.toU256 [0x60]).toNat = posParamsPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt posParamsPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have h80 : (posParamsPtr + Bytes.toU256 [0x80]).toNat = posParamsPtr.toNat + 0x80 :=
    toNat_add_byte_of_lt posParamsPtr [0x80] 0x80 rfl (Nat.lt_trans (by omega) hpow)
  have ha0 : (posParamsPtr + Bytes.toU256 [0xa0]).toNat = posParamsPtr.toNat + 0xa0 :=
    toNat_add_byte_of_lt posParamsPtr [0xa0] 0xa0 rfl (Nat.lt_trans (by omega) hpow)
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_15d0_c16] at hs
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  rw [h40n] at hm1
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  rw [h20] at hm3
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  rw [h40] at hm4
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m5 hs hc hst hm hm5 => ?_
  rw [h60] at hm5
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m6 hs hc hst hm hm6 => ?_
  rw [h80] at hm6
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m7 hs hc hst hm hm7 => ?_
  rw [ha0] at hm7
  step_mh_nom_all
  norm_stack hst
  let deltaPtr := Bytes.toU256 [0xc0] + posParamsPtr
  have hm7_80 : m7.wordAt 0x80 = pSlot := by
    rw [wordAt_of_mstore_disjoint hm7 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm3 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm2 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm1 (Or.inl (by omega))]
    exact hpSlot
  have hm7_40 : m7.wordAt 0x40 = deltaPtr := by
    rw [wordAt_of_mstore_disjoint hm7 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm3 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm2 (Or.inr (by omega)),
      wordAt_of_mstore_self hm1]
  have hm7_own : m7.wordAt posParamsPtr.toNat = ctx.caller.toU256 := by
    rw [wordAt_of_mstore_disjoint hm7 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
      wordAt_of_mstore_disjoint hm3 (Or.inr (by omega)),
      wordAt_of_mstore_self hm2]
  have hm7_salt : m7.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
    wordAt_of_mstore_self hm7
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_15ff_c16] at hs
    step_mh_nom_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_1626_c16] at hs
      step_mh_nom_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_1630_c16] at hs
        step_mh_nom_all
        rw [h40n, hm7_40] at hst
        refine cpsH_callNextOld hs hc hst hm
          (fun nx' g' endK hg' hs' hc' hst' hm' => by
            rw [show cert.prog[143]? = some t_2dda_c143 from rfl] at hg'
            obtain ⟨rfl⟩ := Option.some.inj hg'
            exact c143_spec hs' hc' hst' hm')
          fun nx' mid _ _ _ _ _ _ hmctx hq hs2 _ => ?_
        obtain ⟨hst', hm143, hd_le_pfmp, hpfmp_lt⟩ := hq
        let pFmp := deltaPtr + Nat.toU256 0x80
        have hm143_80 : mid.start.state.memory.wordAt 0x80 = pSlot :=
          (wordAt_of_mstore_disjoint hm143 (Or.inl (by omega))).trans hm7_80
        have hm143_40 : mid.start.state.memory.wordAt 0x40 = pFmp :=
          wordAt_of_mstore_self hm143
        have hm143_own : mid.start.state.memory.wordAt posParamsPtr.toNat = ctx.caller.toU256 :=
          (wordAt_of_mstore_disjoint hm143 (Or.inl (by omega))).trans hm7_own
        have hm143_salt : mid.start.state.memory.wordAt (posParamsPtr.toNat + 0xa0) = salt :=
          (wordAt_of_mstore_disjoint hm143 (Or.inl (by omega))).trans hm7_salt
        have hm := Memory.byteEq_refl mid.start.state.memory
        have hc := hmctx
        have hs := hs2
        have hst := hst'
        have hdl : deltaPtr.toNat = posParamsPtr.toNat + 0xc0 := hc0
        have hdelta_lt : deltaPtr.toNat < 2 ^ 64 := by omega
        have hpFmp_eq : pFmp.toNat = deltaPtr.toNat + 0x80 :=
          U256.toNat_add_toU256_of_lt (Nat.lt_trans (by omega) hpow)
        have hd20 : (deltaPtr + Bytes.toU256 [0x20]).toNat = deltaPtr.toNat + 0x20 :=
          toNat_add_byte_of_lt deltaPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
        have hd40 : (deltaPtr + Bytes.toU256 [0x40]).toNat = deltaPtr.toNat + 0x40 :=
          toNat_add_byte_of_lt deltaPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
        have hd60 : (deltaPtr + Bytes.toU256 [0x60]).toNat = deltaPtr.toNat + 0x60 :=
          toNat_add_byte_of_lt deltaPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
        dsimp only [t_163c_c16] at hs
        step_mh_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m8 hs hc hst hm hm8 => ?_
        step_mh_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m9 hs hc hst hm hm9 => ?_
        rw [hd20] at hm9
        step_mh_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m10 hs hc hst hm hm10 => ?_
        rw [hd40] at hm10
        step_mh_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m11 hs hc hst hm hm11 => ?_
        rw [hd60] at hm11
        step_mh_nom_all
        have hpos_a0 : (posParamsPtr + Bytes.toU256 [0xa0]).toNat = posParamsPtr.toNat + 0xa0 := ha0
        have hpre_d : ∀ (ma mb : Memory) {addr : Nat} {val : U256},
            mb.ByteEq (ma.write addr val.toBytes) →
            posParamsPtr.toNat + 0xc0 ≤ addr → addr ≤ posParamsPtr.toNat + 0x120 →
            (ma.wordAt 0x80 = pSlot ∧ ma.wordAt 0x40 = pFmp ∧
              ma.wordAt posParamsPtr.toNat = ctx.caller.toU256 ∧
              ma.wordAt (posParamsPtr.toNat + 0xa0) = salt) →
            (mb.wordAt 0x80 = pSlot ∧ mb.wordAt 0x40 = pFmp ∧
              mb.wordAt posParamsPtr.toNat = ctx.caller.toU256 ∧
              mb.wordAt (posParamsPtr.toNat + 0xa0) = salt) := by
          intro ma mb addr val hmb ha1 ha2 ⟨pa, pb, pc, pd⟩
          exact ⟨(wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pa,
            (wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pb,
            (wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pc,
            (wordAt_of_mstore_disjoint hmb (Or.inr (by omega))).trans pd⟩
        have hm11_words : m11.wordAt 0x80 = pSlot ∧ m11.wordAt 0x40 = pFmp ∧
            m11.wordAt posParamsPtr.toNat = ctx.caller.toU256 ∧
            m11.wordAt (posParamsPtr.toNat + 0xa0) = salt := by
          refine hpre_d m10 m11 hm11 (by omega) (by omega) ?_
          refine hpre_d m9 m10 hm10 (by omega) (by omega) ?_
          refine hpre_d m8 m9 hm9 (by omega) (by omega) ?_
          exact hpre_d mid.start.state.memory m8 hm8 (by omega) (by omega)
            ⟨hm143_80, hm143_40, hm143_own, hm143_salt⟩
        obtain ⟨hpSlot11, hpfmp11, hown11, hsalt11⟩ := hm11_words
        apply cpsH_branch hs hc hst hm
        · intro nx _ hs hc hst hm
          exact spineSegH_of_segNone <| c17_spec hs hc hst hm hpSlot11 hpfmp11 (by omega) hpfmp_lt hown11 hsalt11
            (by omega) hpos_lt hposW htickL htickU hpool
        · intro nx _ hs hc hst hm
          exact c16_t1b25H_spec hs hc hst hm hpSlot11 hpfmp11 (by omega) hpfmp_lt hown11 hsalt11
            hpos_lo hpos_lt (by omega) (by omega) hposW htickL htickU hbitmap hpool
      · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
    · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
  · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs

private theorem c16H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {x0 x1 hdLen paramsPtr hdOff keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1587_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      x0 :: x1 :: hdLen :: paramsPtr :: hdOff :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (hp_lt : paramsPtr.toNat < 2 ^ 64) (hk_lt : keyPtr.toNat < 2 ^ 64)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hp20 : (paramsPtr + Bytes.toU256 [0x20]).toNat = paramsPtr.toNat + 0x20 :=
    toNat_add_byte_of_lt paramsPtr [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
  have hp40 : (paramsPtr + Bytes.toU256 [0x40]).toNat = paramsPtr.toNat + 0x40 :=
    toNat_add_byte_of_lt paramsPtr [0x40] 0x40 rfl (Nat.lt_trans (by omega) hpow)
  have hp60 : (paramsPtr + Bytes.toU256 [0x60]).toNat = paramsPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt paramsPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have hk60 : (keyPtr + Bytes.toU256 [0x60]).toNat = keyPtr.toNat + 0x60 :=
    toNat_add_byte_of_lt keyPtr [0x60] 0x60 rfl (Nat.lt_trans (by omega) hpow)
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1587_c16] at hs
  step_mh_all
  norm_stack hst
  rw [hp20, hp40, htL, htU, htL_se, htU_se] at hst
  refine cpsH_callNext_noSStore_noMem_1 (kIdx := 160) (frameLen := 2) (by rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl hs hc hst hm fun nx liq160 hs hc hst hm _ => ?_
  dsimp only [List.drop] at hst
  dsimp only [t_15a5_c16] at hs
  step_mh_all
  norm_stack hst
  rw [hp60, hk60, h40n, hsalt] at hst
  apply cpsH_branch hs hc hst hm
  · intro nx hwz hs hc hst hm
    rcases u256_or_eq_zero_iff.mp hwz with ⟨hgt, hlt⟩
    have hmax64 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
        Nat.toU256 0xffffffffffffffff := by decide
    rw [hmax64] at hgt
    have hc0_lt : (Bytes.toU256 [0xc0] + mem.wordAt 0x40).toNat < 2 ^ 64 :=
      toNat_lt_64_of_gtCheck_max64_eq_zero (by rw [U256.add_comm]; exact hgt)
    have hc0_le : (mem.wordAt 0x40).toNat ≤ (Bytes.toU256 [0xc0] + mem.wordAt 0x40).toNat :=
      toNat_le_of_ltCheck_eq_zero (by rw [U256.add_comm]; exact hlt)
    have hc0_eq : (Bytes.toU256 [0xc0] + mem.wordAt 0x40).toNat = (mem.wordAt 0x40).toNat + 0xc0 :=
      toNat_add_const_of_le rfl (by decide) hc0_le
    rw [U256.add_comm] at hst
    exact c16_t15d0H_spec hs hc hst hm hpSlot hfmp_lo (by omega)
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs _ _ _
    exact spineSegH_of_noSStore (by decide +kernel) hs

private theorem c32H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1f64_c32 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (hp_lt : paramsPtr.toNat < 2 ^ 64) (hk_lt : keyPtr.toNat < 2 ^ 64)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  dsimp only [t_1f64_c32] at hs
  step_mh_all
  refine cpsH_jump hs hc hst hm fun nx g hg hs' hc' hst' hm' => ?_
  rw [show cert.prog[16]? = some t_1587_c16 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c16H_spec hs' hc' hst' hm' hpSlot hfmp_lo htL htU hsalt hp_lt hk_lt htL_se htU_se
    hposW htickL htickU hbitmap hpool

private theorem c34H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {u0 hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1f79_c34 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (hp_lt : paramsPtr.toNat < 2 ^ 64) (hk_lt : keyPtr.toNat < 2 ^ 64)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  dsimp only [t_1f79_c34] at hs
  step_mh_all
  refine cpsH_jump hs hc hst hm fun nx g hg hs' hc' hst' hm' => ?_
  rw [show cert.prog[32]? = some t_1f64_c32 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c32H_spec hs' hc' hst' hm' hpSlot hfmp_lo htL htU hsalt hp_lt hk_lt htL_se htU_se
    hposW htickL htickU hbitmap hpool

private theorem c33H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {u0 cond hooksMasked hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1f73_c33 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      u0 :: cond :: hooksMasked :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hhd : hdLen.toNat < 2 ^ 64)
    (hpara_lo : 0x80 ≤ paramsPtr.toNat) (hpara_hi : paramsPtr.toNat + 0x80 ≤ 0x1c0)
    (hkey_lo : 0x40 ≤ keyPtr.toNat) (hkey_lt : keyPtr.toNat < 2 ^ 64)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hpow63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hpow160 : (2 : Nat) ^ 64 + 0x200 < 2 ^ 160 := by decide
  have hpow200 : (2 : Nat) ^ 64 < 2 ^ 200 := by decide
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1f73_c33] at hs
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c34H_spec hs hc hst hm hpSlot hfmp_lo htL htU hsalt (by omega) hkey_lt htL_se htU_se
      hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1f7f_c33] at hs
    step_mh_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    rw [h40n] at hm1
    step_mh_nom_all
    norm_stack hst
    rw [h40n] at hst
    generalize hfmp_eq : mem.wordAt 0x40 = fmp at hfmp_lo hfmp_hi hst hm1
    clear hfmp_eq
    have hf20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 :=
      toNat_add_byte_of_lt fmp [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
    have hf24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 :=
      toNat_add_byte_of_lt fmp [0x24] 0x24 rfl (Nat.lt_trans (by omega) hpow)
    rw [hf20] at hm1
    have hag1 : m1.AgreeOn 0x40 0x1c0 mem :=
      Memory.agreeOn_of_byteEq_left hm1 (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ (by omega))
    refine cpsH_callNextOld
      (Qk := fun _ mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: fmp :: Bytes.toU256 [0x12, 0xaa] :: hooksMasked ::
            fmp :: Bytes.toU256 [0x1f, 0xc1] :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId ::
            ret0 :: rest ∧
          fmp.toNat + 0x24 ≤ endPtr.toNat ∧
          endPtr.toNat ≤ fmp.toNat + 0x24 + 0x160 + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 m1)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[171]? = some t_36cb_c171 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        have hres := c171_spec (P := SegP S endK) hs' hc' hst' hm' hkey_lo hkey_lt (by omega) (by omega)
          (by rw [hf24]; omega) (by rw [hf24]; omega) hhd
        rw [hf24] at hres
        exact hres)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 _ => ?_
    obtain ⟨endPtr, hstk171, hend_lo, hend_hi, hag171⟩ := hq
    have hag_m171 : mid.start.state.memory.AgreeOn 0x40 0x1c0 mem := hag171.trans hag1
    have hs := hs2
    have hc := hmctx
    have hst := hstk171
    have hm := Memory.byteEq_refl mid.start.state.memory
    dsimp only [t_1f36_c33] at hs
    step_mh_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    step_mh_nom_all
    have hag2 : m2.AgreeOn 0x40 0x1c0 mem :=
      (Memory.agreeOn_of_byteEq_left hm2
        (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ hfmp_lo)).trans hag_m171
    have hsz_eq : ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat =
        endPtr.toNat - fmp.toNat - 0x20 :=
      toNat_sub_sub_20 (by omega)
        (by have h100 : (2 : Nat) ^ 65 < 2 ^ 256 := by decide
            omega)
    refine cpsH_callNextOld
      (Qk := fun _ mid =>
        let newPtr := fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
        mid.start.state.stack =
          hooksMasked :: fmp :: Bytes.toU256 [0x1f, 0xc1] :: hdOff :: paramsPtr :: hdLen ::
            keyPtr :: poolId :: ret0 :: rest ∧
          mid.start.state.memory.ByteEq (m2.write 0x40 newPtr.toBytes) ∧
          fmp.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c138_spec hs' hc' hst' hm')
      fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' _ => ?_
    obtain ⟨hst138, hm138, hfmp_le_new, hnew_lt64⟩ := hq2
    have hfmp_new_self : mid2.start.state.memory.wordAt fmp.toNat =
        ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]) := by
      rw [wordAt_of_mstore_disjoint hm138 (Or.inl (by omega)), wordAt_of_mstore_self hm2]
    have hsz160 : (mid2.start.state.memory.wordAt fmp.toNat).toNat < 2 ^ 160 := by
      rw [hfmp_new_self, hsz_eq]
      omega
    have hnew_40 : mid2.start.state.memory.wordAt 0x40 =
        fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) :=
      wordAt_of_mstore_self hm138
    have hag138 : mid2.start.state.memory.AgreeOn 0x80 0x1c0 mem :=
      ((Memory.agreeOn_of_byteEq_left hm138
        (Memory.agreeOn_write_of_lt _ 0x80 0x1c0 _ _ (by rw [U256.length_toBytes]; omega)))).trans
        (Memory.agreeOn_mono hag2 (by omega) (le_refl _))
    have hs := hs2'
    have hc := hmctx2
    have hst := hst138
    have hm := Memory.byteEq_refl mid2.start.state.memory
    dsimp only [t_12aa_c33] at hs
    step_mh_all
    refine cpsH_callNextOld
      (Qk := fun _ mid =>
        (∃ rv : U256, mid.start.state.stack =
          rv :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest) ∧
        mid.start.state.memory.AgreeOn 0x80 0x1c0 mid2.start.state.memory ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c139_spec hs' hc' hst' hm' hn hsz160
          (by rw [hnew_40]; omega) (by rw [hnew_40]; omega))
      fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 _ => ?_
    obtain ⟨⟨rv139, hstk139⟩, hag139, hfmp3_lo⟩ := hq3
    have hag_fin : mid3.start.state.memory.AgreeOn 0x80 0x1c0 mem := hag139.trans hag138
    have hpSlot3 : mid3.start.state.memory.wordAt 0x80 = pSlot :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hpSlot
    have htL3 : mid3.start.state.memory.wordAt paramsPtr.toNat = tickLower :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htL
    have htU3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x20) = tickUpper :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htU
    have hsalt3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x60) = salt :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hsalt
    have hs := hs3
    have hc := hmctx3
    have hst := hstk139
    have hm := Memory.byteEq_refl mid3.start.state.memory
    dsimp only [t_1fc1_c33] at hs
    step_mh_all
    refine cpsH_jump hs hc hst hm fun nx'' g hg hs' hc' hst' hm' => ?_
    rw [show cert.prog[34]? = some t_1f79_c34 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c34H_spec hs' hc' hst' hm' hpSlot3 hfmp3_lo htL3 htU3 hsalt3 (by omega) hkey_lt
      htL_se htU_se hposW htickL htickU hbitmap hpool

private theorem c31H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {b0 b1 hooks hooksMasked hdOff paramsPtr hdLen keyPtr poolId ret0 : U256}
    {rest : List U256} {mem : Memory} {pSlot tickLower tickUpper salt : U256}
    (hs : SFunc.RunSpine cert nd t_1eed_c31 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      b0 :: b1 :: hooks :: hooksMasked :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId ::
        ret0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hpSlot : mem.wordAt 0x80 = pSlot)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat) (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hhd : hdLen.toNat < 2 ^ 64)
    (hpara_lo : 0x80 ≤ paramsPtr.toNat) (hpara_hi : paramsPtr.toNat + 0x80 ≤ 0x1c0)
    (hkey_lo : 0x40 ≤ keyPtr.toNat) (hkey_lt : keyPtr.toNat < 2 ^ 64)
    (htL : mem.wordAt paramsPtr.toNat = tickLower)
    (htU : mem.wordAt (paramsPtr.toNat + 0x20) = tickUpper)
    (hsalt : mem.wordAt (paramsPtr.toNat + 0x60) = salt)
    (htL_se : (Bytes.toU256 [0x02]).signextend tickLower = tickLower)
    (htU_se : (Bytes.toU256 [0x02]).signextend tickUpper = tickUpper)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = positionWord pSlot ctx.caller tickLower tickUpper salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w → SStoreKey w = tickWord pSlot tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node),
      IsSStoreNode w → SStoreKey w = tickBitmapSlot pSlot wordPos →
      ∀ Hx, (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot pSlot → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have hpow : (2 : Nat) ^ 64 + 0x200 < 2 ^ 256 := by decide
  have hpow63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hpow160 : (2 : Nat) ^ 64 + 0x200 < 2 ^ 160 := by decide
  have hpow200 : (2 : Nat) ^ 64 < 2 ^ 200 := by decide
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  dsimp only [t_1eed_c31] at hs
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1ef3_c31] at hs
    step_mh_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    rw [h40n] at hm1
    step_mh_nom_all
    norm_stack hst
    rw [h40n] at hst
    generalize hfmp_eq : mem.wordAt 0x40 = fmp at hfmp_lo hfmp_hi hst hm1
    clear hfmp_eq
    have hf20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 :=
      toNat_add_byte_of_lt fmp [0x20] 0x20 rfl (Nat.lt_trans (by omega) hpow)
    have hf24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 :=
      toNat_add_byte_of_lt fmp [0x24] 0x24 rfl (Nat.lt_trans (by omega) hpow)
    rw [hf20] at hm1
    have hag1 : m1.AgreeOn 0x40 0x1c0 mem :=
      Memory.agreeOn_of_byteEq_left hm1 (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ (by omega))
    refine cpsH_callNextOld
      (Qk := fun _ mid =>
        ∃ endPtr : U256,
          mid.start.state.stack = endPtr :: fmp :: Bytes.toU256 [0x12, 0xaa] :: hooksMasked ::
            fmp :: Bytes.toU256 [0x1f, 0x62] :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId ::
            ret0 :: rest ∧
          fmp.toNat + 0x24 ≤ endPtr.toNat ∧
          endPtr.toNat ≤ fmp.toNat + 0x24 + 0x160 + hdLen.toNat + 0x40 ∧
          mid.start.state.memory.AgreeOn 0x40 0x1c0 m1)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[171]? = some t_36cb_c171 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        have hres := c171_spec (P := SegP S endK) hs' hc' hst' hm' hkey_lo hkey_lt (by omega) (by omega)
          (by rw [hf24]; omega) (by rw [hf24]; omega) hhd
        rw [hf24] at hres
        exact hres)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 _ => ?_
    obtain ⟨endPtr, hstk171, hend_lo, hend_hi, hag171⟩ := hq
    have hag_m171 : mid.start.state.memory.AgreeOn 0x40 0x1c0 mem := hag171.trans hag1
    have hs := hs2
    have hc := hmctx
    have hst := hstk171
    have hm := Memory.byteEq_refl mid.start.state.memory
    dsimp only [t_1f36_c31] at hs
    step_mh_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    step_mh_nom_all
    have hag2 : m2.AgreeOn 0x40 0x1c0 mem :=
      (Memory.agreeOn_of_byteEq_left hm2
        (Memory.agreeOn_write_of_ge _ 0x40 0x1c0 _ _ hfmp_lo)).trans hag_m171
    have hsz_eq : ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat =
        endPtr.toNat - fmp.toNat - 0x20 :=
      toNat_sub_sub_20 (by omega)
        (by have h100 : (2 : Nat) ^ 65 < 2 ^ 256 := by decide
            omega)
    refine cpsH_callNextOld
      (Qk := fun _ mid =>
        let newPtr := fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))
        mid.start.state.stack =
          hooksMasked :: fmp :: Bytes.toU256 [0x1f, 0x62] :: hdOff :: paramsPtr :: hdLen ::
            keyPtr :: poolId :: ret0 :: rest ∧
          mid.start.state.memory.ByteEq (m2.write 0x40 newPtr.toBytes) ∧
          fmp.toNat ≤ newPtr.toNat ∧ newPtr.toNat < 2 ^ 64)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c138_spec hs' hc' hst' hm')
      fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' _ => ?_
    obtain ⟨hst138, hm138, hfmp_le_new, hnew_lt64⟩ := hq2
    have hfmp_new_self : mid2.start.state.memory.wordAt fmp.toNat =
        ((endPtr - fmp) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]) := by
      rw [wordAt_of_mstore_disjoint hm138 (Or.inl (by omega)), wordAt_of_mstore_self hm2]
    have hsz160 : (mid2.start.state.memory.wordAt fmp.toNat).toNat < 2 ^ 160 := by
      rw [hfmp_new_self, hsz_eq]
      omega
    have hnew_40 : mid2.start.state.memory.wordAt 0x40 =
        fmp + (((endPtr - fmp) + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) :=
      wordAt_of_mstore_self hm138
    have hag138 : mid2.start.state.memory.AgreeOn 0x80 0x1c0 mem :=
      ((Memory.agreeOn_of_byteEq_left hm138
        (Memory.agreeOn_write_of_lt _ 0x80 0x1c0 _ _ (by rw [U256.length_toBytes]; omega)))).trans
        (Memory.agreeOn_mono hag2 (by omega) (le_refl _))
    have hs := hs2'
    have hc := hmctx2
    have hst := hst138
    have hm := Memory.byteEq_refl mid2.start.state.memory
    dsimp only [t_12aa_c31] at hs
    step_mh_all
    refine cpsH_callNextOld
      (Qk := fun _ mid =>
        (∃ rv : U256, mid.start.state.stack =
          rv :: hdOff :: paramsPtr :: hdLen :: keyPtr :: poolId :: ret0 :: rest) ∧
        mid.start.state.memory.AgreeOn 0x80 0x1c0 mid2.start.state.memory ∧
        0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat)
      hs hc hst hm
      (fun nx' g' endK hg' hs' hc' hst' hm' => by
        rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c139_spec hs' hc' hst' hm' hn hsz160
          (by rw [hnew_40]; omega) (by rw [hnew_40]; omega))
      fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 _ => ?_
    obtain ⟨⟨rv139, hstk139⟩, hag139, hfmp3_lo⟩ := hq3
    have hag_fin : mid3.start.state.memory.AgreeOn 0x80 0x1c0 mem := hag139.trans hag138
    have hpSlot3 : mid3.start.state.memory.wordAt 0x80 = pSlot :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hpSlot
    have htL3 : mid3.start.state.memory.wordAt paramsPtr.toNat = tickLower :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htL
    have htU3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x20) = tickUpper :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans htU
    have hsalt3 : mid3.start.state.memory.wordAt (paramsPtr.toNat + 0x60) = salt :=
      (Memory.wordAt_eq_of_agreeOn_off hag_fin (by omega) (by omega)).trans hsalt
    have hs := hs3
    have hc := hmctx3
    have hst := hstk139
    have hm := Memory.byteEq_refl mid3.start.state.memory
    dsimp only [t_1f62_c31] at hs
    iterate 2 step_mh
    exact c32H_spec hs hc hst hm hpSlot3 hfmp3_lo htL3 htU3 hsalt3 (by omega) hkey_lt
      htL_se htU_se hposW htickL htickU hbitmap hpool
  · intro nx _ hs hc hst hm
    dsimp only [t_1f6b_c31] at hs
    step_mh_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c33H_spec hs hc hst hm hn hpSlot hfmp_lo hfmp_hi hhd hpara_lo hpara_hi hkey_lo hkey_lt
        htL htU hsalt htL_se htU_se hposW htickL htickU hbitmap hpool
    · intro nx _ hs hc hst hm
      dsimp only [t_1fc8_c31] at hs
      step_mh_all
      refine cpsH_jump hs hc hst hm fun nx' g hg hs' hc' hst' hm' => ?_
      rw [show cert.prog[33]? = some t_1f73_c33 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c33H_spec hs' hc' hst' hm' hn hpSlot hfmp_lo hfmp_hi hhd hpara_lo hpara_hi hkey_lo
        hkey_lt htL htU hsalt htL_se htU_se hposW htickL htickU hbitmap hpool

private theorem c222H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {key : PoolKey} {params : ModifyLiquidityParams}
    (hs : SFunc.RunSpine cert nd t_144f_c222 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hn : ctx.block.rules.stateGas = none)
    (hcall : ModifyLiquidityCall ctx.calldata key params)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w =
        positionWord (poolSlot (poolId key)) ctx.caller
          params.tickLower params.tickUpper params.salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node), IsSStoreNode w →
      SStoreKey w = tickBitmapSlot (poolSlot (poolId key)) wordPos →
      ∀ Hx, (wordPos.toBytes ++ ((poolSlot (poolId key)) + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot (poolSlot (poolId key)) → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  have h40n : (Bytes.toU256 [0x40]).toNat = 0x40 := rfl
  have h80n : (Bytes.toU256 [0x80]).toNat = 0x80 := rfl
  have ha0n : (Bytes.toU256 [0xa0]).toNat = 0xa0 := rfl
  have ha4n : (Bytes.toU256 [0xa4]).toNat = 0xa4 := rfl
  have hc4n : (Bytes.toU256 [0xc4]).toNat = 0xc4 := rfl
  have he4n : (Bytes.toU256 [0xe4]).toNat = 0xe4 := rfl
  have h104n : (Bytes.toU256 [0x01, 0x04]).toNat = 0x104 := by decide
  have h124n : (Bytes.toU256 [0x01, 0x24]).toNat = 0x124 := by decide
  dsimp only [t_144f_c222] at hs
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_1455_c222] at hs
    step_mh_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_1480_c222] at hs
      step_mh_all
      refine cpsH_callNextOld hs hc hst hm
        (fun nx' g' endK hg' hs' hc' hst' hm' => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
          obtain ⟨rfl⟩ := Option.some.inj hg'
          exact c133_spec hs' hc' hst' hm' (by rw [hfmp]; decide))
        fun nx' mid _ _ _ _ _ _ hmctx hq hs2 _ => ?_
      obtain ⟨hst133, hm133, _, _, hw04, hw24, hw44, hw64, hw84⟩ := hq
      rw [hfmp] at hst133 hm133
      have ha0_eq : (Nat.toU256 0xa0).toNat = 0xa0 := by decide
      have hk04_eq : calldataWord ctx.calldata 0x04 = key.currency0.toU256 := hcall.2.2.1
      have hk24_eq : calldataWord ctx.calldata 0x24 = key.currency1.toU256 := hcall.2.2.2.1
      have hk44_eq : calldataWord ctx.calldata 0x44 = key.fee := hcall.2.2.2.2.1
      have hk64_eq : calldataWord ctx.calldata 0x64 = key.tickSpacing := hcall.2.2.2.2.2.1
      have hk84_eq : calldataWord ctx.calldata 0x84 = key.hooks.toU256 := hcall.2.2.2.2.2.2.1
      rw [ha0_eq, hk04_eq, hk24_eq, hk44_eq, hk64_eq, hk84_eq] at hm133
      have hkey_words :
          mid.start.state.memory.wordAt 0xa0 = key.currency0.toU256 ∧
          mid.start.state.memory.wordAt 0xc0 = key.currency1.toU256 ∧
          mid.start.state.memory.wordAt 0xe0 = key.fee ∧
          mid.start.state.memory.wordAt 0x100 = key.tickSpacing ∧
          mid.start.state.memory.wordAt 0x120 = key.hooks.toU256 ∧
          mid.start.state.memory.wordAt 0x40 = Nat.toU256 0x140 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xa0 (0xa0 + 0x60) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xa0 (0xa0 + 0x40) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xa0 (0xa0 + 0x20) _ (Or.inr (by omega)),
            Memory.wordAt_write_self]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xc0 (0xa0 + 0x60) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xc0 (0xa0 + 0x40) _ (Or.inr (by omega)),
            show (0xc0 : Nat) = 0xa0 + 0x20 from rfl, Memory.wordAt_write_self]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0xe0 (0xa0 + 0x60) _ (Or.inr (by omega)),
            show (0xe0 : Nat) = 0xa0 + 0x40 from rfl, Memory.wordAt_write_self]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            show (0x100 : Nat) = 0xa0 + 0x60 from rfl, Memory.wordAt_write_self]
        · rw [show (0x120 : Nat) = 0xa0 + 0x80 from rfl, wordAt_of_mstore_self hm133]
        · rw [wordAt_of_mstore_disjoint hm133 (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 (0xa0 + 0x60) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 (0xa0 + 0x40) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 (0xa0 + 0x20) _ (Or.inr (by omega)),
            Memory.wordAt_write_disjoint _ 0x40 0xa0 _ (Or.inr (by omega)),
            Memory.wordAt_write_self]
          decide
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hfmp1⟩ := hkey_words
      have hs := hs2
      have hc := hmctx
      have hst := hst133
      have hm := Memory.byteEq_refl mid.start.state.memory
      dsimp only [t_1488_c222] at hs
      step_mh_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_14b3_c222] at hs
        step_mh_all
        rw [h40n, hfmp1] at hst
        norm_stack hst
        refine cpsH_callNextOld hs hc hst hm
          (fun nx' g' endK hg' hs' hc' hst' hm' => by
            rw [show cert.prog[143]? = some t_2dda_c143 from rfl] at hg'
            obtain ⟨rfl⟩ := Option.some.inj hg'
            exact c143_spec hs' hc' hst' hm')
          fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' _ => ?_
        obtain ⟨hst143, hm143, _, _⟩ := hq2
        rw [show Nat.toU256 0x140 + Nat.toU256 0x80 = Nat.toU256 0x1c0 from by decide] at hm143
        have hfmp2 : mid2.start.state.memory.wordAt 0x40 = Nat.toU256 0x1c0 :=
          wordAt_of_mstore_self hm143
        have hag_k2 : mid2.start.state.memory.AgreeOn 0xa0 0x140 mid.start.state.memory :=
          Memory.agreeOn_of_byteEq_left hm143
            (Memory.agreeOn_write_of_lt _ 0xa0 0x140 _ _ (by rw [U256.length_toBytes]; omega))
        have hk0' : mid2.start.state.memory.wordAt 0xa0 = key.currency0.toU256 :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk0
        have hk1' : mid2.start.state.memory.wordAt 0xc0 = key.currency1.toU256 :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk1
        have hk2' : mid2.start.state.memory.wordAt 0xe0 = key.fee :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk2
        have hk3' : mid2.start.state.memory.wordAt 0x100 = key.tickSpacing :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk3
        have hk4' : mid2.start.state.memory.wordAt 0x120 = key.hooks.toU256 :=
          (Memory.wordAt_eq_of_agreeOn_off hag_k2 (by omega) (by omega)).trans hk4
        have hs := hs2'
        have hc := hmctx2
        have hst := hst143
        have hm := Memory.byteEq_refl mid2.start.state.memory
        dsimp only [t_14bf_c222] at hs
        step_mh_all
        rw [ha4n, hcall.2.2.2.2.2.2.2.1] at hst
        apply cpsH_branch hs hc hst hm
        · intro nx htl_sub hs hc hst hm
          have htl_se : (Bytes.toU256 [0x02]).signextend params.tickLower = params.tickLower :=
            (c133_spec_u256_sub_eq_zero htl_sub).symm
          dsimp only [t_14cd_c222] at hs
          step_mh_nom_all
          refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
          rw [show (Nat.toU256 0x140).toNat = 0x140 from by decide] at hm3
          step_mh_nom_all
          rw [hc4n, hcall.2.2.2.2.2.2.2.2.1] at hst
          apply cpsH_branch hs hc hst hm
          · intro nx htu_sub hs hc hst hm
            have htu_se : (Bytes.toU256 [0x02]).signextend params.tickUpper = params.tickUpper :=
              (c133_spec_u256_sub_eq_zero htu_sub).symm
            dsimp only [t_14dc_c222] at hs
            step_mh_nom_all
            refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
            rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat = 0x160 from by decide] at hm4
            step_mh_nom_all
            refine cpsH_mstore_opaque hs hc hst hm fun nx m5 hs hc hst hm hm5 => ?_
            rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x40]).toNat = 0x180 from by decide] at hm5
            step_mh_nom_all
            refine cpsH_mstore_opaque hs hc hst hm fun nx m6 hs hc hst hm hm6 => ?_
            rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x60]).toNat = 0x1a0 from by decide] at hm6
            step_mh_nom_all
            rw [he4n] at hm5
            rw [h104n] at hm6
            rw [h124n] at hst
            rw [hcall.2.2.2.2.2.2.2.2.2.1] at hm5
            rw [hcall.2.2.2.2.2.2.2.2.2.2] at hm6
            have hm6_agree_k : m6.AgreeOn 0x40 0x140 mid2.start.state.memory := by
              refine Memory.AgreeOn.trans
                (Memory.agreeOn_of_byteEq_left hm6
                  (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))) ?_
              refine Memory.AgreeOn.trans
                (Memory.agreeOn_of_byteEq_left hm5
                  (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))) ?_
              refine Memory.AgreeOn.trans
                (Memory.agreeOn_of_byteEq_left hm4
                  (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))) ?_
              exact Memory.agreeOn_of_byteEq_left hm3
                (Memory.agreeOn_write_of_ge _ 0x40 0x140 _ _ (by omega))
            have hk0_6 : m6.wordAt 0xa0 = key.currency0.toU256 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk0'
            have hk1_6 : m6.wordAt 0xc0 = key.currency1.toU256 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk1'
            have hk2_6 : m6.wordAt 0xe0 = key.fee :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk2'
            have hk3_6 : m6.wordAt 0x100 = key.tickSpacing :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk3'
            have hk4_6 : m6.wordAt 0x120 = key.hooks.toU256 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hk4'
            have hfmp_6 : m6.wordAt 0x40 = Nat.toU256 0x1c0 :=
              (Memory.wordAt_eq_of_agreeOn_off hm6_agree_k (by omega) (by omega)).trans hfmp2
            have hp0_6 : m6.wordAt 0x140 = params.tickLower := by
              rw [wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
                wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
                wordAt_of_mstore_disjoint hm4 (Or.inr (by omega)),
                wordAt_of_mstore_self hm3]
            have hp1_6 : m6.wordAt 0x160 = params.tickUpper := by
              rw [wordAt_of_mstore_disjoint hm6 (Or.inr (by omega)),
                wordAt_of_mstore_disjoint hm5 (Or.inr (by omega)),
                wordAt_of_mstore_self hm4]
            have hp3_6 : m6.wordAt 0x1a0 = params.salt :=
              wordAt_of_mstore_self hm6
            apply cpsH_branch hs hc hst hm
            · intro nx _ hs hc hst hm
              dsimp only [t_1505_c222] at hs
              step_mh_all
              refine cpsH_callNextOld hs hc hst hm
                (fun nx' g' endK hg' hs' hc' hst' hm' => by
                  rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg'
                  obtain ⟨rfl⟩ := Option.some.inj hg'
                  exact c134_spec hs' hc' hst' hm')
                fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 _ => ?_
              obtain ⟨hst134, hm134, hhd_lt⟩ := hq3
              have hs := hs3
              have hc := hmctx3
              have hst := hst134
              have hm := hm134
              dsimp only [t_1512_c222] at hs
              step_mh_all
              apply cpsH_branch hs hc hst hm
              · intro nx _ hs hc hst hm
                dsimp only [t_153c_c222] at hs
                step_mh_all
                refine cpsH_callNext_noSStore_noMem_0 (kIdx := 135) (frameLen := 1) (by rfl)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
                  hs hc hst hm fun nx hs hc hst hm _ => ?_
                dsimp only [List.drop] at hst
                dsimp only [t_1543_c222] at hs
                step_mh_nom_all
                have hid : keccakBytes (m6.read (Nat.toU256 0xa0).toNat
                    (Bytes.toU256 [0xa0]).toNat).1 = poolId key := by
                  rw [show (Nat.toU256 0xa0).toNat = 0xa0 from by decide,
                    show (Bytes.toU256 [0xa0]).toNat = 160 from rfl, poolId, PoolKey.encode160]
                  exact congrArg keccakBytes
                    (Memory.read_five_words_eq m6 0xa0 hk0_6 hk1_6 hk2_6 hk3_6 hk4_6)
                rw [hid] at hst
                refine cpsH_mstore_opaque hs hc hst hm fun nx m7 hs hc hst hm hm7 => ?_
                step_mh_nom_all
                refine cpsH_mstore_opaque hs hc hst hm fun nx m8 hs hc hst hm hm8 => ?_
                step_mh_nom_all
                rw [show (Bytes.toU256 []).toNat = 0 from rfl] at hm7 hst
                rw [show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl] at hm8
                rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hst
                have hpslot : keccakBytes (m8.read 0 0x40).1 = poolSlot (poolId key) := by
                  rw [poolSlot, keccakTwoWords]
                  refine congrArg keccakBytes (Memory.read_two_words_eq m8 0 ?_ ?_)
                  · rw [wordAt_of_mstore_disjoint hm8 (Or.inr (by omega)), wordAt_of_mstore_self hm7]
                  · rw [show (0 + 32 : Nat) = 0x20 from rfl, wordAt_of_mstore_self hm8]
                    rfl
                rw [hpslot] at hst
                refine cpsH_mstore_opaque hs hc hst hm fun nx m9 hs hc hst hm hm9 => ?_
                step_mh_nom_all
                rw [h80n] at hm9 hst
                have hm9_80 : m9.wordAt 0x80 = poolSlot (poolId key) :=
                  wordAt_of_mstore_self hm9
                rw [hm9_80] at hst
                have hm9_agree : m9.AgreeOn 0xa0 0x1c0 m6 := by
                  refine Memory.AgreeOn.trans
                    (Memory.agreeOn_of_byteEq_left hm9
                      (Memory.agreeOn_write_of_lt _ 0xa0 0x1c0 _ _
                        (by rw [U256.length_toBytes]))) ?_
                  refine Memory.AgreeOn.trans
                    (Memory.agreeOn_of_byteEq_left hm8
                      (Memory.agreeOn_write_of_lt _ 0xa0 0x1c0 _ _
                        (by rw [U256.length_toBytes]; omega))) ?_
                  exact Memory.agreeOn_of_byteEq_left hm7
                    (Memory.agreeOn_write_of_lt _ 0xa0 0x1c0 _ _
                      (by rw [U256.length_toBytes]; omega))
                have hfmp9 : m9.wordAt 0x40 = Nat.toU256 0x1c0 := by
                  rw [wordAt_of_mstore_disjoint hm9 (Or.inr (by omega)),
                    wordAt_of_mstore_disjoint hm8 (Or.inl (by omega)),
                    wordAt_of_mstore_disjoint hm7 (Or.inl (by omega))]
                  exact hfmp_6
                have hp0_9 : m9.wordAt (Nat.toU256 0x140).toNat = params.tickLower := by
                  rw [show (Nat.toU256 0x140).toNat = 0x140 from by decide]
                  exact (Memory.wordAt_eq_of_agreeOn_off hm9_agree (by omega) (by omega)).trans hp0_6
                have hp1_9 : m9.wordAt ((Nat.toU256 0x140).toNat + 0x20) = params.tickUpper := by
                  rw [show (Nat.toU256 0x140).toNat + 0x20 = 0x160 from by decide]
                  exact (Memory.wordAt_eq_of_agreeOn_off hm9_agree (by omega) (by omega)).trans hp1_6
                have hp3_9 : m9.wordAt ((Nat.toU256 0x140).toNat + 0x60) = params.salt := by
                  rw [show (Nat.toU256 0x140).toNat + 0x60 = 0x1a0 from by decide]
                  exact (Memory.wordAt_eq_of_agreeOn_off hm9_agree (by omega) (by omega)).trans hp3_6
                refine cpsH_callNext_noSStore_noMem_0 (kIdx := 136) (frameLen := 2) (by rfl)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
                  hs hc hst hm fun nx hs hc hst hm _ => ?_
                dsimp only [List.drop] at hst
                dsimp only [t_1562_c222] at hs
                step_mh_all
                have hfmp9_nat : (m9.wordAt 0x40).toNat = 0x1c0 := by
                  rw [hfmp9]; exact U256.toNat_toU256_of_lt (by decide)
                have h63 : (0x1c0 : Nat) < 2 ^ 63 := by decide
                apply cpsH_branch hs hc hst hm
                · intro nx _ hs hc hst hm
                  exact c16H_spec hs hc hst hm hm9_80 (by rw [hfmp9_nat])
                    hp0_9 hp1_9 hp3_9 (by decide) (by decide) htl_se htu_se hposW htickL htickU
                    hbitmap hpool
                · intro nx _ hs hc hst hm
                  dsimp only [t_1ede_c222] at hs
                  step_mh_all
                  apply cpsH_branch hs hc hst hm
                  · intro nx _ hs hc hst hm
                    exact c31H_spec hs hc hst hm hn hm9_80
                      (by rw [hfmp9_nat]) (by rw [hfmp9_nat]; exact h63) hhd_lt
                      (by decide) (by decide) (by decide) (by decide)
                      hp0_9 hp1_9 hp3_9 htl_se htu_se hposW htickL htickU hbitmap hpool
                  · intro nx _ hs hc hst hm
                    dsimp only [t_1fd6_c222] at hs
                    step_mh_all
                    refine cpsH_jump hs hc hst hm fun nx' g hg hs' hc' hst' hm' => ?_
                    rw [show cert.prog[31]? = some t_1eed_c31 from rfl] at hg
                    obtain ⟨rfl⟩ := Option.some.inj hg
                    exact c31H_spec hs' hc' hst' hm' hn hm9_80
                      (by rw [hfmp9_nat]) (by rw [hfmp9_nat]; exact h63) hhd_lt
                      (by decide) (by decide) (by decide) (by decide)
                      hp0_9 hp1_9 hp3_9 htl_se htu_se hposW htickL htickU hbitmap hpool
              · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
            · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
          · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
        · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
      · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
    · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs
  · intro nx _ hs _ _ _; exact spineSegH_of_noSStore (by decide +kernel) hs

private theorem c0H_spec {nd : Frame.Run.Node}
    {S : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {key : PoolKey} {params : ModifyLiquidityParams}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hn : ctx.block.rules.stateGas = none)
    (hcall : ModifyLiquidityCall ctx.calldata key params)
    (hposW : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w =
        positionWord (poolSlot (poolId key)) ctx.caller
          params.tickLower params.tickUpper params.salt off → ∀ Hx, S Hx w)
    (htickL : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickLower off → tickStoreKind true off w → ∀ Hx, S Hx w)
    (htickU : ∀ off : Fin 3, ∀ w, IsSStoreNode w →
      SStoreKey w = tickWord (poolSlot (poolId key)) params.tickUpper off → tickStoreKind false off w → ∀ Hx, S Hx w)
    (hbitmap : ∀ (wordPos : U256) (w : Frame.Run.Node), IsSStoreNode w →
      SStoreKey w = tickBitmapSlot (poolSlot (poolId key)) wordPos →
      ∀ Hx, (wordPos.toBytes ++ ((poolSlot (poolId key)) + 5).toBytes) ∈ Hx → S Hx w)
    (hpool : ∀ w, IsSStoreNode w → SStoreKey w = poolLiquiditySlot (poolSlot (poolId key)) → ∀ Hx, S Hx w) :
    SpineSegH (NodeOb.ofStore S) (fun _ _ => False) H nd none := by
  dsimp only [t_0000_c0] at hs
  step_mh_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m0 hs hc hst hm hm0 => ?_
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hm0
  have hm0_40 : m0.wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [wordAt_of_mstore_self hm0]; decide
  step_mh_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact spineSegH_of_noSStore (by decide +kernel) hs
  · intro nx _ hs hc hst hm
    dsimp only [t_0012_c0] at hs
    step_mh_all
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl]
      at hst
    have hsel : calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0x5a6bcfda := hcall.2.1
    rw [hsel] at hst
    norm_stack hst
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_0023_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_002f_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
        · intro nx _ hs hc hst hm
          dsimp only [t_003a_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
          · intro nx _ hs hc hst hm
            dsimp only [t_0045_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
            · intro nx _ hs hc hst hm
              dsimp only [t_0050_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
              · intro nx _ hs hc hst hm
                dsimp only [t_005b_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                · intro nx _ hs hc hst hm
                  dsimp only [t_0066_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                  · intro nx _ hs hc hst hm
                    dsimp only [t_0071_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                    · intro nx _ hs hc hst hm
                      dsimp only [t_007c_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                      · intro nx _ hs hc hst hm
                        dsimp only [t_0087_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                        · intro nx _ hs hc hst hm
                          dsimp only [t_0092_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                          · intro nx _ hs hc hst hm
                            dsimp only [t_009d_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                            · intro nx _ hs hc hst hm
                              dsimp only [t_00a8_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                              · intro nx _ hs hc hst hm
                                dsimp only [t_00b3_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                                · intro nx _ hs hc hst hm
                                  dsimp only [t_00be_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                                  · intro nx _ hs hc hst hm
                                    dsimp only [t_00c9_c0] at hs; step_mh_all; apply cpsH_branchTo hs hc hst hm
                                    · intro _ hw _ _ _ _; exact absurd hw (by decide)
                                    · intro nx g _ hg hs hc hst hm
                                      rw [show cert.prog[222]? = some t_144f_c222 from rfl] at hg
                                      obtain ⟨rfl⟩ := Option.some.inj hg
                                      exact c222H_spec hs hc hst hm hm0_40 hn hcall hposW htickL htickU
                                        hbitmap hpool
                                  · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                                · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                              · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                            · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                          · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                        · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                      · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                    · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                  · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
                · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
              · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
            · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
          · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
        · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
      · intro _ _ hw _ _ _ _ _; exact absurd (by decide) hw
    · intro _ hw _ _ _ _; exact absurd (by decide) hw

/-! ### Exported Slice 1 theorems (*One position write*) -/


/-! ### Exported: slice 1 with the bitmap preimage hashed -/

/-- Slice 1's write slots (`ModifyLiquidityWriteSlot`), with a bitmap word's preimage
`wordPos ‖ pSlot + 5` among the byte strings `H`. -/
def ModifyLiquidityWriteSlotH (pSlot : U256) (owner : Address) (tickLower tickUpper salt : U256)
    (H : List Bytes) (slot : U256) : Prop :=
  (∃ off : Fin 3, slot = positionWord pSlot owner tickLower tickUpper salt off) ∨
    (∃ off : Fin 3, slot = tickWord pSlot tickLower off) ∨
    (∃ off : Fin 3, slot = tickWord pSlot tickUpper off) ∨
    (∃ wordPos : U256, slot = tickBitmapSlot pSlot wordPos ∧
      (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ H) ∨
    slot = poolLiquiditySlot pSlot

/-- Every store key is attributed to its record, with tick writes classified at the recorded node. -/
def ModifyLiquidityWriteNodeH (pSlot : U256) (owner : Address) (tickLower tickUpper salt : U256)
    (H : List Bytes) (w : Frame.Run.Node) : Prop :=
  (∃ off : Fin 3, SStoreKey w = positionWord pSlot owner tickLower tickUpper salt off) ∨
    (∃ off : Fin 3, SStoreKey w = tickWord pSlot tickLower off ∧ tickStoreKind true off w) ∨
    (∃ off : Fin 3, SStoreKey w = tickWord pSlot tickUpper off ∧ tickStoreKind false off w) ∨
    (∃ wordPos : U256, SStoreKey w = tickBitmapSlot pSlot wordPos ∧
      (wordPos.toBytes ++ (pSlot + 5).toBytes) ∈ H) ∨
    SStoreKey w = poolLiquiditySlot pSlot

theorem ModifyLiquidityWriteNodeH.slot {pSlot : U256} {owner : Address} {lo hi salt : U256}
    {H : List Bytes} {w : Frame.Run.Node} (h : ModifyLiquidityWriteNodeH pSlot owner lo hi salt H w) :
    ModifyLiquidityWriteSlotH pSlot owner lo hi salt H (SStoreKey w) := by
  rcases h with p | ⟨off, key, _⟩ | ⟨off, key, _⟩ | bitmap | pool
  · exact .inl p
  · exact .inr (.inl ⟨off, key⟩)
  · exact .inr (.inr (.inl ⟨off, key⟩))
  · exact .inr (.inr (.inr (.inl bitmap)))
  · exact .inr (.inr (.inr (.inr pool)))

/-- **Slice 1, hashed**: along a stopping PoolManager `modifyLiquidity` spine, every `SSTORE` writes
one of slice 1's slots, and a bitmap word only after the spine hashed its preimage. -/
theorem modifyLiquidity_spine_hist_kinds {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (NodeOb.ofStore fun H w =>
      ModifyLiquidityWriteNodeH (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt H w) [] ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact (c0H_spec (H := []) hsp rfl hst0 (Memory.byteEq_refl _) hn hcall
    (fun off _ _ hk _ => .inl ⟨off, hk⟩)
    (fun off _ _ hk kind _ => .inr (.inl ⟨off, hk, kind⟩))
    (fun off _ _ hk kind _ => .inr (.inr (.inl ⟨off, hk, kind⟩)))
    (fun wp _ _ hk _ hx => .inr (.inr (.inr (.inl ⟨wp, hk, hx⟩))))
    (fun _ _ hk _ => .inr (.inr (.inr (.inr hk))))).spineHist

/-- **Slice 1, hashed, per store**: every `SSTORE` of a stopping `modifyLiquidity` spine writes one of
slice 1's slots, a bitmap word only with its preimage among what the spine hashed. -/
theorem modifyLiquidity_spine_store_kinds {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      ModifyLiquidityWriteNodeH (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt
        ((Frame.Run.spine t).filterMap fun y => hashedAt? (bare y)) w := by
  intro w hw hs
  obtain ⟨j, _, hat⟩ := (modifyLiquidity_spine_hist_kinds hcode hpc hstops hn hst0 hcall t).mem
    (nd := ⟨r, .ok ex, t⟩) hw
  have h := hat.1 hs
  rw [List.nil_append] at h
  rcases h with h | h | h | ⟨wp, hk, hx⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr (.inl ⟨wp, hk, ?_⟩)))
    obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
    exact List.mem_filterMap.mpr ⟨y, List.mem_of_mem_take hy, hxy⟩
  · exact .inr (.inr (.inr (.inr h)))

/-- **Slice 1, hashed**: along a stopping PoolManager `modifyLiquidity` spine, every `SSTORE` writes
one of slice 1's slots, and a bitmap word only after the spine hashed its preimage. -/
theorem modifyLiquidity_spine_hist {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (NodeOb.ofStore fun H w =>
      ModifyLiquidityWriteSlotH (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt H (SStoreKey w)) [] ⟨r, .ok ex, t⟩ := by
  have h := modifyLiquidity_spine_hist_kinds hcode hpc hstops hn hst0 hcall t
  have forget {H : List Bytes} {nodes : List Frame.Run.Node}
      (kinds : HistOk (NodeOb.ofStore fun pre w =>
        ModifyLiquidityWriteNodeH (poolSlot (poolId key)) r.context.caller
          params.tickLower params.tickUpper params.salt pre w) H nodes) :
      HistOk (NodeOb.ofStore fun pre w =>
        ModifyLiquidityWriteSlotH (poolSlot (poolId key)) r.context.caller
          params.tickLower params.tickUpper params.salt pre (SStoreKey w)) H nodes := by
    induction nodes generalizing H with
    | nil => trivial
    | cons w rest ih =>
      exact ⟨⟨fun hs => (kinds.1.1 hs).slot, kinds.1.2⟩, ih kinds.2⟩
  exact forget h

/-- **Slice 1, hashed, per store**: every `SSTORE` of a stopping `modifyLiquidity` spine writes one of
slice 1's slots, a bitmap word only with its preimage among what the spine hashed. -/
theorem modifyLiquidity_spine_stores_hashed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hn : r.context.block.rules.stateGas = none) (hst0 : r.state.stack = [])
    {key : PoolKey} {params : ModifyLiquidityParams}
    (hcall : ModifyLiquidityCall r.context.calldata key params)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w →
      ModifyLiquidityWriteSlotH (poolSlot (poolId key)) r.context.caller
        params.tickLower params.tickUpper params.salt
        ((Frame.Run.spine t).filterMap fun y => hashedAt? (bare y)) (SStoreKey w) :=
  fun w member store =>
    (modifyLiquidity_spine_store_kinds hcode hpc hstops hn hst0 hcall t w member store).slot

end Blanc.Lift.UniswapV4.PoolManager

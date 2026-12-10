import Blanc.Lift.UniswapV4.PoolManager.UnlockIn
import Blanc.Lift.UniswapV4.PoolManager.UnknownSelectorQuiet
import Jaune.WordFacts

/-!
# The `unlockCallback` site is reached only by a call selecting `unlock`

Goal `blanc-uniswap-line-v1`, D14 unit C3a (`ManagerCallbackStatement`). `callback_site_selector`:
in **every run** of a manager frame entered at pc `0` with an empty stack (finished, reverted,
exceptionally halted or faulted), a node at the `unlockCallback` `CALL` (`0x234b`) puts the
frame's selector word at `unlock(bytes)`'s (`0x48c89491`).

The route is `UnknownSelectorQuiet`'s. The first fifteen nodes (to the selector's `SHR`) are
walked one at a time (`walk_next`, `walk_jump`). From there:

* a selector compared before `unlock` (the twelve of `preSels`) is a known constant, so the prefix
  lemma follows the dispatch, decided, into that selector's body (`preSels_scan`);
* any other selector but `unlock`'s falls through the twelve comparisons before `unlock`'s and
  through `unlock`'s own (`rung`, one comparison at a time), and the prefix lemma covers the rest
  of the dispatch from `0xa8`, with the selector unknown (`scanA8`).

Each scan stays in the census `notCallbackPc` over every certificate entry but the dispatch (`0`)
and `unlock`'s body (`218`), closed by kernel evaluation (`notCallback_closed`); only entry `218`'s
scan holds `0x234b`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The entries but the dispatch's (`0`) and `unlock`'s body (`218`). -/
def notUnlockK : List Nat := (List.range 238).filter (fun k => k != 0 && k != 218)

/-- A program point other than the `unlockCallback` site. -/
def notCallbackB (p : Nat) : Bool := p != 0x234b

/-- The census: no node at the `unlockCallback` site. -/
def notCallbackPc (p : Nat) (_ : List AVal) : Bool := notCallbackB p

/-- `notCallbackB`, as a proposition. -/
abbrev NotCallbackT (p : Nat) : Prop := notCallbackB p = true

theorem notCallback_b0 : scanClosedOnB cert notCallbackPc notUnlockK (List.range' 1 119) = true := by
  decide +kernel

theorem notCallback_b1 : scanClosedOnB cert notCallbackPc notUnlockK (List.range' 120 98) = true := by
  decide +kernel

theorem notCallback_b2 : scanClosedOnB cert notCallbackPc notUnlockK (List.range' 219 19) = true := by
  decide +kernel

/-- **The census is closed** over every entry but the dispatch and `unlock`'s body. -/
theorem notCallback_closed : ScanClosed cert (fun p a => notCallbackPc p a = true) notUnlockK := by
  refine scanClosed_of_batches [List.range' 1 119, List.range' 120 98, List.range' 219 19] ?_ ?_
  · intro k hk
    simp only [notUnlockK, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
    obtain ⟨hlt, h0, h218⟩ := hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      List.mem_range'_1]
    omega
  · intro Ks hKs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
    rcases hKs with rfl | rfl | rfl
    · exact notCallback_b0
    · exact notCallback_b1
    · exact notCallback_b2

/-- The selectors the dispatch compares before `unlock`'s, in order. -/
def preSels : List U256 :=
  [Bytes.toU256 [0xfd, 0xd5, 0x8e], Bytes.toU256 [0x01, 0xff, 0xc9, 0xa7],
    Bytes.toU256 [0x09, 0x5b, 0xcd, 0xb6], Bytes.toU256 [0x0b, 0x0d, 0x9c, 0x09],
    Bytes.toU256 [0x11, 0xda, 0x60, 0xb4], Bytes.toU256 [0x15, 0x6e, 0x29, 0xf6],
    Bytes.toU256 [0x1e, 0x2e, 0xae, 0xaf], Bytes.toU256 [0x23, 0x42, 0x66, 0xd7],
    Bytes.toU256 [0x2d, 0x77, 0x13, 0x89], Bytes.toU256 [0x35, 0xfd, 0x63, 0x1a],
    Bytes.toU256 [0x3d, 0xd4, 0x5a, 0xdb], Bytes.toU256 [0x42, 0x6a, 0x84, 0x93]]

/-- **A selector compared before `unlock`'s** checks, and its scan stays in the census. -/
theorem preSels_scan : preSels.all (fun c =>
    checkNodeD (getOpT 15 codeTrie.bytes) cert.entries 0 0x18 [.const c, .unk] tail18 &&
      scanInB notCallbackPc notUnlockK (treeScan cert.entries 0x18 [.const c, .unk] tail18)) = true := by
  decide +kernel

/-- The fall-through continuation of a tree, `n` nodes on. -/
def dropFall : Nat → SFunc → SFunc
  | 0, f => f
  | n + 1, .next _ f => dropFall n f
  | n + 1, .branchTo f _ => dropFall n f
  | n + 1, .branch f _ => dropFall n f
  | n + 1, .dest f => dropFall n f
  | _ + 1, f => f

/-- The dispatch after `unlock`'s comparison (`0xa8`). -/
def tailA8 : SFunc := dropFall 67 tail18

theorem checkA8 : checkNode code cert.entries 0 0xa8 [.unk] tailA8 = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem scanA8 : scanInB notCallbackPc notUnlockK (treeScan cert.entries 0xa8 [.unk] tailA8) = true := by
  decide +kernel

theorem check0f_cb : scanInB notCallbackPc [] (treeScan cert.entries 0x0f [] t_000f_c0) = true := by
  decide +kernel

/-- **One comparison of the dispatch, not taken**: `DUP1; PUSH4 c; EQ; PUSH2 d; JUMPI` at `p`
with the selector on top, the selector other than `c`. -/
theorem rung {Q : Nat → Prop} {ctx : CallContext} {nd : Frame.Run.Node} {p : Nat}
    {bs ds : Bytes} {hb : bs.length ≤ 32} {hd : ds.length ≤ 32} {sel : U256} {rest : List U256}
    (hctx : nd.start.context = ctx) (hcode : ctx.code = code) (hpc : nd.start.pc = p)
    (hst : nd.start.state.stack = sel :: rest) (ne : sel ≠ bs.toU256)
    (o0 : nextAtD decT p (.plain (.dup 0)) = true)
    (o1 : nextAtD decT (p + 1) (.push bs hb) = true)
    (o2 : nextAtD decT (p + 1 + (NextOp.push bs hb).size) (.plain .eq) = true)
    (o3 : nextAtD decT (p + 1 + (NextOp.push bs hb).size + 1) (.push ds hd) = true)
    (o4 : jumpAtD decT (p + 1 + (NextOp.push bs hb).size + 1 + (NextOp.push ds hd).size) .jumpi = true)
    (q0 : Q p) (q1 : Q (p + 1)) (q2 : Q (p + 1 + (NextOp.push bs hb).size))
    (q3 : Q (p + 1 + (NextOp.push bs hb).size + 1))
    (q4 : Q (p + 1 + (NextOp.push bs hb).size + 1 + (NextOp.push ds hd).size))
    (k : ∀ nx : Frame.Run.Node, nx.start.context = ctx →
      nx.start.pc = p + 1 + (NextOp.push bs hb).size + 1 + (NextOp.push ds hd).size + 1 →
      nx.start.state.stack = sel :: rest → ∀ x ∈ Frame.Run.spine nx.run, Q x.start.pc) :
    ∀ x ∈ Frame.Run.spine nd.run, Q x.start.pc := by
  apply walk_next (Q := Q) (n := .plain (.dup 0)) hctx hpc (by rw [hcode]; exact op_next o0) q0
  intro n1 hc1 hp1 r1
  have hs1 := (step_dup (by rw [hst]; rfl) r1).1
  rw [hst] at hs1
  apply walk_next (Q := Q) (n := .push bs hb) hc1 hp1 (by rw [hcode]; exact op_next o1) q1
  intro n2 hc2 hp2 r2
  have hs2 := (step_push r2).1
  rw [hs1] at hs2
  apply walk_next (Q := Q) (n := .plain .eq) hc2 hp2 (by rw [hcode]; exact op_next o2) q2
  intro n3 hc3 hp3 r3
  have hs3 := (step_binary (op := .eq) rfl hs2 r3).1
  apply walk_next (Q := Q) (n := .push ds hd) hc3 hp3 (by rw [hcode]; exact op_next o3) q3
  intro n4 hc4 hp4 r4
  have hs4 := (step_push r4).1
  rw [hs3] at hs4
  apply walk_jump (Q := Q) (j := .jumpi) hc4 hp4 (by rw [hcode]; exact op_jump o4) q4
  intro n5 r' hc5 hj hpc' hst'
  obtain ⟨hpcj, -, pb⟩ := jumpi_run hs4 hj
  have hz : U256.eqCheck bs.toU256 sel = 0 := U256.eqCheck_eq_zero_iff.mpr (fun h => ne h.symm)
  have hs5 : n5.start.state.stack = sel :: rest := by
    rw [← hst']
    have := pb.machine.stack
    change n4.start.state.stack = _ ++ r'.state.stack at this
    rw [hs4] at this
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm
  refine k n5 hc5 ?_ hs5
  rw [← hpc', hpcj, hp4]
  simp only [hz, ↓reduceIte]
  rfl

/-- The selector word of `unlock(bytes)`, as the dispatch compares it. -/
def unlockSelectorW : U256 := Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]

private theorem closedNil_cb : ScanClosed cert (fun p a => notCallbackPc p a = true) [] :=
  fun _ hk => absurd hk List.not_mem_nil

/-- From the dispatch's `0x18` on, for a selector other than `unlock`'s: no node at `0x234b`. -/
private theorem from18 {nd : Frame.Run.Node} {sel : U256} (hcode : nd.start.context.code = code)
    (hp : nd.start.pc = 0x18) (hs : nd.start.state.stack = [sel, Bytes.toU256 [0xa0]])
    (hne : sel ≠ unlockSelectorW) :
    ∀ x ∈ Frame.Run.spine nd.run, NotCallbackT x.start.pc := by
  have hc := Cert.checked_of_check cert_check
  by_cases hpre : sel ∈ preSels
  · have hall := List.all_eq_true.mp preSels_scan sel hpre
    rw [Bool.and_eq_true] at hall
    have hchk := checkNode_of_fast codeTrie hall.1
    have hscan := (scanIn_of_scanInB hall.2 : ScanIn (fun p a => notCallbackPc p a = true) notUnlockK _)
    rw [← hp] at hchk hscan
    rcases prefix_scan hc notCallback_closed _ nd (Nat.lt_succ_self _) hcode 0 [.const sel, .unk]
        tail18 0 [sel, Bytes.toU256 [0xa0]] [] hchk (by rw [hs]; rfl)
        (.cons rfl (.cons trivial .nil)) hscan with h | ⟨hret, -⟩
    · exact fun x hx => NodeIn.pc (Q := NotCallbackT) (h x hx)
    · exact absurd hret (by simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self,
        not_false_eq_true])
  have notPre : ∀ c ∈ preSels, sel ≠ c := fun c hc h => hpre (h ▸ hc)
  generalize hctx : nd.start.context = ctx at hcode
  apply walk_next (Q := NotCallbackT) (n := .plain (.swap 0)) hctx hp
    (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n1 hc1 hp1 r1
  have hs1 : n1.start.state.stack = [Bytes.toU256 [0xa0], sel] := (step_swap (i := 0) hs (by rfl) r1).1
  apply walk_next (Q := NotCallbackT) (n := .plain (.dup 1)) hc1 hp1
    (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n2 hc2 hp2 r2
  have hs2 := (step_dup (by rw [hs1]; rfl) r2).1
  rw [hs1] at hs2
  apply walk_next (Q := NotCallbackT) (n := .push [0xfd, 0xd5, 0x8e] (by decide)) hc2 hp2
    (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n3 hc3 hp3 r3
  have hs3 := (step_push r3).1
  rw [hs2] at hs3
  apply walk_next (Q := NotCallbackT) (n := .plain .eq) hc3 hp3
    (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n4 hc4 hp4 r4
  have hs4 := (step_binary (op := .eq) rfl hs3 r4).1
  apply walk_next (Q := NotCallbackT) (n := .push [0x2c, 0xd5] (by decide)) hc4 hp4
    (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n5 hc5 hp5 r5
  have hs5 := (step_push r5).1
  rw [hs4] at hs5
  apply walk_jump (Q := NotCallbackT) (j := .jumpi) hc5 hp5
    (by rw [hcode]; exact op_jump (by decide +kernel)) (by decide)
  intro n6 r' hc6 hj hpc' hst'
  obtain ⟨hpcj, -, pb⟩ := jumpi_run hs5 hj
  have hz : U256.eqCheck (Bytes.toU256 [0xfd, 0xd5, 0x8e]) sel = 0 :=
    U256.eqCheck_eq_zero_iff.mpr (fun h => notPre _ (by simp only [preSels, List.mem_cons, true_or]) h.symm)
  have hs6 : n6.start.state.stack = [Bytes.toU256 [0xa0], sel] := by
    rw [← hst']
    have := pb.machine.stack
    change n5.start.state.stack = _ ++ r'.state.stack at this
    rw [hs5] at this
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm
  have hp6 : n6.start.pc = 0x23 := by
    rw [← hpc', hpcj, hp5]
    simp only [hz, ↓reduceIte]
    rfl
  apply walk_next (Q := NotCallbackT) (n := .plain .pop) hc6 hp6
    (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n7 hc7 hp7 r7
  have hs7 := (step_pop hs6 r7).1
  have hp7' : n7.start.pc = 0x24 := by rw [hp7]; rfl
  have mem (c : U256) (h : c ∈ preSels) : sel ≠ c := notPre c h
  refine rung (bs := [0x01, 0xff, 0xc9, 0xa7]) (ds := [0x2c, 0x16]) (hb := by decide) (hd := by decide)
    hc7 hcode hp7' hs7 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m1 hm1 hq1 hs1
  refine rung (bs := [0x09, 0x5b, 0xcd, 0xb6]) (ds := [0x2b, 0x6c]) (hb := by decide) (hd := by decide)
    hm1 hcode (p := 0x2f) hq1 hs1 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m2 hm2 hq2 hs2
  refine rung (bs := [0x0b, 0x0d, 0x9c, 0x09]) (ds := [0x2a, 0xe0]) (hb := by decide) (hd := by decide)
    hm2 hcode (p := 0x3a) hq2 hs2 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m3 hm3 hq3 hs3
  refine rung (bs := [0x11, 0xda, 0x60, 0xb4]) (ds := [0x2a, 0x85]) (hb := by decide) (hd := by decide)
    hm3 hcode (p := 0x45) hq3 hs3 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m4 hm4 hq4 hs4
  refine rung (bs := [0x15, 0x6e, 0x29, 0xf6]) (ds := [0x29, 0xd5]) (hb := by decide) (hd := by decide)
    hm4 hcode (p := 0x50) hq4 hs4 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m5 hm5 hq5 hs5
  refine rung (bs := [0x1e, 0x2e, 0xae, 0xaf]) (ds := [0x29, 0x9b]) (hb := by decide) (hd := by decide)
    hm5 hcode (p := 0x5b) hq5 hs5 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m6 hm6 hq6 hs6
  refine rung (bs := [0x23, 0x42, 0x66, 0xd7]) (ds := [0x26, 0xfc]) (hb := by decide) (hd := by decide)
    hm6 hcode (p := 0x66) hq6 hs6 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m7 hm7 hq7 hs7
  refine rung (bs := [0x2d, 0x77, 0x13, 0x89]) (ds := [0x26, 0x51]) (hb := by decide) (hd := by decide)
    hm7 hcode (p := 0x71) hq7 hs7 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m8 hm8 hq8 hs8
  refine rung (bs := [0x35, 0xfd, 0x63, 0x1a]) (ds := [0x25, 0xdd]) (hb := by decide) (hd := by decide)
    hm8 hcode (p := 0x7c) hq8 hs8 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m9 hm9 hq9 hs9
  refine rung (bs := [0x3d, 0xd4, 0x5a, 0xdb]) (ds := [0x25, 0x79]) (hb := by decide) (hd := by decide)
    hm9 hcode (p := 0x87) hq9 hs9 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m10 hm10 hq10 hs10
  refine rung (bs := [0x42, 0x6a, 0x84, 0x93]) (ds := [0x24, 0xf5]) (hb := by decide) (hd := by decide)
    hm10 hcode (p := 0x92) hq10 hs10 (mem _ (by simp only [preSels, List.mem_cons, true_or, or_true]))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m11 hm11 hq11 hs11
  refine rung (bs := [0x48, 0xc8, 0x94, 0x91]) (ds := [0x22, 0x6a]) (hb := by decide) (hd := by decide)
    hm11 hcode (p := 0x9d) hq11 hs11 hne
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro m12 hm12 hq12 hs12
  have hq12' : m12.start.pc = 0xa8 := hq12
  have hcode12 : m12.start.context.code = code := by rw [hm12, hcode]
  have hchk := checkA8
  have hscan := (scanIn_of_scanInB scanA8 : ScanIn (fun p a => notCallbackPc p a = true) notUnlockK _)
  rw [← hq12'] at hchk hscan
  rcases prefix_scan hc notCallback_closed _ m12 (Nat.lt_succ_self _) hcode12 0 [.unk]
      tailA8 0 [sel] [] hchk (by rw [hs12]; rfl) (.cons trivial .nil) hscan with h | ⟨hret, -⟩
  · exact fun x hx => NodeIn.pc (Q := NotCallbackT) (h x hx)
  · exact absurd hret (by decide)

/-- **The `unlockCallback` site is reached only by a call selecting `unlock`**: in every run of a
frame of the manager's code entered at pc `0` with an empty stack, a node at `0x234b` puts the
frame's selector word (the calldata's first word shifted right by `0xe0`) at `unlock(bytes)`'s. -/
theorem callback_site_selector {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x234b) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      unlockSelectorW := by
  by_contra hsel
  suffices h : ∀ x ∈ Frame.Run.spine F.run, NotCallbackT x.start.pc by
    have hq := h x hx
    rw [hxp] at hq
    exact absurd hq (by decide)
  have hc := Cert.checked_of_check cert_check
  generalize hctx : F.start.context = ctx at hcode hsel
  apply walk_next (Q := NotCallbackT) (n := (.push [0xa0] (by decide))) hctx hpc (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n1 hc1 hp1 r1
  have hs1 := (step_push r1).1
  rw [hst] at hs1
  apply walk_next (Q := NotCallbackT) (n := (.plain (.dup 0))) hc1 hp1 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n2 hc2 hp2 r2
  have hs2 := (step_dup (by rw [hs1]; rfl) r2).1
  rw [hs1] at hs2
  apply walk_next (Q := NotCallbackT) (n := (.push [0x40] (by decide))) hc2 hp2 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n3 hc3 hp3 r3
  have hs3 := (step_push r3).1
  rw [hs2] at hs3
  apply walk_next (Q := NotCallbackT) (n := (.plain .mstore)) hc3 hp3 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n4 hc4 hp4 r4
  have hs4 := (step_mstore hs3 r4).1
  apply walk_next (Q := NotCallbackT) (n := (.push [0x04] (by decide))) hc4 hp4 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n5 hc5 hp5 r5
  have hs5 := (step_push r5).1
  rw [hs4] at hs5
  apply walk_next (Q := NotCallbackT) (n := (.plain .calldatasize)) hc5 hp5 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n6 hc6 hp6 r6
  have hs6 := (step_calldatasize r6).1
  rw [hs5] at hs6
  apply walk_next (Q := NotCallbackT) (n := (.plain .lt)) hc6 hp6 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n7 hc7 hp7 r7
  have hs7 := (step_binary (op := .lt) rfl hs6 r7).1
  apply walk_next (Q := NotCallbackT) (n := (.plain .iszero)) hc7 hp7 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n8 hc8 hp8 r8
  have hs8 := (step_unary (op := .iszero) rfl hs7 r8).1
  apply walk_next (Q := NotCallbackT) (n := (.push [0x00, 0x12] (by decide))) hc8 hp8 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
  intro n9 hc9 hp9 r9
  have hs9 := (step_push r9).1
  rw [hs8] at hs9
  apply walk_jump (Q := NotCallbackT) (j := .jumpi) hc9 hp9 (by rw [hcode]; exact op_jump (by decide +kernel)) (by decide)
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
  · have hp10 : n10.start.pc = 0x0f := by rw [← hpc', hpcj, hp9]; simp only [hz, ↓reduceIte]; rfl
    have hscan := (scanIn_of_scanInB check0f_cb : ScanIn (fun p a => notCallbackPc p a = true) [] _)
    have hchk := check0f
    rw [← hp10] at hchk hscan
    rcases prefix_scan hc closedNil_cb _ n10 (Nat.lt_succ_self _) hcode10 0 [] t_000f_c0 0
        [] n10.start.state.stack hchk rfl .nil hscan with h | ⟨hret, -⟩
    · exact fun x hx => NodeIn.pc (Q := NotCallbackT) (h x hx)
    · exact absurd hret List.not_mem_nil
  · have hp10 : n10.start.pc = 0x12 := by rw [← hpc', hpcj]; simp only [hz, ↓reduceIte]; rfl
    apply walk_jump (Q := NotCallbackT) (j := .jumpdest) hc10 hp10 (by rw [hcode]; exact op_jump (by decide +kernel)) (by decide)
    intro n11 r'' hc11 hj11 hpc11 hst11
    obtain ⟨hpcd, -, hb⟩ := jumpdest_run hj11
    have hs11 : n11.start.state.stack = [Bytes.toU256 [0xa0]] := by
      rw [← hst11, ← hs10]; exact hb.machine.stack.symm
    have hp11 : n11.start.pc = 0x13 := by rw [← hpc11, hpcd, hp10]
    apply walk_next (Q := NotCallbackT) (n := (.push [] (by decide))) hc11 hp11 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
    intro n12 hc12 hp12 r12
    have hs12 := (step_push r12).1
    rw [hs11] at hs12
    apply walk_next (Q := NotCallbackT) (n := (.plain .calldataload)) hc12 hp12 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
    intro n13 hc13 hp13 r13
    have hs13 := (step_calldataload hs12 r13).1
    apply walk_next (Q := NotCallbackT) (n := (.push [0xe0] (by decide))) hc13 hp13 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
    intro n14 hc14 hp14 r14
    have hs14 := (step_push r14).1
    rw [hs13] at hs14
    apply walk_next (Q := NotCallbackT) (n := (.plain .shr)) hc14 hp14 (by rw [hcode]; exact op_next (by decide +kernel)) (by decide)
    intro n15 hc15 hp15 r15
    have hs15 := (step_binary_shift (op := .shr) rfl hs14 r15).1
    have hp15' : n15.start.pc = 0x18 := by rw [hp15]; rfl
    have hcode15 : n15.start.context.code = code := by rw [hc15, hcode]
    exact from18 hcode15 hp15' hs15 hsel

end Blanc.Lift.UniswapV4.PoolManager

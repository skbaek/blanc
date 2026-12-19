import Blanc.Lift.Usdc.Proxy.Lift
import Blanc.Lift.SpineAll
import Blanc.Lift.StepFacts
import Blanc.Lift.Store
import Blanc.Lift.WordBits
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Chain.DelegateSpine

/-! # The deployed USDC proxy's own steps

A walk of the certified FiatTokenProxy program (`Blanc.Lift.Usdc.Proxy.cert`) with `SpineAll`,
proving `Guard` at every node of a frame that runs the proxy code from its entry:

* `proxy_frame`: every node satisfies `Guard` relative to the frame's context and entry world.
* `proxy_operandSafe`: the frame is `OperandSafe` for a member set holding the entry
  implementation word, the shape `MemberOperandSafe` consumes.
* `proxy_store_or_delegate`: a frame stores (admin path) or delegates (everyone else), never both.
-/

namespace Blanc.V4.Usdc.ProxyWalk

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.Proxy Blanc.V4.Headline

/-- The 160-bit mask the proxy applies to addresses. -/
def mask160 : U256 := Nat.toU256 (2 ^ 160 - 1)

/-- The admin word in a world, for a frame context. -/
def admW (ctx : CallContext) (w : World) : U256 :=
  (w.state.get ctx.recipient).storage.get usdcAdminSlot.toU256

/-- The implementation word. -/
def implW (ctx : CallContext) (w : World) : U256 :=
  (w.state.get ctx.recipient).storage.get usdcImplSlot.toU256

/-- The selector word as the proxy's dispatcher computes it. -/
def selW (ctx : CallContext) : U256 :=
  (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) / Nat.toU256 (2 ^ 224)) &&& Nat.toU256 0xffffffff

/-- The first argument word, masked to an address, as the proxy decodes it. -/
def argW (ctx : CallContext) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD 4 32 0) &&& mask160

/-- `upgradeTo(address)`. -/
def selUpgradeTo : U256 := Nat.toU256 0x3659cfe6
/-- `upgradeToAndCall(address,bytes)`. -/
def selUpgradeToAndCall : U256 := Nat.toU256 0x4f1ef286
/-- `changeAdmin(address)`. -/
def selChangeAdmin : U256 := Nat.toU256 0x8f283970

/-- The operation a node runs. -/
abbrev opOf (x : Frame.Run.Node) : Option Op := x.start.context.code.getOp x.start.pc

/-- **What the proxy's own steps may do**, at one node, relative to the frame's context `ctx` and
its starting world `w`. At each delegation the world still equals `w`, and the six
operands select the implementation, the copied calldata and an empty output slice. -/
def Guard (ctx : CallContext) (w : World) (x : Frame.Run.Node) : Prop :=
  opOf x ≠ some (.halt .selfdestruct) ∧
  (∀ m, opOf x = some (.next (.message m)) → m = .call ∨ m = .delegatecall) ∧
  (opOf x = some (.next (.plain .sstore)) →
    ctx.caller.toU256 = admW ctx w &&& mask160 ∧
    ∃ k rest, x.start.state.stack = k :: argW ctx :: rest ∧
      ((k = usdcAdminSlot.toU256 ∧ selW ctx = selChangeAdmin) ∨
        (k = usdcImplSlot.toU256 ∧ (selW ctx = selUpgradeTo ∨ selW ctx = selUpgradeToAndCall)))) ∧
  (opOf x = some (.next (.message .call)) →
    ctx.caller.toU256 = admW ctx w &&& mask160 ∧ selW ctx = selUpgradeToAndCall ∧
    ∃ g rest, x.start.state.stack = g :: ctx.recipient.toU256 :: rest) ∧
  (opOf x = some (.next (.message .delegatecall)) →
    ctx.caller.toU256 ≠ admW ctx w &&& mask160 ∧
    x.start.state.world = w ∧
    (∃ M : Memory, x.start.state.memory.ByteEq
      (M.write 0 (ctx.calldata.sliceD 0 ctx.calldata.length.toU256.toNat 0))) ∧
    ∃ g rest, x.start.state.stack = g :: implW ctx w :: 0 ::
      ctx.calldata.length.toU256 :: 0 :: 0 :: rest)

/-- The operations the guard constrains. -/
def guarded : Option Op → Bool
  | some (.next (.plain .sstore)) => true
  | some (.next (.message _)) => true
  | some (.halt .selfdestruct) => true
  | _ => false

theorem guard_of_op {ctx : CallContext} {w : World} {x : Frame.Run.Node}
    (h : guarded (opOf x) = false) : Guard ctx w x := by
  refine ⟨fun e => ?_, fun m e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (rw [e] at h; cases h)

theorem quiet {ctx : CallContext} {w : World} {x : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert x f e) (h : guarded f.headOp = false) :
    Guard ctx w x :=
  guard_of_op (by rw [opOf, hs.headOp_eq]; exact h)

/-! ### Walk helpers -/

theorem push_eq {s s' : Frame.State} {v : U256} {xs : List U256} (h : s'.stack = v :: s.stack)
    (hs : s.stack = xs) : s'.stack = v :: xs := by
  rw [h, hs]

theorem pop1 {s s' : Frame.State} {d a : U256} {rest : List U256}
    (hs : s.stack = a :: rest) (pb : PopBurn [d] s s') : s'.stack = rest := by
  have h : s.stack = [d] ++ s'.stack := pb.machine.stack
  rw [hs] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact h.2.symm

theorem burn_eq {s s' : Frame.State} {xs : List U256} (hb : Burn s s') (hs : s.stack = xs) :
    s'.stack = xs := by
  rw [← hs]
  exact hb.machine.stack.symm

/-- A function's return, with the popped word. -/
theorem SpineAll.retPB {c : Cert} {Φ : Frame.Run.Node → Prop} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunPrefix c nd .ret endN) (here : Φ nd)
    (k : ∀ mid d, endN = some mid → nd.parentNext = some mid →
      PopBurn [d] nd.start.state mid.start.state → SpineAll Φ mid) : SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | ret d _ hpn pb => exact SpineAll.cons hpn here (k _ d rfl hpn pb)

theorem dup0 {ctx : CallContext} {s s' : Frame.State} {a : U256} {rest : List U256}
    (hs : s.stack = a :: rest) (run : NextOp.Run ctx s (.plain (.dup 0)) s') :
    s'.stack = a :: a :: rest := by
  rw [(step_dup (v := a) (by rw [hs]; rfl) run).1, hs]

theorem dup1 {ctx : CallContext} {s s' : Frame.State} {a b : U256} {rest : List U256}
    (hs : s.stack = a :: b :: rest) (run : NextOp.Run ctx s (.plain (.dup 1)) s') :
    s'.stack = b :: a :: b :: rest := by
  rw [(step_dup (v := b) (by rw [hs]; rfl) run).1, hs]

theorem dup2 {ctx : CallContext} {s s' : Frame.State} {a b c : U256} {rest : List U256}
    (hs : s.stack = a :: b :: c :: rest) (run : NextOp.Run ctx s (.plain (.dup 2)) s') :
    s'.stack = c :: a :: b :: c :: rest := by
  rw [(step_dup (v := c) (by rw [hs]; rfl) run).1, hs]

theorem dup3 {ctx : CallContext} {s s' : Frame.State} {a b c d : U256} {rest : List U256}
    (hs : s.stack = a :: b :: c :: d :: rest) (run : NextOp.Run ctx s (.plain (.dup 3)) s') :
    s'.stack = d :: a :: b :: c :: d :: rest := by
  rw [(step_dup (v := d) (by rw [hs]; rfl) run).1, hs]

theorem dup4 {ctx : CallContext} {s s' : Frame.State} {a b c d e : U256} {rest : List U256}
    (hs : s.stack = a :: b :: c :: d :: e :: rest) (run : NextOp.Run ctx s (.plain (.dup 4)) s') :
    s'.stack = e :: a :: b :: c :: d :: e :: rest := by
  rw [(step_dup (v := e) (by rw [hs]; rfl) run).1, hs]

theorem dup5 {ctx : CallContext} {s s' : Frame.State} {a b c d e f : U256} {rest : List U256}
    (hs : s.stack = a :: b :: c :: d :: e :: f :: rest) (run : NextOp.Run ctx s (.plain (.dup 5)) s') :
    s'.stack = f :: a :: b :: c :: d :: e :: f :: rest := by
  rw [(step_dup (v := f) (by rw [hs]; rfl) run).1, hs]

theorem dup6 {ctx : CallContext} {s s' : Frame.State} {a b c d e f g : U256} {rest : List U256}
    (hs : s.stack = a :: b :: c :: d :: e :: f :: g :: rest) (run : NextOp.Run ctx s (.plain (.dup 6)) s') :
    s'.stack = g :: a :: b :: c :: d :: e :: f :: g :: rest := by
  rw [(step_dup (v := g) (by rw [hs]; rfl) run).1, hs]

theorem dup7 {ctx : CallContext} {s s' : Frame.State} {a b c d e f g h : U256} {rest : List U256}
    (hs : s.stack = a :: b :: c :: d :: e :: f :: g :: h :: rest) (run : NextOp.Run ctx s (.plain (.dup 7)) s') :
    s'.stack = h :: a :: b :: c :: d :: e :: f :: g :: h :: rest := by
  rw [(step_dup (v := h) (by rw [hs]; rfl) run).1, hs]

/-- The operation a step runs. -/
def runOp {ctx : CallContext} {s s' : Frame.State} {n : NextOp} (_ : NextOp.Run ctx s n s') : NextOp :=
  n

/-- Normalizes the stack after a `SWAP`. -/
macro "stk_norm" : tactic => `(tactic| (try simp only [Fin.isValue, Fin.val_zero, Fin.val_one,
  Fin.val_two, List.set_cons_zero, List.set_cons_succ] at *))

set_option hygiene false in
/-- The stack after one non-jump step. -/
macro "stk" : tactic => `(tactic| (
  first
  | (have _hop : runOp run = (.plain .gas) := rfl; replace hst := push_eq (step_gas run).1 hst)
  | (have _hop : runOp run = (.push _ _) := rfl; replace hst := push_eq (step_push run).1 hst)
  | (have _hop : runOp run = (.plain (.dup 0)) := rfl; replace hst := dup0 hst run)
  | (have _hop : runOp run = (.plain (.dup 1)) := rfl; replace hst := dup1 hst run)
  | (have _hop : runOp run = (.plain (.dup 2)) := rfl; replace hst := dup2 hst run)
  | (have _hop : runOp run = (.plain (.dup 3)) := rfl; replace hst := dup3 hst run)
  | (have _hop : runOp run = (.plain (.dup 4)) := rfl; replace hst := dup4 hst run)
  | (have _hop : runOp run = (.plain (.dup 5)) := rfl; replace hst := dup5 hst run)
  | (have _hop : runOp run = (.plain (.dup 6)) := rfl; replace hst := dup6 hst run)
  | (have _hop : runOp run = (.plain (.dup 7)) := rfl; replace hst := dup7 hst run)
  | (have _hop : runOp run = (.plain (.swap _)) := rfl; replace hst := (step_swap hst rfl run).1; try simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.set_cons_zero, List.set_cons_succ] at hst)
  | (have _hop : runOp run = (.plain .pop) := rfl; replace hst := (step_pop hst run).1)
  | (have _hop : runOp run = (.plain .and) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .eq) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .mul) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .sub) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .add) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .lt) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .gt) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .div) := rfl; replace hst := (step_binary rfl hst run).1)
  | (have _hop : runOp run = (.plain .iszero) := rfl; replace hst := (step_unary rfl hst run).1)
  | (have _hop : runOp run = (.plain .caller) := rfl; replace hst := push_eq (step_caller run).1 hst)
  | (have _hop : runOp run = (.plain .address) := rfl; replace hst := push_eq (step_address run).1 hst)
  | (have _hop : runOp run = (.plain .callvalue) := rfl; replace hst := push_eq (step_callvalue run).1 hst)
  | (have _hop : runOp run = (.plain .calldatasize) := rfl; replace hst := push_eq (step_calldatasize run).1 hst)
  | (have _hop : runOp run = (.plain .returndatasize) := rfl; replace hst := push_eq (step_returndatasize run).1 hst)
  | (have _hop : runOp run = (.plain .calldataload) := rfl; replace hst := (step_calldataload hst run).1)
  | (have _hop : runOp run = (.plain .sload) := rfl; replace hst := (step_sload hst run).1; try rw [hw] at hst)
  | (have _hop : runOp run = (.plain .mload) := rfl; replace hst := (step_mload hst run).1)
  | (have _hop : runOp run = (.plain .mstore) := rfl; replace hst := (step_mstore hst run).1)
  | (have _hop : runOp run = (.plain .calldatacopy) := rfl; replace hst := (step_calldatacopy hst run).1)
  | (have _hop : runOp run = (.plain (.log 1)) := rfl; replace hst := (step_log (topics := [_]) hst rfl run).1)
  | (have _hop : runOp run = (.plain .returndatacopy) := rfl; replace hst := (step_returndatacopy hst run).1)))

set_option hygiene false in
/-- One non-jump step, world kept. -/
macro "pw" : tactic => `(tactic| (
  refine SpineAll.next hs (quiet hs rfl) fun nx hpn run hc' hpc hs' => ?_
  rw [hc] at run
  stk
  replace hw := (NextOp.Run.world_eq_of_preservesWorld rfl run).trans hw
  replace hc := hc'.trans hc
  replace hs := hs'
  clear _hop hc' hpn run hs' hpc))

set_option hygiene false in
/-- One non-jump step, world not tracked. -/
macro "pn" : tactic => `(tactic| (
  refine SpineAll.next hs (quiet hs rfl) fun nx hpn run hc' hpc hs' => ?_
  rw [hc] at run
  stk
  replace hc := hc'.trans hc
  replace hs := hs'
  clear _hop hc' hpn run hs' hpc))

set_option hygiene false in
/-- A `JUMPDEST`, world kept. -/
macro "pd" : tactic => `(tactic| (
  refine SpineAll.dest hs (quiet hs rfl) fun nx hpn hb hc' hs' => ?_
  replace hw := (Burn.world_eq hb).trans hw
  replace hst := burn_eq hb hst
  replace hc := hc'.trans hc
  replace hs := hs'
  clear hc' hpn hb hs'))

set_option hygiene false in
/-- A `JUMPDEST`, world not tracked. -/
macro "pdn" : tactic => `(tactic| (
  refine SpineAll.dest hs (quiet hs rfl) fun nx hpn hb hc' hs' => ?_
  replace hst := burn_eq hb hst
  replace hc := hc'.trans hc
  replace hs := hs'
  clear hc' hpn hb hs'))

theorem adminKey : Bytes.toU256 [1] * Bytes.toU256 [0x10, 0xd6, 0xa5, 0x4a, 0x47, 0x54, 0xc8, 0x86,
    0x9d, 0x68, 0x86, 0xb5, 0xf5, 0xd7, 0xfb, 0xfa, 0x5b, 0x45, 0x22, 0x23, 0x7e, 0xa5, 0xc6, 0x0d,
    0x11, 0xbc, 0x4e, 0x7a, 0x1f, 0xf9, 0x39, 0x0b] = usdcAdminSlot.toU256 := by decide +kernel

theorem implKey : Bytes.toU256 [1] * Bytes.toU256 [0x70, 0x50, 0xc9, 0xe0, 0xf4, 0xca, 0x76, 0x9c,
    0x69, 0xbd, 0x3a, 0x8e, 0xf7, 0x40, 0xbc, 0x37, 0x93, 0x4f, 0x8e, 0x2c, 0x03, 0x6e, 0x5a, 0x72,
    0x3f, 0xd8, 0xee, 0x04, 0x8e, 0xd3, 0xf8, 0xc3] = usdcImplSlot.toU256 := by decide +kernel

/-- A tree with no jump, call or return, whose operations the guard does not constrain. -/
def leafQuiet : SFunc → Bool
  | .next n f => !guarded (some (.next n)) && leafQuiet f
  | .dest f => leafQuiet f
  | .branch f g => leafQuiet f && leafQuiet g
  | .last l => !guarded (some (.halt l))
  | .pcAt _ f => leafQuiet f
  | _ => false

theorem leafAll {ctx : CallContext} {w : World} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert nd f endN)
    (hf : leafQuiet f = true) : SpineAll (Guard ctx w) nd := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [leafQuiet, Bool.and_eq_true] at hf
    exact SpineAll.cons hpn (guard_of_op (by rw [opOf, hop]; rfl)) (ih hf.1)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [leafQuiet, Bool.and_eq_true] at hf
    exact SpineAll.cons hpn (guard_of_op (by rw [opOf, hop]; rfl)) (ih hf.2)
  | next hop _ hpn _ _ ih =>
    simp only [leafQuiet, Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact SpineAll.cons hpn (guard_of_op (by rw [opOf, hop]; exact hf.1)) (ih hf.2)
  | dest hop hpn _ _ ih =>
    exact SpineAll.cons hpn (guard_of_op (by rw [opOf, hop]; rfl)) (ih hf)
  | last hop _ hpn _ =>
    simp only [leafQuiet, Bool.not_eq_true'] at hf
    exact SpineAll.last hpn (guard_of_op (by rw [opOf, hop]; exact hf))
  | pcAt hop _ hpn _ _ _ ih =>
    exact SpineAll.cons hpn (guard_of_op (by rw [opOf, hop]; rfl)) (ih hf)
  | cut hop hpn =>
    refine SpineAll.last hpn (guard_of_op ?_)
    rw [opOf, hop]
    rename_i f
    cases f <;> try rfl
    all_goals
      simp only [leafQuiet, Bool.and_eq_true, Bool.not_eq_true'] at hf
      first | exact hf.1 | exact hf
  | _ => simp only [leafQuiet, Bool.false_eq_true] at hf

set_option hygiene false in
/-- A conditional jump inside the tree, world kept: two goals, falling through first, each with
`hb` (the popped condition) and the stack below it. -/
macro "pbw" : tactic => `(tactic| (
  refine SpineAll.branch hs (quiet hs rfl) (fun nx d hpn pb hc' hs' => ?_)
    (fun nx d cnd hnz hpn pb hc' hs' => ?_) <;>
  (obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
   replace hst := hst'
   replace hw := pb.world_eq.trans hw
   replace hc := hc'.trans hc
   replace hs := hs'
   clear hc' hpn pb hs' hst')))

set_option hygiene false in
/-- A conditional jump inside the tree, world not tracked. -/
macro "pbn" : tactic => `(tactic| (
  refine SpineAll.branch hs (quiet hs rfl) (fun nx d hpn pb hc' hs' => ?_)
    (fun nx d cnd hnz hpn pb hc' hs' => ?_) <;>
  (obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
   replace hst := hst'
   replace hc := hc'.trans hc
   replace hs := hs'
   clear hc' hpn pb hs' hst')))

set_option hygiene false in
/-- A conditional jump to entry `n` (tree `t`), world kept: falling through first. -/
macro "pbtw " n:num ", " t:term : tactic => `(tactic| (
  refine SpineAll.branchTo hs (quiet hs rfl) (fun nx d hpn pb hc' hs' => ?_)
    (fun nx g d cnd hnz hg hpn pb hc' hs' => ?_)
  rotate_left
  · cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
  all_goals
   (obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
    replace hst := hst'
    replace hw := pb.world_eq.trans hw
    replace hc := hc'.trans hc
    replace hs := hs'
    clear hc' hpn pb hs' hst')))

set_option hygiene false in
/-- A jump to entry `n` (tree `t`), world kept. -/
macro "pjw " n:num ", " t:term : tactic => `(tactic| (
  refine SpineAll.jump hs (quiet hs rfl) fun nx g d hg hpn pb hc' hs' => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
  replace hst := pop1 hst pb
  replace hw := pb.world_eq.trans hw
  replace hc := hc'.trans hc
  replace hs := hs'
  clear hc' hpn pb hs'))

set_option hygiene false in
/-- A jump to entry `n` (tree `t`), world not tracked. -/
macro "pjn " n:num ", " t:term : tactic => `(tactic| (
  refine SpineAll.jump hs (quiet hs rfl) fun nx g d hg hpn pb hc' hs' => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
  replace hst := pop1 hst pb
  replace hc := hc'.trans hc
  replace hs := hs'
  clear hc' hpn pb hs'))

set_option hygiene false in
/-- A call of entry `n` (tree `t`) walked by `l` (world kept); the walk goes on where it
returns, with `hst`, `hw` and `hc` from `l`'s continuation and `extra` its other facts. -/
macro "pcw " n:num ", " t:term ", " l:term : tactic => `(tactic| (
  refine SpineAll.callNext hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
    (fun nx mid g d hg hpn pb sub hmc hs' => ?_)
  · cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
    exact $l sub (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) (pop1 hst pb)
      (fun _ h => nomatch h)
  cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
  refine $l sub (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) (pop1 hst pb)
    fun mid' he hc2 hw2 hst2 => ?_
  cases Option.some.inj he
  replace hs := hs'
  replace hc := hc2
  replace hw := hw2
  replace hst := hst2
  clear hs' hc2 hw2 hst2 hmc sub pb hpn))

set_option hygiene false in
/-- A call of entry `n` (tree `t`, walked by `l`) whose continuation is free of guarded
operations under entry mask `m`. -/
macro "pce " n:num ", " t:term ", " l:term ", " m:term : tactic => `(tactic| (
  refine SpineAll.callNext hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
    (fun nx mid g d hg hpn pb sub hmc hs' => ?_)
  · cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
    exact $l sub (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) (pop1 hst pb)
      (fun _ h => nomatch h)
  cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
  exact $l sub (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) (pop1 hst pb)
    fun mid' he => by cases Option.some.inj he; exact quietRegion $m hs' rfl k))

theorem maskBytes : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := by decide +kernel

theorem argW_eq (ctx : CallContext) : (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).and
    (Bytes.toU256 (List.sliceD ctx.calldata (Bytes.toU256 [4]).toNat 32 0)) = argW ctx := by
  change (_ : U256) &&& _ = _
  rw [maskBytes, WordBits.U256.and_comm]
  rfl

theorem caller_mask (a : Address) : mask160 &&& a.toU256 = a.toU256 := by
  rw [WordBits.U256.and_comm]; exact Address.toU256_and_mask160 a

theorem iszero3_ne {x : U256}
    (h : U256.eqCheck (U256.eqCheck (U256.eqCheck x 0) 0) 0 ≠ 0) : x = 0 := by
  by_contra hx
  exact h (by rw [U256.eqCheck_eq_zero_iff.mpr hx]; decide +kernel)

theorem iszero3_eq {x : U256}
    (h : U256.eqCheck (U256.eqCheck (U256.eqCheck x 0) 0) 0 = 0) : x ≠ 0 := by
  intro hx; subst hx; exact absurd h (by decide +kernel)

/-! ### `_admin()` (entry 8) -/

theorem admin_walk {ctx : CallContext} {W w : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06a8_c8 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = w) (hst : nd.start.state.stack = ret :: rest)
    (k : ∀ mid, endN = some mid → mid.start.context = ctx → mid.start.state.world = w →
      mid.start.state.stack = admW ctx w :: rest → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_06a8_c8] at hs
  pd
  iterate 7 pw
  iterate 6 pw
  refine SpineAll.retPB hs (quiet hs rfl) fun mid d he hpn pb => ?_
  refine k mid he (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) ?_
  rw [pop1 hst pb, adminKey]
  rfl

/-! ### `_implementation()` (entry 14) -/

theorem impl_walk {ctx : CallContext} {W w : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0651_c14 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = w) (hst : nd.start.state.stack = ret :: rest)
    (k : ∀ mid, endN = some mid → mid.start.context = ctx → mid.start.state.world = w →
      mid.start.state.stack = implW ctx w :: rest → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0651_c14] at hs
  pd
  iterate 7 pw
  iterate 6 pw
  refine SpineAll.retPB hs (quiet hs rfl) fun mid d he hpn pb => ?_
  refine k mid he (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) ?_
  rw [pop1 hst pb, implKey]
  rfl

/-- Entry 31 (`Proxy._willFallback`, empty). -/
theorem base_walk {ctx : CallContext} {W w : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0777_c31 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = w) (hst : nd.start.state.stack = ret :: rest)
    (k : ∀ mid, endN = some mid → mid.start.context = ctx → mid.start.state.world = w →
      mid.start.state.stack = rest → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0777_c31] at hs
  pd
  refine SpineAll.retPB hs (quiet hs rfl) fun mid d he hpn pb => ?_
  exact k mid he (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw]) (pop1 hst pb)

/-! ### `_willFallback()` (entry 22): the caller is not the admin -/

theorem willFallback_walk {ctx : CallContext} {W w : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0576_c22 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = w) (hst : nd.start.state.stack = ret :: rest)
    (k : ∀ mid, endN = some mid → mid.start.context = ctx → mid.start.state.world = w →
      mid.start.state.stack = rest → ctx.caller.toU256 ≠ admW ctx w &&& mask160 →
      SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0576_c22] at hs
  pd
  pw
  pw
  pcw 8, t_06a8_c8, admin_walk
  dsimp only [t_057e_c22] at hs
  pd
  iterate 10 pw
  pbw
  · exact leafAll hs rfl
  · dsimp only [t_0647_c22] at hs
    have hne : ctx.caller.toU256 ≠ admW ctx w &&& mask160 := by
      have h0 := U256.eqCheck_eq_zero_iff.mp (iszero3_ne (hb ▸ hnz))
      rw [maskBytes] at h0
      intro heq
      apply h0
      change mask160 &&& _ = mask160 &&& _
      rw [caller_mask, heq, WordBits.U256.and_comm]
    pd
    pw
    pw
    pcw 31, t_0777_c31, base_walk
    dsimp only [t_064f_c22] at hs
    pd
    refine SpineAll.retPB hs (quiet hs rfl) fun mid d he hpn pb => ?_
    exact k mid he (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw])
      (pop1 hst pb) hne

/-! ### `_delegate(_implementation())` -/

theorem guard_delegate {ctx : CallContext} {W : World} {x : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert x (.next (.message .delegatecall) f) e)
    (hne : ctx.caller.toU256 ≠ admW ctx W &&& mask160) {g : U256} {rest : List U256}
    (hw : x.start.state.world = W)
    {M : Memory} (hm : x.start.state.memory =
      M.write 0 (ctx.calldata.sliceD 0 ctx.calldata.length.toU256.toNat 0))
    (hst : x.start.state.stack = g :: implW ctx W :: 0 ::
      ctx.calldata.length.toU256 :: 0 :: 0 :: rest) : Guard ctx W x := by
  have hop : opOf x = some (.next (.message .delegatecall)) := hs.headOp_eq
  refine ⟨fun h => ?_, fun m h => ?_, fun h => ?_, fun h => ?_, fun _ =>
    ⟨hne, hw, ⟨M, by rw [hm]; exact Memory.ByteEq.refl _⟩, g, rest, hst⟩⟩
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h; exact .inr rfl
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h

set_option hygiene false in
/-- Preserve the copy of calldata as the delegate operands are pushed. -/
local macro "input_step " effect:term : tactic => `(tactic| (
  refine SpineAll.next hs (quiet hs rfl) fun nx hpn run hc' hpc hs' => ?_
  rw [hc] at run
  replace hm := ($effect).2.1.trans hm
  stk
  replace hw := (NextOp.Run.world_eq_of_preservesWorld rfl run).trans hw
  replace hc := hc'.trans hc
  replace hs := hs'
  clear _hop hc' hpn run hs' hpc))

/-- `Proxy._delegate` (entry 23 and its copies), entered with the implementation word on top. -/
theorem delegate_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0682_c23 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hst : nd.start.state.stack = implW ctx W :: rest)
    (hne : ctx.caller.toU256 ≠ admW ctx W &&& mask160) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0682_c23] at hs
  pd
  iterate 3 pw
  refine SpineAll.next hs (quiet hs rfl) fun nx hpn run hc' hpc hs' => ?_
  rw [hc] at run
  obtain ⟨hst', hm, hw'⟩ := step_calldatacopy hst run
  replace hs := hs'
  replace hst := hst'
  replace hw := hw'.trans hw
  replace hc := hc'.trans hc
  clear hpn run hpc hs' hc' hst' hw'
  input_step (step_push run)
  input_step (step_dup (v := 0) (by rw [hst]; rfl) run)
  input_step (step_calldatasize run)
  input_step (step_push run)
  input_step (step_dup (v := implW ctx W) (by rw [hst]; rfl) run)
  input_step (step_gas run)
  exact SpineAll.next hs (guard_delegate hs hne hw hm hst) fun nx _ _ _ _ hs' => leafAll hs' rfl

/-- The fallback path (`Proxy._fallback`), parametric in the entry of its `_delegate` copy. -/
def fbTree (j : Nat) : SFunc :=
  .dest (.next (.push [0x02, 0x01] (by decide)) (.next (.push [0x05, 0x76] (by decide))
    (.callNext 22 (.dest (.next (.push [0x02, 0x11] (by decide)) (.next (.push [0x02, 0x0c] (by decide))
      (.next (.push [0x06, 0x51] (by decide)) (.callNext 14 (.dest (.next (.push [0x06, 0x82] (by decide))
        (.jump j)))))))))))

theorem fallback_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {rest : List U256} {j : Nat}
    (hj : cert.prog[j]? = some t_0682_c23)
    (hs : SFunc.RunPrefix cert nd (fbTree j) endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hst : nd.start.state.stack = rest) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [fbTree] at hs
  pd
  pw
  pw
  refine SpineAll.callNext hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
    (fun nx mid g d hg hpn pb sub hmc hs' => ?_)
  · cases Option.some.inj (hg.symm.trans (show cert.prog[22]? = some t_0576_c22 from rfl))
    exact willFallback_walk sub (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw])
      (pop1 hst pb) (fun _ h => nomatch h)
  cases Option.some.inj (hg.symm.trans (show cert.prog[22]? = some t_0576_c22 from rfl))
  refine willFallback_walk sub (by rw [(parentNext_context hpn).1, hc]) (by rw [pb.world_eq, hw])
    (pop1 hst pb) fun mid' he hc2 hw2 hst2 hne => ?_
  cases Option.some.inj he
  replace hs := hs'
  replace hc := hc2
  replace hw := hw2
  replace hst := hst2
  clear hs' hc2 hw2 hst2 hmc sub pb hpn
  pd
  pw
  pw
  pw
  pcw 14, t_0651_c14, impl_walk
  pd
  pw
  refine SpineAll.jump hs (quiet hs rfl) fun nx g d hg hpn pb hc' hs' => ?_
  cases Option.some.inj (hg.symm.trans hj)
  exact delegate_walk hs' (hc'.trans hc) (pb.world_eq.trans hw) (pop1 hst pb) hne

/-! ### Calls whose return the certificate's frame annotation describes -/

/-- A call of a checked entry, with the stack the caller resumes on, from the entry's annotation. -/
theorem SpineAll.callNextS {c : Cert} {Φ : Frame.Run.Node → Prop} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {idx : Nat} (hs : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (here : Φ nd)
    (halts : ∀ nx g d, c.prog[idx]? = some g → nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state → SFunc.RunPrefix c nx g none → SpineAll Φ nx)
    (returns : ∀ nx mid g d e, c.entries[idx]? = some e → c.prog[idx]? = some g →
      nd.parentNext = some nx → PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx g (some mid) →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ nx.start.state.stack.drop e.frame.length) →
      mid.start.context = nd.start.context → SFunc.RunPrefix c mid f endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | callHalt d hg _ hpn pb hs' => exact SpineAll.cons hpn here (halts _ _ d hg hpn pb hs')
  | callRet d he hg _ hpn pb sub hstack cont =>
    exact SpineAll.cons hpn here (returns _ _ _ d _ he hg hpn pb sub hstack
      (sub.end_context.1.trans (parentNext_context hpn).1) cont)

/-- The operations the guard leaves free. -/
def notG (o : Option Op) : Bool := !guarded o

/-- No entry admitted. -/
def noMask : List Bool := List.replicate cert.prog.length false

theorem noMask_ok : entriesOpsOk notG cert.prog noMask = true := by decide +kernel

/-- **A region of free operations** satisfies the guard; at its return the caller's walk goes on. -/
theorem quietRegion {ctx : CallContext} {W : World} {mask : List Bool}
    (hent : entriesOpsOk notG cert.prog mask = true) {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert nd f endN)
    (hf : f.opsOk notG mask = true)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd :=
  hs.spineAll_of_tree (inv := fun _ => True) hent
    (fun x _ hok => guard_of_op (by simp only [notG, Bool.not_eq_true'] at hok; exact hok))
    (fun _ _ _ _ _ => trivial) hf trivial fun mid h _ => k mid h

theorem guard_sstore {ctx : CallContext} {W : World} {x : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert x (.next (.plain .sstore) f) e)
    (hcal : ctx.caller.toU256 = admW ctx W &&& mask160) {key : U256} {rest : List U256}
    (hst : x.start.state.stack = key :: argW ctx :: rest)
    (hk : (key = usdcAdminSlot.toU256 ∧ selW ctx = selChangeAdmin) ∨
        (key = usdcImplSlot.toU256 ∧ (selW ctx = selUpgradeTo ∨ selW ctx = selUpgradeToAndCall))) :
    Guard ctx W x := by
  have hop : opOf x = some (.next (.plain .sstore)) := hs.headOp_eq
  refine ⟨fun h => ?_, fun m h => ?_, fun _ => ⟨hcal, key, rest, hst, hk⟩, fun h => ?_, fun h => ?_⟩ <;>
    (rw [hop] at h; cases h)

theorem guard_call {ctx : CallContext} {W : World} {x : Frame.Run.Node} {f : SFunc}
    {e : Option Frame.Run.Node} (hs : SFunc.RunPrefix cert x (.next (.message .call) f) e)
    (hcal : ctx.caller.toU256 = admW ctx W &&& mask160) (hsel : selW ctx = selUpgradeToAndCall)
    {g : U256} {rest : List U256}
    (hst : x.start.state.stack = g :: ctx.recipient.toU256 :: rest) : Guard ctx W x := by
  have hop : opOf x = some (.next (.message .call)) := hs.headOp_eq
  refine ⟨fun h => ?_, fun m h => ?_, fun h => ?_, fun _ => ⟨hcal, hsel, g, rest, hst⟩, fun h => ?_⟩
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h; exact .inl rfl
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h

/-! ### `_setImplementation` (entry 25) -/

theorem setImpl_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0779_c25 endN) (hc : nd.start.context = ctx)
    (hcal : ctx.caller.toU256 = admW ctx W &&& mask160)
    (hsel : selW ctx = selUpgradeTo ∨ selW ctx = selUpgradeToAndCall)
    (hst : nd.start.state.stack = argW ctx :: ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0779_c25] at hs
  pdn
  iterate 4 pn
  refine SpineAll.callNextS hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
    (fun nx mid g d e he hg hpn pb sub hS hmc hs' => ?_)
  · cases Option.some.inj (hg.symm.trans (show cert.prog[32]? = some t_084b_c32 from rfl))
    exact quietRegion noMask_ok sub rfl fun _ h => nomatch h
  cases Option.some.inj (hg.symm.trans (show cert.prog[32]? = some t_084b_c32 from rfl))
  cases Option.some.inj (he.symm.trans (show cert.entries[32]? = some ⟨0x84b, [.unk, .ret], 1⟩ from rfl))
  refine quietRegion noMask_ok sub rfl fun mid' h => ?_
  cases Option.some.inj h
  obtain ⟨S1, hlen, hmid⟩ := hS
  obtain ⟨b, rfl⟩ : ∃ b, S1 = [b] := by
    match S1, hlen with
    | [b], _ => exact ⟨b, rfl⟩
  rw [pop1 hst pb] at hmid
  replace hst := hmid
  replace hc := hmc.trans hc
  replace hs := hs'
  clear hs' hmc sub pb hpn hmid hlen
  simp only [List.cons_append, List.nil_append] at hst
  pdn
  pn
  pn
  pn
  pbn
  · exact leafAll hs rfl
  · pdn
    iterate 7 pn
    rw [implKey] at hst
    exact SpineAll.next hs (guard_sstore hs hcal hst (.inr ⟨rfl, hsel⟩)) fun nx _ _ _ _ hs' =>
      quietRegion noMask_ok hs' rfl k

/-! ### `_upgradeTo` (entry 9) and `_setAdmin` (entry 17) -/

theorem upgradeTo_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06d9_c9 endN) (hc : nd.start.context = ctx)
    (hcal : ctx.caller.toU256 = admW ctx W &&& mask160)
    (hsel : selW ctx = selUpgradeTo ∨ selW ctx = selUpgradeToAndCall)
    (hst : nd.start.state.stack = argW ctx :: ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_06d9_c9] at hs
  pdn
  iterate 3 pn
  refine SpineAll.callNext hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
    (fun nx mid g d hg hpn pb sub hmc hs' => ?_)
  · cases Option.some.inj (hg.symm.trans (show cert.prog[25]? = some t_0779_c25 from rfl))
    exact setImpl_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal hsel (pop1 hst pb)
      fun _ h => nomatch h
  cases Option.some.inj (hg.symm.trans (show cert.prog[25]? = some t_0779_c25 from rfl))
  refine setImpl_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal hsel (pop1 hst pb)
    fun mid' h => ?_
  cases Option.some.inj h
  exact quietRegion noMask_ok hs' rfl k

theorem setAdmin_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0748_c17 endN) (hc : nd.start.context = ctx)
    (hcal : ctx.caller.toU256 = admW ctx W &&& mask160) (hsel : selW ctx = selChangeAdmin)
    (hst : nd.start.state.stack = argW ctx :: ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0748_c17] at hs
  pdn
  iterate 8 pn
  rw [adminKey] at hst
  exact SpineAll.next hs (guard_sstore hs hcal hst (.inl ⟨rfl, hsel⟩)) fun nx _ _ _ _ hs' =>
    quietRegion noMask_ok hs' rfl k

/-! ### The admin check -/

theorem cal_of_eq {c a : U256}
    (h : U256.eqCheck (U256.eqCheck (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] &&& c)
      (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] &&& a)) 0 = 0)
    (hc : mask160 &&& c = c) : c = a &&& mask160 := by
  have h1 := U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp h)
  rw [maskBytes, hc] at h1
  rw [h1, WordBits.U256.and_comm]

/-- Entry `j` holds a copy of `_delegate`. -/
def mask10 : List Bool := noMask.set 10 true

theorem mask10_ok : entriesOpsOk notG cert.prog mask10 = true := by decide +kernel

/-- Admits entry 12. -/
def mask12 : List Bool := noMask.set 12 true

theorem mask12_ok : entriesOpsOk notG cert.prog mask12 = true := by decide +kernel

/-- Admits entries 14 and 15. -/
def mask1415 : List Bool := (noMask.set 14 true).set 15 true

theorem mask1415_ok : entriesOpsOk notG cert.prog mask1415 = true := by decide +kernel

/-- Admits entries 8 and 20. -/
def mask0820 : List Bool := (noMask.set 8 true).set 20 true

theorem mask0820_ok : entriesOpsOk notG cert.prog mask0820 = true := by decide +kernel

/-- Admits entry 18. -/
def mask18 : List Bool := noMask.set 18 true

theorem mask18_ok : entriesOpsOk notG cert.prog mask18 = true := by decide +kernel

set_option hygiene false in
/-- A jump to the fallback at entry `n`, whose `_delegate` copy is entry `j`. -/
macro "pfb " n:num ", " j:num : tactic => `(tactic| (
  refine SpineAll.jump hs (quiet hs rfl) fun nx g d hg hpn pb hc' hs' => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some (fbTree $j) from rfl))
  exact fallback_walk (show cert.prog[$j]? = some t_0682_c23 from rfl) hs' (hc'.trans hc)
    (pb.world_eq.trans hw) rfl))

/-! ### `upgradeTo` behind `ifAdmin` (entry 1) -/

theorem upgradeToAdmin_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0213_c1 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hsel : selW ctx = selUpgradeTo)
    (hst : nd.start.state.stack = argW ctx :: ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0213_c1] at hs
  pd
  pw
  pw
  pcw 8, t_06a8_c8, admin_walk
  dsimp only [t_021b_c1] at hs
  pd
  iterate 8 pw
  pbw
  · have hcal := cal_of_eq hb (caller_mask _)
    dsimp only [t_024f_c1] at hs
    iterate 3 pw
    refine SpineAll.callNext hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
      (fun nx mid g d hg hpn pb sub hmc hs' => ?_)
    · cases Option.some.inj (hg.symm.trans (show cert.prog[9]? = some t_06d9_c9 from rfl))
      exact upgradeTo_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal (.inl hsel)
        (pop1 hst pb) fun _ h => nomatch h
    cases Option.some.inj (hg.symm.trans (show cert.prog[9]? = some t_06d9_c9 from rfl))
    refine upgradeTo_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal (.inl hsel)
      (pop1 hst pb) fun mid' h => ?_
    cases Option.some.inj h
    exact quietRegion mask10_ok hs' rfl k
  · dsimp only [t_025c_c1] at hs
    pd
    pw
    pw
    pfb 11, 26

/-! ### `changeAdmin` behind `ifAdmin` (entry 4) -/

theorem changeAdmin_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0360_c4 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hsel : selW ctx = selChangeAdmin)
    (hst : nd.start.state.stack = argW ctx :: ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0360_c4] at hs
  pd
  pw
  pw
  pcw 8, t_06a8_c8, admin_walk
  dsimp only [t_0368_c4] at hs
  pd
  iterate 8 pw
  pbw
  · have hcal := cal_of_eq hb (caller_mask _)
    dsimp only [t_039c_c4] at hs
    iterate 11 pw
    pbw
    · exact leafAll hs rfl
    · dsimp only [t_0466_c4] at hs
      pd
      pw
      pw
      pw
      pcw 8, t_06a8_c8, admin_walk
      dsimp only [t_048f_c4] at hs
      pdn
      iterate 10 pn
      iterate 10 pn
      iterate 10 pn
      iterate 6 pn
      refine SpineAll.callNext hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
        (fun nx mid g d hg hpn pb sub hmc hs' => ?_)
      · cases Option.some.inj (hg.symm.trans (show cert.prog[17]? = some t_0748_c17 from rfl))
        exact setAdmin_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal hsel (pop1 hst pb)
          fun _ h => nomatch h
      cases Option.some.inj (hg.symm.trans (show cert.prog[17]? = some t_0748_c17 from rfl))
      refine setAdmin_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal hsel (pop1 hst pb)
        fun mid' h => ?_
      cases Option.some.inj h
      exact quietRegion mask18_ok hs' rfl k
  · dsimp only [t_0512_c4] at hs
    pd
    pw
    pw
    pfb 19, 29

/-! ### `upgradeToAndCall` behind `ifAdmin` (entry 2) -/

theorem upgradeToAndCall_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0268_c2 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hsel : selW ctx = selUpgradeToAndCall)
    (hst : nd.start.state.stack = a :: b :: argW ctx :: ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0268_c2] at hs
  pd
  pw
  pw
  pcw 8, t_06a8_c8, admin_walk
  dsimp only [t_0270_c2] at hs
  pd
  iterate 8 pw
  pbw
  · have hcal := cal_of_eq hb (caller_mask _)
    dsimp only [t_02a4_c2] at hs
    iterate 3 pw
    refine SpineAll.callNextS hs (quiet hs rfl) (fun nx g d hg hpn pb sub => ?_)
      (fun nx mid g d e he hg hpn pb sub hS hmc hs' => ?_)
    · cases Option.some.inj (hg.symm.trans (show cert.prog[9]? = some t_06d9_c9 from rfl))
      exact upgradeTo_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal (.inr hsel)
        (pop1 hst pb) fun _ h => nomatch h
    cases Option.some.inj (hg.symm.trans (show cert.prog[9]? = some t_06d9_c9 from rfl))
    cases Option.some.inj (he.symm.trans (show cert.entries[9]? = some ⟨0x6d9, [.unk, .ret], 0⟩ from rfl))
    refine upgradeTo_walk sub (by rw [(parentNext_context hpn).1, hc]) hcal (.inr hsel)
      (pop1 hst pb) fun mid' h => ?_
    cases Option.some.inj h
    obtain ⟨S1, hlen, hmid⟩ := hS
    rw [List.length_eq_zero_iff.mp hlen, pop1 hst pb] at hmid
    replace hst := hmid
    replace hc := hmc.trans hc
    replace hs := hs'
    clear hs' hmc sub pb hpn hmid hlen
    simp only [List.nil_append] at hst
    dsimp only [t_02ac_c2] at hs
    pdn
    iterate 10 pn
    iterate 10 pn
    iterate 10 pn
    iterate 4 pn
    have hr : (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).and ctx.recipient.toU256 =
        ctx.recipient.toU256 := by
      change (_ : U256) &&& _ = _
      rw [maskBytes, caller_mask]
    rw [hr] at hst
    exact SpineAll.next hs (guard_call hs hcal hsel hst) fun nx _ _ _ _ hs' =>
      quietRegion mask12_ok hs' rfl k
  · dsimp only [t_02fa_c2] at hs
    pd
    pw
    pw
    pfb 13, 27

/-! ### `implementation()` and `admin()` behind `ifAdmin` (entries 3 and 5) -/

theorem implementationAdmin_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0308_c3 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hst : nd.start.state.stack = ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_0308_c3] at hs
  pd
  pw
  pw
  pw
  pcw 8, t_06a8_c8, admin_walk
  dsimp only [t_0312_c3] at hs
  pd
  iterate 8 pw
  pbw
  · exact quietRegion mask1415_ok hs rfl k
  · dsimp only [t_0354_c3] at hs
    pd
    pw
    pw
    pfb 16, 28

theorem adminAdmin_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_051e_c5 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hst : nd.start.state.stack = ret :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) :
    SpineAll (Guard ctx W) nd := by
  dsimp only [t_051e_c5] at hs
  pd
  pw
  pw
  pw
  pcw 8, t_06a8_c8, admin_walk
  dsimp only [t_0528_c5] at hs
  pd
  iterate 8 pw
  pbw
  · exact quietRegion mask0820_ok hs rfl k
  · dsimp only [t_056a_c5] at hs
    pd
    pw
    pw
    pfb 21, 30

/-! ### The external functions (entries 33–37) -/

theorem upgradeToExt_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0077_c33 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hsel : selW ctx = selUpgradeTo)
    (hst : nd.start.state.stack = x :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd := by
  dsimp only [t_0077_c33] at hs
  pd
  iterate 4 pw
  pbw
  · exact leafAll hs rfl
  · dsimp only [t_0083_c33] at hs
    pd
    repeat pw
    rw [argW_eq] at hst
    pce 1, t_0213_c1, (upgradeToAdmin_walk (hsel := hsel)), noMask_ok

theorem upgradeToAndCallExt_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_00ba_c34 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hsel : selW ctx = selUpgradeToAndCall)
    (hst : nd.start.state.stack = x :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd := by
  dsimp only [t_00ba_c34] at hs
  pd
  repeat pw
  simp only [List.set_cons_succ, List.set_cons_zero] at hst
  rw [argW_eq] at hst
  pce 2, t_0268_c2, (upgradeToAndCall_walk (hsel := hsel)), noMask_ok

theorem implementationExt_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_0108_c35 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W)
    (hst : nd.start.state.stack = x :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd := by
  dsimp only [t_0108_c35] at hs
  pd
  iterate 4 pw
  pbw
  · exact leafAll hs rfl
  · dsimp only [t_0114_c35] at hs
    pd
    iterate 3 pw
    pce 3, t_0308_c3, implementationAdmin_walk, noMask_ok

theorem changeAdminExt_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_015f_c36 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hsel : selW ctx = selChangeAdmin)
    (hst : nd.start.state.stack = x :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd := by
  dsimp only [t_015f_c36] at hs
  pd
  iterate 4 pw
  pbw
  · exact leafAll hs rfl
  · dsimp only [t_016b_c36] at hs
    pd
    repeat pw
    rw [argW_eq] at hst
    pce 4, t_0360_c4, (changeAdmin_walk (hsel := hsel)), noMask_ok

theorem adminExt_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} {x : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_01a2_c37 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W)
    (hst : nd.start.state.stack = x :: rest)
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd := by
  dsimp only [t_01a2_c37] at hs
  pd
  iterate 4 pw
  pbw
  · exact leafAll hs rfl
  · dsimp only [t_01ae_c37] at hs
    pd
    iterate 3 pw
    pce 5, t_051e_c5, adminAdmin_walk, noMask_ok

theorem selW_eq (ctx : CallContext) : (Bytes.toU256 [0xff, 0xff, 0xff, 0xff]).and
    (Bytes.toU256 (List.sliceD ctx.calldata (Bytes.toU256 [0]).toNat 32 0) /
      Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0]) = selW ctx := by
  change (_ : U256) &&& _ = _
  have h1 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff] = Nat.toU256 0xffffffff := by decide +kernel
  have h2 : Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0] = Nat.toU256 (2 ^ 224) := by decide +kernel
  rw [WordBits.U256.and_comm, h1, h2]
  rfl

set_option hygiene false in
/-- A selector test jumping to the external function at entry `n` (tree `t`, walked by `l`). -/
macro "psel " n:num ", " t:term ", " l:term : tactic => `(tactic| (
  refine SpineAll.branchTo hs (quiet hs rfl) (fun nx d hpn pb hc' hs' => ?_)
    (fun nx g d cnd hnz hg hpn pb hc' hs' => ?_)
  rotate_left
  · cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
    obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
    have hsel := U256.eqCheck_ne_zero_iff.mp (by rw [hb]; exact hnz)
    exact $l hs' (hc'.trans hc) (pb.world_eq.trans hw) (hsel := by rw [← hsel]; decide +kernel)
      hst' k
  obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
  replace hst := hst'
  replace hw := pb.world_eq.trans hw
  replace hc := hc'.trans hc
  replace hs := hs'
  clear hc' hpn pb hs' hst' hb))

set_option hygiene false in
/-- A selector test jumping to the external function at entry `n`, no selector fact needed. -/
macro "psel0 " n:num ", " t:term ", " l:term : tactic => `(tactic| (
  refine SpineAll.branchTo hs (quiet hs rfl) (fun nx d hpn pb hc' hs' => ?_)
    (fun nx g d cnd hnz hg hpn pb hc' hs' => ?_)
  rotate_left
  · cases Option.some.inj (hg.symm.trans (show cert.prog[$n]? = some $t from rfl))
    obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
    exact $l hs' (hc'.trans hc) (pb.world_eq.trans hw) hst' k
  obtain ⟨hb, hst'⟩ := PopBurn.branchStack hst pb
  replace hst := hst'
  replace hw := pb.world_eq.trans hw
  replace hc := hc'.trans hc
  replace hs := hs'
  clear hc' hpn pb hs' hst' hb))

/-! ### The dispatcher (entry 0) -/

theorem dispatch_walk {ctx : CallContext} {W : World} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 endN) (hc : nd.start.context = ctx)
    (hw : nd.start.state.world = W) (hst : nd.start.state.stack = [])
    (k : ∀ mid, endN = some mid → SpineAll (Guard ctx W) mid) : SpineAll (Guard ctx W) nd := by
  dsimp only [t_0000_c0] at hs
  iterate 7 pw
  pbw
  · dsimp only [t_000d_c0] at hs
    iterate 11 pw
    rw [selW_eq] at hst
    psel 33, t_0077_c33, upgradeToExt_walk
    dsimp only [t_0041_c0] at hs
    iterate 4 pw
    psel 34, t_00ba_c34, upgradeToAndCallExt_walk
    dsimp only [t_004c_c0] at hs
    iterate 4 pw
    psel0 35, t_0108_c35, implementationExt_walk
    dsimp only [t_0057_c0] at hs
    iterate 4 pw
    psel 36, t_015f_c36, changeAdminExt_walk
    dsimp only [t_0062_c0] at hs
    iterate 4 pw
    psel0 37, t_01a2_c37, adminExt_walk
    dsimp only [t_006d_c0] at hs
    pd
    pw
    pw
    pfb 6, 23
  · dsimp only [t_006d_c0_1] at hs
    pd
    pw
    pw
    pfb 7, 24

/-! ## The proxy frame -/

/-- **Every node of a frame running the deployed proxy code** satisfies `Guard`, relative to the
frame's context and its world at entry: no `SELFDESTRUCT`, no `CALLCODE`; an `SSTORE` only when
the caller is the admin read at entry, to the admin slot (`changeAdmin`) or the implementation slot
(`upgradeTo`, `upgradeToAndCall`), of the call's address argument; a `CALL` only by the admin under
`upgradeToAndCall`, to the proxy itself; a `DELEGATECALL` only when the caller is not the admin,
to the implementation word read at entry. -/
theorem proxy_frame {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) :
    ∀ x ∈ Frame.Run.spine F.run, Guard F.start.context F.start.state.world x := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check hcode hent.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact dispatch_walk spine rfl rfl hent.stack fun _ h => nomatch h

/-- **The proxy frame's operand facts**: when the implementation word at entry is a member's
address, every node of the frame is `OperandSafe` for the members. -/
theorem proxy_operandSafe {A : List Address} {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code) (hent : F.start.Entered)
    (himpl : ∃ t ∈ A, implW F.start.context F.start.state.world = t.toU256) :
    ∀ x ∈ Frame.Run.spine F.run, OperandSafe A x := by
  intro x hx
  obtain ⟨hsd, hmsg, -, -, hdel⟩ := proxy_frame hcode hent x hx
  refine ⟨hsd, fun h => ?_, fun h => ?_⟩
  · rcases hmsg _ h with h' | h' <;> cases h'
  · obtain ⟨t, ht, hteq⟩ := himpl
    obtain ⟨-, -, -, g, rest, hst⟩ := hdel h
    rw [hteq] at hst
    exact ⟨t, ht, g, _, hst⟩

/-- **The frame's two cases cannot mix**: a frame running the proxy code either stores nothing or
delegates nothing; a store is the admin's (case (i)), a delegation the others' (case (ii)). -/
theorem proxy_store_or_delegate {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) :
    (∀ x ∈ Frame.Run.spine F.run, opOf x ≠ some (.next (.plain .sstore))) ∨
      (∀ x ∈ Frame.Run.spine F.run, opOf x ≠ some (.next (.message .delegatecall))) := by
  by_cases h : ∃ x ∈ Frame.Run.spine F.run, opOf x = some (.next (.plain .sstore))
  · obtain ⟨x, hx, hop⟩ := h
    refine .inr fun y hy hd => ?_
    exact ((proxy_frame hcode hent y hy).2.2.2.2 hd).1 ((proxy_frame hcode hent x hx).2.2.1 hop).1
  · exact .inl fun x hx hop => h ⟨x, hx, hop⟩

end Blanc.V4.Usdc.ProxyWalk

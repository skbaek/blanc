import Blanc.Lift.CallBoundary
import Blanc.Lift.GasWalk
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Composition.Lift.UniswapV4.PositionManager.ActionKit
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntry

/-!
# The position manager's `multicall(bytes[])` delegates exactly its elements

Row B2h of goal `blanc-uniswap-line-v1`. A frame of the deployed position manager entered with the
selector of `multicall(bytes[])` (`0xac9650d8`) is walked from its first instruction over a prefix
run (any exit) in `Ahead F S C`, where `C` asks of a spawn that its call data be one of the first
two elements of the call data's `bytes[]`:

* `Ahead.delegatecall`: a `DELEGATECALL` reads its child's call data from the walk's memory, and
  the caller resumes with one status word on the rest of its stack (memory untracked).
* The decoder `176` reads the array's base (`4 + offset + 32`) and length; the results array is
  allocated and filled by quiet helpers and a loop (`188`) that stores no word the walk reads.
* The main loop (`187`, entered from `188`'s tree at index `0`): the element helper `184` reads
  the element's relative offset at `base + 32 i`, its length at `base + offset`, and the copy
  helper `185` copies the element's bytes from the call data to the free-memory pointer `P` and a
  zero word after them; the `DELEGATECALL` at `0x1be1` sends the `len` bytes at `P`, which are the
  copied bytes (`read_copy`: the zero word lies outside them, the length being below `2^64`).
* With an array length of `2` the loop runs exactly twice; everything else the frame runs is quiet
  (no store, no message: `mcQuiet`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.MulticallData

open Jaune Blanc.Lift Blanc.Chain
open HandlerEntry (AheadLt AheadLt.ahead spine_length_lt_of_parentNext)
open ActionKit (cpsPre_address)

/-! ### A `DELEGATECALL` in the walk -/

private theorem charge_effects {pre post : Frame.State} {cost : Nat}
    (h : pre.chargeGas cost = .ok post) : post.memory = pre.memory := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at h
  split at h
  · cases h
  · rename_i m hc
    cases Except.ok.inj h
    split at hc
    · cases hc
    · cases Except.ok.inj hc
      rfl

private theorem delegation_memory (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.memory = s.memory := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem ofExcept_push_ne_spawn {e : Except (ExceptionalHalt × Frame.State) Frame.State}
    {c : Frame} {p : Pending} :
    MessageOp.Outcome.ofExcept (do let x ← e; pure (.done (.ok x))) ≠ .spawn c p := by
  cases e <;> intro h <;> cases h

/-- **The call data a `DELEGATECALL` sends**, on a fork without state gas: the memory slice its
input operands name. -/
theorem delegatecall_spawn_calldata {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .delegatecall = .spawn child pending) :
    child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · rename_i v charge
    have hm_c := charge_effects charge
    have hm_v : v.memory = memory := by
      refine hm_c.trans ((delegation_memory _ _ _).trans ?_)
      cases ctx.block.rules.access <;> rfl
    simp only [pure, Except.pure, MessageOp.Outcome.ofExcept.eq_2] at hsp
    simp only [prepareCall.step] at hsp
    split at hsp
    · exact absurd hsp ofExcept_push_ne_spawn
    · cases hsp
      simp only [callMessage, Frame.State.withReturnData, Frame.State.withMachine,
        Frame.State.memory, Machine.extendMemoryForAccesses, Memory.read, Memory.extends]
      change (v.memory.data).sliceD ii.toNat size.toNat 0 = memory.data.sliceD ii.toNat size.toNat 0
      rw [show v.memory.data = memory.data from congrArg Memory.data hm_v]

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Pass a `DELEGATECALL`: its child reads its input from the walk's memory; the caller resumes
with one status word on the rest of its stack, in the same context. -/
theorem Ahead.delegatecall {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .delegatecall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .delegatecall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := delegatecall_spawn_calldata hst (hc ▸ hn) actual
    exact atNode s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    obtain ⟨flag, stack⟩ := NextOp.delegatecall_run_stack hst step
    exact k nx flag tail ((parentNext_context next).1.trans hc) stack

end

/-! ### The copied element -/

/-- A word sum's difference: `(P + L) - P = L`. -/
theorem add_sub_left (P L : U256) : (P + L - P).toNat = L.toNat := by
  have hP := U256.toNat_lt P
  have hL := U256.toNat_lt L
  rw [U256.toNat_sub, Nat.lowBits_eq, WordBits.toNat_add_lt]
  omega

/-- **The copy reads back**: bytes written at `P`, then a word written at `P + L` (as a word sum),
read back over `(P + L) - P` bytes from `P`, for a length below `2^64`. -/
theorem read_copy (M : Memory) (P L : U256) (bs z : Bytes) (hbs : bs.length = L.toNat)
    (hz : z.length = 32) (hL : L.toNat < 2 ^ 64) :
    (((M.write P.toNat bs).write (P + L).toNat z).read P.toNat (P + L - P).toNat).1 = bs := by
  have hP := U256.toNat_lt P
  rw [add_sub_left, ← hbs, Memory.read_eq_of_agreeOn (m₂ := M.write P.toNat bs) ?_,
    Memory.read_write_exact]
  apply Memory.agreeOn_write_of_disjoint
  rw [WordBits.toNat_add_lt, hz, hbs]
  by_cases h : P.toNat + L.toNat < 2 ^ 256
  · exact Or.inr (by rw [Nat.mod_eq_of_lt h])
  · left
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### The elements -/

/-- Where element `i`'s length word lies: the array's base `68` plus the relative offset read at
`68 + 32 i`. -/
def elemPtr (cd : Bytes) (i : U256) : U256 :=
  (68 : U256) + Bytes.toU256 (cd.sliceD ((68 : U256) + i <<< 5).toNat 32 0)

/-- **Element `i`** of the call data's `bytes[]` (base `68`), as the wrapper reads it: the length
word at `elemPtr cd i`, and that many bytes after it. -/
def elem (cd : Bytes) (i : U256) : Bytes :=
  cd.sliceD (32 + elemPtr cd i).toNat (Bytes.toU256 (cd.sliceD (elemPtr cd i).toNat 32 0)).toNat 0

/-! ### The quiet code -/

/-- The helpers and reverts of the wrapper: no store, no message. -/
def mcQuiet : List Bool :=
  (List.range cert.prog.length).map
    [6, 113, 116, 118, 176, 182, 183, 184, 185, 186, 199, 200, 241, 242, 243, 244].contains

theorem mcQuiet_checked : entriesAheadQuiet cert.prog mcQuiet = true := by decide +kernel

/-- The panics. -/
def mcClosed : List Bool := (List.range cert.prog.length).map [241, 243, 244].contains

theorem mcClosed_checked : entriesAheadClosed cert.prog mcQuiet mcClosed = true := by
  decide +kernel

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

set_option hygiene false in
macro "mc_walk" : tactic => `(tactic|
  (repeat (first
    | step_spine_input
    | (simp only [List.set] at hst)
    | (refine cpsPre_returndatasize hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
    | (refine cpsPre_address hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
    | (refine cpsPre_gas hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
    | (refine cpsPre_calldatacopy hs hc hst hm hw ?_; intro nx hs hc hst hm hw))))

set_option hygiene false in
macro "mc_quiet" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _; exact hs.ahead_of_quiet mcQuiet_checked (by decide +kernel) (fun _ h => by cases h)))

set_option hygiene false in
macro "mc_closed" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _; exact hs.ahead_of_closed mcQuiet_checked mcClosed_checked (by decide +kernel)))

set_option hygiene false in
/-- A helper with one result: name it `a` and normalize the caller's stack. -/
macro "mc_out1" : tactic => `(tactic|
  (dsimp only [List.length_cons, List.length_nil] at len hst
   obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
   simp only [List.drop_succ_cons, List.drop_zero, List.singleton_append, List.cons_append,
     List.nil_append] at hst))

set_option hygiene false in
/-- A helper with no result: normalize the caller's stack. -/
macro "mc_out0" : tactic => `(tactic|
  (dsimp only [List.length_cons, List.length_nil] at len hst
   obtain rfl := List.length_eq_zero_iff.mp len
   simp only [List.drop_succ_cons, List.drop_zero, List.nil_append] at hst))

set_option hygiene false in
/-- Cross a quiet helper. -/
macro "mc_over" idx:num f:ident : tactic => `(tactic|
  (refine Ahead.callOver (show cert.prog[$idx]? = some $f from rfl) rfl hs hc hst
    (fun _ _ hs _ _ cont => hs.ahead_of_quiet mcQuiet_checked (by decide +kernel) cont) ?_
   intro mid out len hc hst hs
   have hm := Memory.ByteEq.refl mid.start.state.memory
   have hw : mid.start.state.world = mid.start.state.world := rfl))

/-- The results array's filler loop shares its tree with the wrapper's own copy. -/
theorem fill_tree : t_1b9f_c102 = t_1b9f_c188 := rfl

/-- **The filler loop** (`188`, `0x1b9f`): it writes the results array's slots and runs no store
and no message; when it ends, the main loop starts at index `0` (`exit`). -/
theorem fillLoop {K R : U256} {rest : List U256}
    (exit : ∀ nx (j : U256), SFunc.RunPrefix cert nx t_1ba7_c188 none →
      nx.start.context = F.start.context →
      nx.start.state.stack = j :: K :: 2 :: 68 :: R :: rest → Ahead F S C nx none) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (j : U256), (Frame.Run.spine nd.run).length < N →
      SFunc.RunPrefix cert nd t_1b9f_c188 none → nd.start.context = F.start.context →
      nd.start.state.stack = j :: K :: 2 :: 68 :: R :: rest → Ahead F S C nd none := by
  intro N
  induction N with
  | zero => intro _ _ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro nd j hN hs hc hst
    dsimp only [t_1b9f_c188] at hs
    cases hs with
    | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
    | dest hop hpn hb hs =>
    refine SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
      (AheadLt.ahead (L := (Frame.Run.spine nd.run).length) ?_ (spine_length_lt_of_parentNext hpn))
    rename_i nx
    have hst : nx.start.state.stack = j :: K :: 2 :: 68 :: R :: rest := (Burn.stack_eq hb).trans hst
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hle : (Frame.Run.spine nd.run).length ≤ N := by omega
    have hm := Memory.ByteEq.refl nx.start.state.memory
    have hw : nx.start.state.world = nx.start.state.world := rfl
    clear hop hpn hb hN
    generalize (Frame.Run.spine nd.run).length = L at hle
    clear * - exit IH hs hc hst hm hw hle
    mc_walk
    refine cpsPre_branch (R := AheadLt F S C L) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst _ _ _
      exact exit nx j hs hc hst
    · intro nx _ hs hc hst hm hw
      dsimp only [t_1c17_c188] at hs
      mc_walk
      refine cpsPre_jump (R := AheadLt F S C L) (show cert.prog[188]? = some t_1b9f_c188 from rfl)
        hs hc hst hm hw ?_
      intro nx hs hc hst _ _ hlt
      exact IH nx _ (by omega) hs hc hst

/-- The main loop's first round shares its tree with the loop's own. -/
theorem main_tree : t_1baa_c188 = t_1baa_c187 := rfl

theorem mainRound {R : U256} {rest : List U256} (rules : F.start.context.block.rules.stateGas = none)
    (spawnOk : ∀ (i : U256), i.toNat < 2 → ∀ x s,
      s.child.message.context.calldata = elem F.start.context.calldata i → C x s)
    {nd : Frame.Run.Node} {i : U256}
    (next : i.toNat < 2 → ∀ nx, SFunc.RunPrefix cert nx t_1baa_c187 none →
      nx.start.context = F.start.context →
      nx.start.state.stack = (i + 1) :: 2 :: 68 :: R :: rest → Ahead F S C nx none)
    (hs : SFunc.RunPrefix cert nd t_1baa_c187 none)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = i :: 2 :: 68 :: R :: rest) : Ahead F S C nd none := by
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_1baa_c187] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw (by mc_quiet) ?_
  intro nx inRange hs hc hst hm hw
  have lt : i.toNat < 2 := U256.lt_iff_toNat_lt_toNat.mp (U256.ltCheck_ne_zero_iff.mp inRange)
  clear inRange
  dsimp only [t_1bbf_c187] at hs
  mc_walk
  refine Ahead.enterCall (show cert.prog[184]? = some t_278c_c184 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_278c_c184] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx _ hs hc hst hm hw
  dsimp only [t_2796_c184] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx _ hs hc hst hm hw
  dsimp only [t_27c9_c184] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx short hs hc hst hm hw
  dsimp only [t_27dd_c184] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx _ hs hc hst hm hw
  dsimp only [t_27e9_c184] at hs
  mc_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S C mid none
  rw [show (Bytes.toU256 [5]).toNat = 5 by decide] at hst short
  have hP : elemPtr F.start.context.calldata i =
      (68 : U256) + Bytes.toU256 (F.start.context.calldata.sliceD ((68 : U256) + i <<< 5).toNat 32 0) :=
    rfl
  rw [← hP] at hst short
  have shortL := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero short
  clear * - hst hs hc hm hw rules spawnOk next lt shortL
  dsimp only [t_1bcc_c187] at hs
  mc_walk
  refine Ahead.enterCall (show cert.prog[185]? = some t_27f1_c185 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_27f1_c185] at hs
  mc_walk
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid' same hc hst hm hw
  have hs := cont mid' same
  show Ahead F S C mid' none
  dsimp only [t_1bdc_c187] at hs
  mc_walk
  refine Ahead.delegatecall rules hs hc hst hm ?_ ?_
  · intro s _ data
    refine spawnOk i lt _ s ?_
    rw [data, read_copy _ _ _ _ _ (sliceD_length _ _ _) (U256.length_toBytes _) shortL]
    rw [show Bytes.toU256 [32] = (32 : U256) by decide]
    rfl
  intro nx _ hs hc hst
  have hm := Memory.ByteEq.refl nx.start.state.memory
  have hw : nx.start.state.world = nx.start.state.world := rfl
  clear * - hst hs hc hm hw next lt
  mc_walk
  mc_over 113 t_2466_c113
  mc_out1
  clear * - hst hs hc hm hw next lt
  dsimp only [t_1be9_c187] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_quiet)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1bf0_c187] at hs
  mc_walk
  mc_over 186 t_27fe_c186
  mc_out1
  clear * - hst hs hc hm hw next lt
  dsimp only [t_1bfd_c187] at hs
  mc_walk
  mc_over 186 t_27fe_c186
  mc_out1
  clear * - hst hs hc hm hw next lt
  dsimp only [t_1c08_c187] at hs
  mc_walk
  rw [show Bytes.toU256 [1] = (1 : U256) by decide] at hst
  refine cpsPre_jump (R := Ahead F S C) (show cert.prog[187]? = some t_1baa_c187 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst _ _
  exact next lt nx hs hc hst

/-- **The main loop** from index `i`, `2 - i` rounds before its end. -/
theorem mainLoop {R : U256} {rest : List U256} (rules : F.start.context.block.rules.stateGas = none)
    (spawnOk : ∀ (i : U256), i.toNat < 2 → ∀ x s,
      s.child.message.context.calldata = elem F.start.context.calldata i → C x s) :
    ∀ (k : Nat) (i : U256), i.toNat + k = 2 → ∀ nd, SFunc.RunPrefix cert nd t_1baa_c187 none →
      nd.start.context = F.start.context →
      nd.start.state.stack = i :: 2 :: 68 :: R :: rest → Ahead F S C nd none := by
  intro k
  induction k with
  | zero =>
    intro i hi nd hs hc hst
    exact mainRound rules spawnOk (fun lt => absurd hi (by omega)) hs hc hst
  | succ k IH =>
    intro i hi nd hs hc hst
    refine mainRound rules spawnOk (fun _ nx hs hc hst => IH (i + 1) ?_ nx hs hc hst) hs hc hst
    rw [toNat_add_small (by rw [show (1 : U256).toNat = 1 from rfl]; omega),
      show (1 : U256).toNat = 1 from rfl]
    omega

theorem armWalk {nd : Frame.Run.Node} {M : Memory} {W : World} {sel : U256}
    (hs : SFunc.RunPrefix cert nd t_01fa_c361 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (rules : F.start.context.block.rules.stateGas = none)
    (h4 : Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) = 0x20)
    (h36 : Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) = 2)
    (spawnOk : ∀ (i : U256), i.toNat < 2 → ∀ x s,
      s.child.message.context.calldata = elem F.start.context.calldata i → C x s) :
    Ahead F S C nd none := by
  have h4n : (Bytes.toU256 [4]).toNat = 4 := by decide
  dsimp only [t_01fa_c361] at hs
  mc_walk
  refine cpsPre_jump (R := Ahead F S C) (show cert.prog[102]? = some t_1b2b_c102 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1b2b_c102] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_quiet)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1b38_c102] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_quiet)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1b4a_c102] at hs
  mc_walk
  rw [h4n, h4] at hst
  clear * - spawnOk hst hs hc hm hw h36 rules
  refine Ahead.enterCall (show cert.prog[176]? = some t_14a6_c176 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_14a6_c176] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx _ hs hc hst hm hw
  dsimp only [t_14b3_c176] at hs
  mc_walk
  rw [show (Bytes.toU256 [4] + 32).toNat = 36 by decide, h36] at hst
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx _ hs hc hst hm hw
  dsimp only [t_14c5_c176] at hs
  mc_walk
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by mc_closed)
  intro nx _ hs hc hst hm hw
  dsimp only [t_14d6_c176] at hs
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S C mid none
  rw [show Bytes.toU256 [4] + 32 + Bytes.toU256 [32] = 68 by decide] at hst
  clear * - spawnOk hst hs hc hm hw rules
  dsimp only [t_1b57_c102] at hs
  mc_walk
  mc_over 182 t_2747_c182
  mc_out1
  clear * - spawnOk hst hs hc hm hw rules
  dsimp only [t_1b61_c102] at hs
  mc_walk
  generalize mid.start.state.memory.wordAt _ = R at hst
  clear * - spawnOk hst hs hc hm hw rules
  mc_over 118 t_06ae_c118
  mc_out0
  clear * - spawnOk hst hs hc hm hw rules
  dsimp only [t_1b6f_c102] at hs
  mc_walk
  mc_over 182 t_2747_c182
  mc_out1
  clear * - spawnOk hst hs hc hm hw rules
  dsimp only [t_1b9c_c102] at hs
  rw [fill_tree] at hs
  generalize hg : t_1b9f_c188 = g at hs
  mc_walk
  subst hg
  refine fillLoop (fun nx j hs hc hst => ?_) _ nx _ (Nat.lt_succ_self _) hs hc hst
  have hm := Memory.ByteEq.refl nx.start.state.memory
  have hw : nx.start.state.world = nx.start.state.world := rfl
  dsimp only [t_1ba7_c188] at hs
  rw [main_tree] at hs
  generalize hg : t_1baa_c187 = g at hs
  mc_walk
  subst hg
  exact mainLoop rules spawnOk 2 _ (by decide) nx hs hc hst

/-- **`multicall(bytes[])`, from the frame's first instruction**: for call data whose array lies
at offset `0x20` with two elements, every spawn of the frame sends one of the two elements. -/
theorem multicallFrame (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0xac, 0x96, 0x50, 0xd8])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    (h4 : Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) = 0x20)
    (h36 : Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) = 2)
    (spawnOk : ∀ (i : U256), i.toNat < 2 → ∀ x s,
      s.child.message.context.calldata = elem F.start.context.calldata i → C x s)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  ShellLoop.fromStart (idx := 361) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ _ hs hc hst hm hw => armWalk hs hc hst hm hw rules h4 h36 spawnOk

end

end Blanc.Lift.UniswapV4.PositionManager.MulticallData

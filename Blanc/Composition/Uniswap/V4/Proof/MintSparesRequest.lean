import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallData
import Blanc.Lift.UniswapV4.PositionManager.Permit2Chains

/-! # Nothing stores before a mint's store of `nextTokenId`

Goal `blanc-uniswap-line-v1`, an internal lemma of the addition headline (mints). In a frame of the
position manager entered with a request `pay.before ++ a :: pay.after` whose payment only settles
and whose action `a` is a mint, every `modifyLiquidity` spawn of the frame is tied to the mint's
check node `g` and token `T` (`MintTie`'s facts), and the mint's store `y` of `nextTokenId` (with
`MintSlotOf`'s facts) has no `SSTORE` before it on the frame's spine (`request_mintSpares`).

The fact is about what lies behind `y`, so the walk carries it forward: the action loop is walked in
the relation `SpareRel F n r` (`HandlerEntry.loopWalkR`, a `LoopWalk` relation per round), whose
antecedent up to the mint's round `n` is that no store lies before the node (`StoreFree F`). The
settling rounds keep it (their walks hold for every store obligation, so every store ahead of a
round's entry lies at or after its return: `spareBody`); the mint's front hands it on to `y`
(`HandlerMint.mintFrontAtOfY`).
-/

namespace Blanc.V4.Proof.MintSparesRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0 t_478a_c268)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (BodySpec BodySpecR ActionSpecsR LoopWalk MintBodySpecR
  actionCode paramOff)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (hashed)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintAt MintSlotOf StoreFree)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.V4.Proof.SlippageRequest (code_toNat)
open Blanc.V4.Proof.LiquidityCallRequest (RoundOk round_low noMod_of_head)
open Blanc.V4.Proof.LiquidityCallData (RoundP)

/-! ### Stores behind a node -/

/-- A node of a spine's prefix is not on the rest of the spine. -/
theorem not_mem_of_prefix {n m x : Frame.Run.Node} {P : List Frame.Run.Node}
    (eq : P ++ Frame.Run.spine m.run = Frame.Run.spine n.run) (hx : x ∈ P) :
    x ∉ Frame.Run.spine m.run := by
  intro hm
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  have at_j : (Frame.Run.spine n.run)[j]? = some x := by
    rw [← eq, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hjx]
  have drop := Blanc.Chain.spine_drop n.run j x at_j
  have le := (spine_suffix_of_mem hm).length_le
  rw [drop, List.length_drop, ← eq, List.length_append] at le
  omega

/-- The local return of a certified run lies on its first node's spine. -/
theorem endMem {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c nd f e) (same : e = some mid) : mid ∈ Frame.Run.spine nd.run := by
  subst same
  exact Blanc.Lift.UniswapV4.PositionManager.Permit2.runSpine_end_mem hs.toSpine mid rfl

/-- `StoreFree` composes. -/
theorem storeFree_trans {a b c : Frame.Run.Node} (h : StoreFree a b) (k : StoreFree b c) :
    StoreFree a c := by
  obtain ⟨p, ep, hp⟩ := h
  obtain ⟨q, eq, hq⟩ := k
  refine ⟨p ++ q, by rw [List.append_assoc, eq, ep], fun w hw => ?_⟩
  rcases List.mem_append.mp hw with m | m
  · exact hp w m
  · exact hq w m

/-- **No store behind a later node**: if no store lies before `nd` and every store from `nd` on
lies from `mid` on (`mid` on `nd`'s spine), no store lies before `mid`. -/
theorem storeFree_of_stores {F nd mid : Frame.Run.Node} (pre : StoreFree F nd)
    (mem : mid ∈ Frame.Run.spine nd.run)
    (stores : ∀ x ∈ Frame.Run.spine nd.run, IsSStoreNode x → x ∈ Frame.Run.spine mid.run) :
    StoreFree F mid := by
  obtain ⟨P, eP⟩ := spine_suffix_of_mem mem
  refine storeFree_trans pre ⟨P, eP, fun w hw st => ?_⟩
  have inNd : w ∈ Frame.Run.spine nd.run := by rw [← eP]; exact List.mem_append_left _ hw
  exact not_mem_of_prefix eP hw (stores w inNd st)

theorem storeFree_suffix {F nd : Frame.Run.Node} (h : StoreFree F nd) :
    Frame.Run.spine nd.run <:+ Frame.Run.spine F.run :=
  ⟨h.choose, h.choose_spec.1⟩

/-- **A store-free region's return keeps `StoreFree`**: a walk from `nd` that holds for the store
obligation "from `mid` on" and hands on at `mid`. -/
theorem storeFree_of_ahead {F nd mid : Frame.Run.Node} {e : Option Frame.Run.Node}
    (pre : StoreFree F nd) (mem : mid ∈ Frame.Run.spine nd.run)
    (A : Ahead F (fun w => w ∈ Frame.Run.spine mid.run) (fun _ _ => True) nd e) : StoreFree F mid :=
  storeFree_of_stores pre mem fun x hx st => (A (storeFree_suffix pre) x hx).1 st

/-! ### The relation -/

/-- **The obligation at a spawn**: a `modifyLiquidity` call is tied to the mint's check node `g`
and token `T`, and the mint's store `y` of `nextTokenId` has no store before it. -/
def MintC (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    ∃ g T y y', MintAt F g T ∧ T.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧
      calldataWord s.child.message.context.calldata 8 = T.toNat ∧ MintSlotOf F g T y y' ∧
      StoreFree F y

theorem mintC_sendsSafe {F : Frame.Run.Node} : SendsSafe (MintC F) :=
  fun x _ _ h5a _ _ sel => (noMod_of_head (x := x) h5a sel).elim

/-- **Round `r`'s walk relation, the mint being round `n`**: up to round `n`, given no store
before the node, every spawn ahead meets `MintC`. -/
def SpareRel (F : Frame.Run.Node) (n r : Nat) (nd : Frame.Run.Node) (e : Option Frame.Run.Node) : Prop :=
  (r ≤ n → StoreFree F nd) → Ahead F (fun _ => True) (MintC F) nd e

instance {F : Frame.Run.Node} {n r : Nat} : LoopWalk (SpareRel F n r) where
  step hop quiet noStore next k := fun pre =>
    SpineStep.step (R := Ahead F (fun _ => True) (MintC F)) hop quiet noStore next
      (k fun le => (pre le).step next fun st => noStore (Option.some.inj (hop.symm.trans st.1)))
  cut hop quiet noStore last := fun _ =>
    SpineCut.cut (R := Ahead F (fun _ => True) (MintC F)) hop quiet noStore last
  irr h := h
  closed hq hent hs hf := fun _ => hs.ahead_of_closed hq hent hf
  quiet hent hs hf hend := fun pre =>
    hs.ahead_of_quiet hent hf fun mid same => hend mid same fun le =>
      storeFree_of_ahead (pre le)
        (endMem hs same)
        (hs.ahead_of_quiet hent hf fun mid' same' => by
          cases Option.some.inj (same.symm.trans same')
          exact fun _ x hx => ⟨fun _ => hx, fun _ _ => trivial⟩)

/-- **A walk that holds for every store obligation keeps `StoreFree`** from a round to the next:
every store ahead of the walk's entry lies from its return on. -/
theorem spareBody {F : Frame.Run.Node} {n r : Nat} {body : SFunc} {m : Nat} {P : List U256 → Prop}
    (spec : ∀ (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop), SendsSafe C →
      BodySpec F S C body m P) :
    BodySpecR F (SpareRel F n r) (SpareRel F n (r + 1)) body m P := by
  intro nd ek M args ret rest len hp fmp hs hc hst hm k pre
  refine spec _ _ mintC_sendsSafe nd ek M args ret rest len hp fmp hs hc hst hm
    fun mid M' same hc' hst' hm' f => k mid M' same hc' hst' hm' f fun le => ?_
  have A := spec (fun w => ∀ mid', ek = some mid' → w ∈ Frame.Run.spine mid'.run) (fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) nd ek M args ret rest len hp fmp hs hc hst hm
    fun mid'' _ same'' _ _ _ _ _ y hy => ⟨fun _ mid' same' => by
      cases Option.some.inj (same''.symm.trans same')
      exact hy, fun _ _ => trivial⟩
  exact storeFree_of_stores (pre (by omega))
    (endMem hs same)
    fun x hx st => (A (storeFree_suffix (pre (by omega))) x hx).1 st mid same

/-- **The mint's round**: from its handler's entry, with no store before it, the mint's front
hands its call the store of `nextTokenId` with no store before it (`mintFrontAtOfY`, then
`mintCallG`). -/
theorem mintSpare {F : Frame.Run.Node} (rules : F.start.context.block.rules.stateGas = none) {n : Nat}
    {p : U256} :
    BodySpecR F (SpareRel F n n) (SpareRel F n (n + 1)) t_478a_c268 9
      (Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.MintArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest hlen hpre fmp hs hc hst hm k pre
  have sfN := pre (Nat.le_refl _)
  have lt : (args.getLastD 0).toNat < 2 ^ 64 := by
    obtain ⟨_, _, _, lt, rfl⟩ := hpre.weak
    exact lt
  match args, hlen, lt, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, lt, hst =>
    exact Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFrontAtOfY (fun _ _ => trivial) hs hc hst hm
      rfl fmp fun _ g T _ _ _ _ mintAt seen2 hs hc hst hm hw f low _ _ _ _ slot =>
        Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallG rules
          (fun x s loc pre' _ _ _ _ _ w8 _ _ _ _ _ => slot.elim fun y h => h.elim fun y' h =>
            ⟨g, T, y, y', mintAt, seen2, loc, pre', w8, h.1, storeFree_trans sfN h.2⟩)
          lt low f hs hc hst hm hw fun mid M' same hc hst hm f =>
            k mid M' same hc hst hm f fun le => absurd le (by omega)

/-- Use the mint handler's exact arguments when the round obligation also carries the
parameter slice. All other accepted rounds are settling bodies. -/
theorem mintRoundSpecsFor {F : Frame.Run.Node} {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop}
    (rules : F.start.context.block.rules.stateGas = none) {pay : Payment} (settles : pay.Settles)
    {a : PosmAction} (mint : a.code = 0x02) (r : Nat) {ActOk : U256 → U256 → Prop}
    (round : ∀ c p, ActOk c p → RoundOk (pay.before ++ a :: pay.after) r c p)
    (hmint : ∀ p, ActOk 0x02 p → MintBodySpecR F (Rs pay.before.length) (Rs (pay.before.length + 1)) p)
    (hbody : ∀ r {body : SFunc} {m : Nat} {P : List U256 → Prop},
      (∀ (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop), SendsSafe C →
        BodySpec F S C body m P) → BodySpecR F (Rs r) (Rs (r + 1)) body m P) :
    ActionSpecsR F (Rs r) (Rs (r + 1)) ActOk :=
  have liq : ∀ {k : Nat} {p : U256}, k ≤ 0x05 → k < 256 →
      ActOk (Nat.toU256 k) p → r = pay.before.length ∧ k = 2 :=
    fun {k p} hk k256 h => by
      obtain ⟨act, get, code⟩ := round _ _ h
      have c := code_toNat k256 code
      obtain ⟨e, rfl⟩ := round_low settles get (by omega)
      have two : (0x02 : UInt8).toNat = 2 := rfl
      rw [mint, two] at c
      exact ⟨e, c.symm⟩
  { increase := fun _ h => absurd (liq (k := 0x00) (by decide) (by decide) h).2 (by decide)
    decrease := fun _ h => absurd (liq (k := 0x01) (by decide) (by decide) h).2 (by decide)
    mint := fun p h => by
      obtain ⟨rfl, -⟩ := liq (k := 0x02) (by decide) (by decide) h
      exact hmint p h
    burn := fun _ h => absurd (liq (k := 0x03) (by decide) (by decide) h).2 (by decide)
    increaseDeltas := fun _ h => absurd (liq (k := 0x04) (by decide) (by decide) h).2 (by decide)
    mintDeltas := fun _ h => absurd (liq (k := 0x05) (by decide) (by decide) h).2 (by decide)
    settle := fun _ _ _ => hbody r fun _ _ safe => (body0b rules safe).mono fun _ _ => trivial
    settlePair := fun _ _ _ => hbody r fun _ _ safe => (body0d rules safe).mono fun _ _ => trivial
    take := fun _ _ _ => hbody r fun _ _ safe => (body0e rules safe).mono fun _ _ => trivial
    takePair := fun _ _ _ => hbody r fun _ _ safe => (body11 rules safe).mono fun _ _ => trivial
    closeCurrency := fun _ _ _ => hbody r fun _ _ safe => (body12 rules safe).mono fun _ _ => trivial
    clearOrTake := fun _ _ _ => hbody r fun _ _ safe => (body13 rules safe).mono fun _ _ => trivial
    sweep := fun _ _ _ => hbody r fun _ _ safe => (body14 rules safe).mono fun _ _ => trivial
    wrap := fun _ _ _ => hbody r fun _ _ safe => (body15 rules safe).mono fun _ _ => trivial
    unwrap := fun _ _ _ => hbody r fun _ _ safe => (body16 rules safe).mono fun _ _ => trivial }

/-- **Every round's walk in a relation family, for a mint request** `pay.before ++ a :: pay.after`
whose payment only settles (the mint is round `pay.before.length`): the mint's round by `hmint`,
the settling rounds by `hbody` from their walks for every obligation. -/
theorem mintRoundSpecs {F : Frame.Run.Node} {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop}
    (rules : F.start.context.block.rules.stateGas = none) {pay : Payment} (settles : pay.Settles)
    {a : PosmAction} (mint : a.code = 0x02)
    (hmint : ∀ p, BodySpecR F (Rs pay.before.length) (Rs (pay.before.length + 1)) t_478a_c268 9
      (Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.MintArgsH F.start.context.calldata p))
    (hbody : ∀ r {body : SFunc} {m : Nat} {P : List U256 → Prop},
      (∀ (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop), SendsSafe C →
        BodySpec F S C body m P) → BodySpecR F (Rs r) (Rs (r + 1)) body m P)
    (r : Nat) : ActionSpecsR F (Rs r) (Rs (r + 1)) (RoundOk (pay.before ++ a :: pay.after) r) :=
  mintRoundSpecsFor rules settles mint r (fun _ _ h => h) (fun p _ => .of_weak (hmint p)) hbody

/-- **Every round's walk** in `SpareRel`, for a request `pay.before ++ a :: pay.after` whose payment
only settles and whose action `a` is a mint (round `pay.before.length`). -/
theorem spareSpecs {F : Frame.Run.Node} (frame : PosmFrame F) {pay : Payment} (settles : pay.Settles)
    {a : PosmAction} (mint : a.code = 0x02) (r : Nat) :
    ActionSpecsR F (SpareRel F pay.before.length r) (SpareRel F pay.before.length (r + 1))
      (RoundOk (pay.before ++ a :: pay.after) r) :=
  mintRoundSpecs frame.noStateGas settles mint (fun _ => mintSpare frame.noStateGas)
    (fun _ _ _ _ spec => spareBody spec) r

/-! ### The frames -/

/-- **`modifyLiquiditiesWithoutUnlock` with the actions `acts`, from the frame's first node, in any
walk relation family the action loop carries**, given every round's walk. -/
theorem withoutUnlock_relFor {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop}
    [∀ r, LoopWalk (Rs r)] {ActOk : Nat → U256 → U256 → Prop}
    (accepted : ∀ r c p, RoundP F.start.context.calldata acts r c p → ActOk r c p)
    (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    (e : F.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : F.start.context.calldata.length < 2 ^ 32) : Rs 0 F none := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata
        (wuActions F.start.context.calldata) j) (paramOff F.start.context.calldata
          (wuParams F.start.context.calldata) j) := by
    intro j lt
    apply accepted
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := withoutUnlock_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code, pre⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameR (Rs := Rs) specs ok word four
    sized.1 spine rfl frame.entered.stack memory rfl

theorem withoutUnlock_rel {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop}
    [∀ r, LoopWalk (Rs r)] (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (RoundOk acts r))
    (e : F.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : F.start.context.calldata.length < 2 ^ 32) : Rs 0 F none :=
  withoutUnlock_relFor frame sized (fun _ _ _ ⟨a, get, code, _⟩ => ⟨a, get, code⟩) specs e short

/-- **`unlockCallback` called back with the actions `acts`, from the frame's first node, in any walk
relation family the action loop carries**, given every round's walk. -/
theorem callback_relFor {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop}
    [∀ r, LoopWalk (Rs r)] {ActOk : Nat → U256 → U256 → Prop}
    (accepted : ∀ r c p, RoundP F.start.context.calldata acts r c p → ActOk r c p)
    (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    (e : F.start.context.calldata = callbackRequest acts)
    (short : F.start.context.calldata.length < 2 ^ 32) : Rs 0 F none := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata
        (callbackData F.start.context.calldata + Bytes.toU256 [96]) j) (paramOff F.start.context.calldata
          (callbackParams F.start.context.calldata) j) := by
    intro j lt
    apply accepted
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := callback_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code, pre⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkR (Rs := Rs) specs ok word four
    sized.1 spine rfl frame.entered.stack memory rfl

theorem callback_rel {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop}
    [∀ r, LoopWalk (Rs r)] (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (RoundOk acts r))
    (e : F.start.context.calldata = callbackRequest acts)
    (short : F.start.context.calldata.length < 2 ^ 32) : Rs 0 F none :=
  callback_relFor frame sized (fun _ _ _ ⟨a, get, code, _⟩ => ⟨a, get, code⟩) specs e short

theorem withoutUnlock_spares {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (mint : a.code = 0x02)
    (e : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → MintC F x s :=
  fun x hx s sp => ((withoutUnlock_rel frame sized (spareSpecs frame settles mint) e short)
    (fun _ => StoreFree.refl F) List.suffix_rfl x hx).2 s sp

theorem callback_spares {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (mint : a.code = 0x02)
    (e : F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → MintC F x s :=
  fun x hx s sp => ((callback_rel frame sized (spareSpecs frame settles mint) e short)
    (fun _ => StoreFree.refl F) List.suffix_rfl x hx).2 s sp

/-! ### The request -/

/-- **Nothing stores before a mint's store of `nextTokenId`.** In a frame of the position manager
entered with a request `pay.before ++ a :: pay.after` (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`) whose payment only settles and whose action
`a` is a mint (code `0x02`), every `modifyLiquidity` spawn `x` of the frame is tied to a check node
`g` where the token `T` had no owner (`MintAt`), the frame hashed `(T, 2)`, only static calls lie
between `g` and `x`, and the call's salt word is `T`; the mint's store `y` of `nextTokenId` (from
`T` to `T + 1`, the node `y'` after it, only static calls from `y` to `g`: `MintSlotOf`) has no
`SSTORE` before it on the frame's spine. `short` bounds the frame's own call data. Entered with
`modifyLiquidities` the frame makes no such call (`modify_spawn_head`). -/
theorem request_mintSpares {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction} (mint : a.code = 0x02)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∃ g T y y', MintAt F g T ∧ T.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧
        Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧
        calldataWord s.child.message.context.calldata 8 = T.toNat ∧ MintSlotOf F g T y y' ∧
        ∃ pre, pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run ∧ ∀ w ∈ pre, ¬ IsSStoreNode w := by
  intro x hx s sp
  rcases data with e | e
  · cases entry with
    | unlocking deadline =>
      have selE : entrySelector F = selModifyLiquidities := by
        unfold entrySelector
        rw [e, actionsRequest, List.append_assoc, List.append_assoc,
          calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
        decide +kernel
      exact fun sel => (noMod_of_head (x := x) (by rw [modify_spawn_head selE frame sized x hx s sp]; decide) sel).elim
    | withoutUnlock => exact withoutUnlock_spares frame sized settles mint e short x hx s sp
  · exact callback_spares frame sized settles mint e short x hx s sp

end Blanc.V4.Proof.MintSparesRequest

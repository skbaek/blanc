import Blanc.Chain.PlaceRange
import Blanc.Chain.CodeHistoryFrame
import Blanc.Chain.StaticSubtree
import Blanc.Lift.CallBoundary
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWindows
import Blanc.Chain.RootDeletion

/-! # USDC's proxy slots and well-formedness at every point of a range of blocks

Goal `blanc-uniswap-line-v1`, the USDC point carry (part (ii)): `Chain.PlaceRange`'s carry
instantiated for USDC's storage words. The property (`UsdcInv`): the implementation slot holds one
of `impls`, the admin slot one of `admins`, and USDC is well-formed (`UsdcFrameWellFormed`, read on
the words). The frame predicate (`UsdcFrm`): the frame is among its root's visits, a frame running
as USDC runs the proxy or a member's code, a frame running as a member (an implementation's own
address or the library's) runs a member's code, and a proxy frame on the admin path (its caller is
the admin word where it starts) carries an allowed selector and argument (`AdminAllowed`).

The obligations, discharged from named inputs (`UsdcPlaceInputs`):

* an `SSTORE` into USDC: the proxy's by `ProxyWalk.proxy_frame` and the admin path's provenance;
  an implementation's by (E′) `UsdcSlotsUntouched` and (E″) `UsdcStoresKeepWellFormed`, with its
  hash premise from `UsdcHashedApart`; the library's never (`LibraryPersists`);
* no frame running as USDC self-destructs: the operand facts (`proxy_operandSafe`,
  `UsdcDelegatesOnly`, `LibraryPersists`);
* every child (rolled back or not) is admitted: its code by the route of its call, and the
  provenance of an admin-path proxy frame from `AdminSends` (the admin `usdcAdmin`), or from the
  upgrader's conduct at the call site with its code and slots there (`UpgraderHeld`).

The range of blocks is `k` to `e` (from the seed at the end of block `k - 1`), inside `S*` to `F`.
The member list `members`, the lists `impls` and `admins`, and the codes are parameters
(`UsdcPlaceSetup`), so that the window-indexed assembly (part (iii)) can seed each stretch where its
members hold their codes.
-/

namespace Blanc.V4.Usdc.PlacePoints

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk

/-- The deployed proxy's runtime. -/
abbrev proxyCode : ByteArray := Blanc.Lift.Usdc.Proxy.code

/-! ## 1. The property and the frame predicate -/

/-- **USDC's well-formedness on its words** (`UsdcFrameWellFormed`, read off the words). -/
def WFWords (wd : U256 → U256) : Prop :=
  (wd (8 : Nat).toU256).toNat / 2 ^ 160 % 2 ^ 8 ≠ 0 ∧ StringWordOk (wd (4 : Nat).toU256).toNat ∧
    StringWordOk (wd (5 : Nat).toU256).toNat ∧ StringWordOk (wd (7 : Nat).toU256).toNat

theorem wfWords_iff (w : World) : WFWords (wordsOf usdc w) ↔ UsdcFrameWellFormed w := Iff.rfl

/-- **The carried property**: the implementation slot holds one of `impls`, the admin slot one of
`admins`, and USDC is well-formed. -/
def UsdcInv (impls admins : List Address) (wd : U256 → U256) : Prop :=
  (∃ v ∈ impls, wd usdcImplSlot.toU256 = v.toU256) ∧
    (∃ a ∈ admins, wd usdcAdminSlot.toU256 = a.toU256) ∧ WFWords wd

/-- **An allowed admin operation**: a `changeAdmin` names one of `admins`; an `upgradeTo` or
`upgradeToAndCall` names one of `impls` (as the proxy decodes the call). -/
def AdminAllowed (impls admins : List Address) (ctx : CallContext) : Prop :=
  (selW ctx = selChangeAdmin → ∃ a ∈ admins, argW ctx = a.toU256) ∧
    (selW ctx = selUpgradeTo ∨ selW ctx = selUpgradeToAndCall → ∃ v ∈ impls, argW ctx = v.toU256)

/-- **The parameters**: the implementations' codes, the members (the implementations' and the
library's addresses, where they hold their codes), the code map, the lists the slots range over,
and the upgraders' codes. -/
structure UsdcPlaceSetup where
  codes : UsdcCodes
  members : List Address
  codeOf : Address → ByteArray
  impls : List Address
  admins : List Address
  upgraderCode : UsdcWindow → ByteArray

/-- **The frame predicate** for a root. -/
def UsdcFrm (S : UsdcPlaceSetup) (root : TopLevel.Execution) (F : Frame.Run.Node) : Prop :=
  VisitIn (rootNode root) F ∧
    (F.start.context.recipient = usdc → RunsMemberCode (usdc :: S.members) S.codeOf F.start.context) ∧
    (F.start.context.recipient ∈ S.members → RunsMemberCode S.members S.codeOf F.start.context) ∧
    (F.start.context.recipient = usdc → F.start.context.code = proxyCode →
      F.start.context.isStatic = false →
      F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160 →
      AdminAllowed S.impls S.admins F.start.context)

/-! ## 2. The named inputs -/

/-- **The roots of blocks `k` to `e`.** -/
def RootsIn (hist : History) (k e : Nat) (root : TopLevel.Execution) : Prop :=
  ∃ j r, hist.runs[j]? = some r ∧ k ≤ j ∧ j ≤ e ∧ root ∈ r.body.executions

/-- **The hash premise of USDC's implementation frames** over blocks `k` to `e` (virtually
certain): every frame running an implementation as USDC in a root of those blocks, rolled back or
not, has what it hashed (with the words of the long strings it can reach) apart from USDC's plain
slots and from the proxy's two slots (`UsdcFrameApart`). -/
def UsdcHashedApart (hist : History) (codes : UsdcCodes) (k e : Nat) : Prop :=
  ∀ root, RootsIn hist k e root → ∀ u ∈ root.run.visits, u.frameStart = true →
    u.node.start.context.recipient = usdc → ∀ I, u.node.start.context.code = codes.code I →
    UsdcFrameApart u.node [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)]

/-- **The upgraders' code and slots where they call as the admin** over blocks `k` to `e`, for the
upgraders among `admins`. Every frame running as window `w`'s upgrader that makes a call into USDC
from its own spine, where USDC's admin word is the upgrader, runs the upgrader's code with its array bound, and at the
call site the upgrader's slot 2 holds `w.new` and its slot 3 `usdcAdmin`. -/
def UpgraderHeld (hist : History) (k e : Nat) (upgraderCode : UsdcWindow → ByteArray)
    (admins : List Address) : Prop :=
  ∀ root, RootsIn hist k e root → ∀ u ∈ root.run.visits, u.frameStart = true →
    ∀ w ∈ usdcWindows, w.upgrader ∈ admins → u.node.start.context.recipient = w.upgrader →
    ∀ c ∈ Frame.Run.calls u.node.run, c.site.node ∈ Frame.Run.spine u.node.run →
      c.child.message.context.recipient = usdc →
      wordsOf usdc c.site.node.start.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 →
      u.node.start.context.code = upgraderCode w ∧ UpgraderArrayBound w u.node ∧
      (c.site.node.start.state.world.state.get w.upgrader).storage.get (2 : Nat).toU256 = w.new.toU256 ∧
      (c.site.node.start.state.world.state.get w.upgrader).storage.get (3 : Nat).toU256 = usdcAdmin.toU256

/-- **No root of blocks `k` to `e` is sent by an upgrader among `admins` while it is the admin**:
where a root is entered with USDC's admin word the upgrader, the root's caller is not the
upgrader. -/
def NoUpgraderRoots (hist : History) (k e : Nat) (admins : List Address) : Prop :=
  ∀ root, RootsIn hist k e root → ∀ w ∈ usdcWindows, w.upgrader ∈ admins →
    wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 →
    root.running.context.caller ≠ w.upgrader

/-- **What the carry over blocks `k` to `e` assumes**, for a history numbered from `n0`. -/
structure UsdcPlaceInputs (hist : History) (n0 k e : Nat) (S : UsdcPlaceSetup) : Prop where
  /-- USDC and the members hold nonempty, non-designator codes. -/
  memberCodes : MemberCodes (usdc :: S.members) S.codeOf
  proxyOf : S.codeOf usdc = proxyCode
  usdcOutside : usdc ∉ S.members
  /-- Each member runs an implementation (v2.2 with the library a member) or the library. -/
  memberKinds : ∀ b ∈ S.members, (∃ I, S.codeOf b = S.codes.code I ∧
      (I = .v22 → S.codes.libAddr ∈ S.members ∧ S.codeOf S.codes.libAddr = S.codes.lib)) ∨
    S.codeOf b = S.codes.lib
  /-- No member's code is the proxy's (byte rows). -/
  proxyApart : ∀ b ∈ S.members, S.codeOf b ≠ proxyCode
  implsMembers : ∀ v ∈ S.impls, v ∈ S.members
  adminIn : usdcAdmin ∈ S.admins
  /-- Each admin is `usdcAdmin` or an upgrader whose next implementation is listed. -/
  adminKinds : ∀ a ∈ S.admins, a = usdcAdmin ∨ ∃ w ∈ usdcWindows, a = w.upgrader ∧ w.new ∈ S.impls
  /-- Each upgrader installed in the range is listed. -/
  adminTargets : ∀ w ∈ usdcWindows, n0 + k ≤ w.opens → w.opens ≤ n0 + e → w.upgrader ∈ S.admins
  range : proxyFrom < n0 + k ∧ n0 + e ≤ proxyTo
  adminSends : AdminSends hist n0
  forks : ∀ root, RootsIn hist k e root → UsdcForkScope root.running.context.block.fork
  hashedApart : UsdcHashedApart hist S.codes k e
  upgraderHeld : UpgraderHeld hist k e S.upgraderCode S.admins
  upgraders : ∀ w ∈ usdcWindows, UpgraderConduct w (S.upgraderCode w)
  noUpgraderRoots : NoUpgraderRoots hist k e S.admins
  delegatesOnly : ∀ I, UsdcDelegatesOnly S.codes I
  libPersists : LibraryPersists S.codes
  slotsUntouched : ∀ I, UsdcSlotsUntouched S.codes I
  storesKeep : ∀ I, UsdcStoresKeepWellFormed S.codes I

/-! ## 3. Small facts -/

theorem implSlot_ne_admin : usdcImplSlot.toU256 ≠ usdcAdminSlot.toU256 := by decide +kernel

theorem plain_ne_impl : (8 : Nat).toU256 ≠ usdcImplSlot.toU256 ∧ (4 : Nat).toU256 ≠ usdcImplSlot.toU256 ∧
    (5 : Nat).toU256 ≠ usdcImplSlot.toU256 ∧ (7 : Nat).toU256 ≠ usdcImplSlot.toU256 := by decide +kernel

theorem plain_ne_admin : (8 : Nat).toU256 ≠ usdcAdminSlot.toU256 ∧ (4 : Nat).toU256 ≠ usdcAdminSlot.toU256 ∧
    (5 : Nat).toU256 ≠ usdcAdminSlot.toU256 ∧ (7 : Nat).toU256 ≠ usdcAdminSlot.toU256 := by decide +kernel

theorem sel_ne : selChangeAdmin ≠ selUpgradeTo ∧ selChangeAdmin ≠ selUpgradeToAndCall := by decide +kernel

theorem wfWords_update {wd : U256 → U256} (h : WFWords wd) {k : U256} (h8 : (8 : Nat).toU256 ≠ k)
    (h4 : (4 : Nat).toU256 ≠ k) (h5 : (5 : Nat).toU256 ≠ k) (h7 : (7 : Nat).toU256 ≠ k) (v : U256) :
    WFWords (Function.update wd k v) := by
  unfold WFWords
  rw [Function.update_of_ne h8, Function.update_of_ne h4, Function.update_of_ne h5,
    Function.update_of_ne h7]
  exact h

theorem mask_addr (a : Address) : a.toU256 &&& mask160 = a.toU256 := Blanc.Lift.Address.toU256_and_mask160 a

theorem operandSafe_cons {B : List Address} {x : Frame.Run.Node} (a : Address) (h : OperandSafe B x) :
    OperandSafe (a :: B) x := by
  refine ⟨h.1, h.2.1, fun hd => ?_⟩
  obtain ⟨t, ht, rest⟩ := h.2.2 hd
  exact ⟨t, List.mem_cons_of_mem _ ht, rest⟩

theorem memberCodes_tail {a : Address} {B : List Address} {codeOf : Address → ByteArray}
    (hm : MemberCodes (a :: B) codeOf) : MemberCodes B codeOf :=
  ⟨fun b hb => hm.size_ne b (List.mem_cons_of_mem _ hb),
    fun b hb => hm.not_designator b (List.mem_cons_of_mem _ hb)⟩

theorem codesHeld_tail {a : Address} {B : List Address} {codeOf : Address → ByteArray} {s : State}
    (h : CodesHeld (a :: B) codeOf s) : CodesHeld B codeOf s :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The words after a storing step: the stored key set to the stored value. -/
theorem post_words {F : Frame.Run.Node} {i : Nat} (c : NextAt F i)
    (st : Blanc.Lift.IsSStoreNode (nextNode c)) (hrec : c.r.context.recipient = usdc) :
    wordsOf usdc c.state.world = Function.update (wordsOf usdc c.r.state.world)
      (Blanc.Lift.SStoreKey (nextNode c)) (Blanc.Lift.SStoreVal (nextNode c)) := by
  have post := sstore_post_world st rfl hrec
  funext k
  by_cases hk : k = Blanc.Lift.SStoreKey (nextNode c)
  · subst hk
    rw [Function.update_self]
    exact post.1
  · rw [Function.update_of_ne hk]
    exact post.2 k hk
/-! ## 4. Per-root inputs, with the `changeAdmin` targets -/

/-- **The frame predicate with `changeAdmin` targets `T`**: `UsdcFrm`, with an admin-path
`changeAdmin` naming one of `T` (`UsdcFrm S` is `UsdcFrmT S S.admins`). -/
def UsdcFrmT (S : UsdcPlaceSetup) (T : List Address) (root : TopLevel.Execution) (F : Frame.Run.Node) :
    Prop :=
  VisitIn (rootNode root) F ∧
    (F.start.context.recipient = usdc → RunsMemberCode (usdc :: S.members) S.codeOf F.start.context) ∧
    (F.start.context.recipient ∈ S.members → RunsMemberCode S.members S.codeOf F.start.context) ∧
    (F.start.context.recipient = usdc → F.start.context.code = proxyCode →
      F.start.context.isStatic = false →
      F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160 →
      AdminAllowed S.impls T F.start.context)

theorem usdcFrm_eq (S : UsdcPlaceSetup) : UsdcFrm S = UsdcFrmT S S.admins := rfl

/-- **`UpgraderHeld` at one root.** -/
def UpgraderHeldAt (root : TopLevel.Execution) (upgraderCode : UsdcWindow → ByteArray)
    (admins : List Address) : Prop :=
  ∀ u ∈ root.run.visits, u.frameStart = true →
    ∀ w ∈ usdcWindows, w.upgrader ∈ admins → u.node.start.context.recipient = w.upgrader →
    ∀ c ∈ Frame.Run.calls u.node.run, c.site.node ∈ Frame.Run.spine u.node.run →
      c.child.message.context.recipient = usdc →
      wordsOf usdc c.site.node.start.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 →
      u.node.start.context.code = upgraderCode w ∧ UpgraderArrayBound w u.node ∧
      (c.site.node.start.state.world.state.get w.upgrader).storage.get (2 : Nat).toU256 = w.new.toU256 ∧
      (c.site.node.start.state.world.state.get w.upgrader).storage.get (3 : Nat).toU256 = usdcAdmin.toU256

/-- **The setup's facts that hold everywhere**: the members' codes and kinds, and the
implementation side's (D), (L), (E′), (E″). -/
structure UsdcSetupFacts (S : UsdcPlaceSetup) : Prop where
  memberCodes : MemberCodes (usdc :: S.members) S.codeOf
  proxyOf : S.codeOf usdc = proxyCode
  usdcOutside : usdc ∉ S.members
  memberKinds : ∀ b ∈ S.members, (∃ I, S.codeOf b = S.codes.code I ∧
      (I = .v22 → S.codes.libAddr ∈ S.members ∧ S.codeOf S.codes.libAddr = S.codes.lib)) ∨
    S.codeOf b = S.codes.lib
  proxyApart : ∀ b ∈ S.members, S.codeOf b ≠ proxyCode
  implsMembers : ∀ v ∈ S.impls, v ∈ S.members
  delegatesOnly : ∀ I, UsdcDelegatesOnly S.codes I
  libPersists : LibraryPersists S.codes
  slotsUntouched : ∀ I, UsdcSlotsUntouched S.codes I
  storesKeep : ∀ I, UsdcStoresKeepWellFormed S.codes I

/-- **What the carry assumes at one root**, with the `changeAdmin` targets `T` (a sublist of the
admins containing `usdcAdmin`): the setup's facts, the admin's frames of the root (each allowed
with targets `T`), the root's fork, its hash premise, the upgraders' code and slots where they call
as the admin, their conduct, and that no upgrader sends the root while it is the admin. -/
structure UsdcRootInputs (S : UsdcPlaceSetup) (T : List Address) (root : TopLevel.Execution) : Prop
    extends UsdcSetupFacts S where
  homeTarget : usdcAdmin ∈ T
  targets : ∀ a ∈ T, a ∈ S.admins
  adminKinds : ∀ a ∈ S.admins, a = usdcAdmin ∨ ∃ w ∈ usdcWindows, a = w.upgrader ∧ w.new ∈ S.impls
  adminSends : ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
    u.node.start.context.caller = usdcAdmin → AdminAllowed S.impls T u.node.start.context
  fork : UsdcForkScope root.running.context.block.fork
  hashedApart : ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
    ∀ I, u.node.start.context.code = S.codes.code I →
    UsdcFrameApart u.node [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)]
  upgraderHeld : UpgraderHeldAt root S.upgraderCode S.admins
  upgraders : ∀ w ∈ usdcWindows, UpgraderConduct w (S.upgraderCode w)
  noUpgraderRoot : ∀ w ∈ usdcWindows, w.upgrader ∈ S.admins →
    wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 →
    root.running.context.caller ≠ w.upgrader

theorem UsdcPlaceInputs.facts {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup}
    (P : UsdcPlaceInputs hist n0 k e S) : UsdcSetupFacts S :=
  ⟨P.memberCodes, P.proxyOf, P.usdcOutside, P.memberKinds, P.proxyApart, P.implsMembers,
    P.delegatesOnly, P.libPersists, P.slotsUntouched, P.storesKeep⟩

/-- An opening by the home admin changes the admin only. Its argument
cannot select an implementation, even when the proxy admits legacy code. -/
theorem UsdcPlaceInputs.home_call {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup}
    (P : UsdcPlaceInputs hist n0 k e S) {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (J : List Address) :
    ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
      u.node.start.context.caller = usdcAdmin → AdminAllowed J S.admins u.node.start.context := by
  intro u hu hs hrec hca
  obtain ⟨j, r, hr, hkj, hje, hrt⟩ := hroot
  have sends := P.adminSends (n0 + j) (by have := P.range.1; omega) (by have := P.range.2; omega)
  rw [Nat.add_sub_cancel_left] at sends
  obtain ⟨w, hw, hopen, -, hsel, harg⟩ := sends r hr root hrt u hu hs hrec hca
  refine ⟨fun _ => ⟨w.upgrader, P.adminTargets w hw (by omega) (by omega), harg⟩, fun h => ?_⟩
  rcases h with h | h <;> rw [hsel] at h
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)

/-- **The range's inputs at one of its roots**, with the targets all the admins. -/
theorem UsdcPlaceInputs.atRoot {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup}
    (P : UsdcPlaceInputs hist n0 k e S) {root : TopLevel.Execution} (hroot : RootsIn hist k e root) :
    UsdcRootInputs S S.admins root where
  toUsdcSetupFacts := P.facts
  homeTarget := P.adminIn
  targets := fun _ h => h
  adminKinds := P.adminKinds
  adminSends := P.home_call hroot S.impls
  fork := P.forks root hroot
  hashedApart := P.hashedApart root hroot
  upgraderHeld := P.upgraderHeld root hroot
  upgraders := P.upgraders
  noUpgraderRoot := P.noUpgraderRoots root hroot

/-! ## 5. Facts at the visits of a root -/

theorem spine_start_inv {Q : World → Prop} {F : Frame.Run.Node} {i : Nat} (upTo : SpineUpTo Q F i) :
    Q F.start.state.world := by
  rcases F with ⟨r, out, t⟩
  exact upTo 0 (Nat.zero_le i) _ (spine_zero t)


namespace Root

section

variable {S : UsdcPlaceSetup} (G : UsdcSetupFacts S)
include G

/-- **What a visited frame inherits from its root**: entered fresh, the root's block, and the
members' codes where it starts. -/
theorem visit_facts {root : TopLevel.Execution}
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F) :
    F.start.Entered ∧ F.start.context.block = root.running.context.block ∧
      CodesHeld (usdc :: S.members) S.codeOf F.start.state.world.state := by
  obtain ⟨u, hu, hs, rfl⟩ := hF
  refine ⟨Frame.Run.visits_entered root.run hent hu hs, Frame.Run.visits_block root.run hu, ?_⟩
  obtain ⟨ev, hev, hvisit⟩ := List.mem_filterMap.mp hu
  cases ev with
  | exit => cases hvisit
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst w
    exact fun c hcA =>
      (frame_events_keep_code root.run (G.memberCodes.size_ne c hcA) (hca c hcA).entry [] true true [] 0).2
        (.visit u) hev 0 false []

/-- **The operand facts of a frame running as USDC or a member**, given which code it runs and the
property where it starts. -/
theorem frame_operands {F : Frame.Run.Node} (hent : F.start.Entered)
    (hfork : UsdcForkScope F.start.context.block.fork)
    (hrun : ∃ c ∈ usdc :: S.members, F.start.context.code = S.codeOf c ∧
      (c = usdc → F.start.context.recipient = usdc))
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world)) :
    ∀ x ∈ Frame.Run.spine F.run, OperandSafe S.members x := by
  obtain ⟨c, hc, hcode, hcu⟩ := hrun
  rcases List.mem_cons.mp hc with rfl | hcB
  · rw [G.proxyOf] at hcode
    obtain ⟨v, hv, hveq⟩ := hinv.1
    refine proxy_operandSafe hcode hent ⟨v, G.implsMembers v hv, ?_⟩
    unfold implW
    rw [hcu rfl]
    exact hveq
  · intro x hx
    rcases G.memberKinds c hcB with ⟨I, hI, hlib⟩ | hl
    · obtain ⟨nsd, msgs⟩ := G.delegatesOnly I _ F hfork rfl (hcode.trans hI) hent x hx
      refine ⟨nsd, fun h => ?_, fun h => ?_⟩
      · rcases msgs _ h with h' | h' | ⟨-, h', -⟩ <;> cases h'
      · rcases msgs _ h with h' | h' | ⟨hv22, -, gas, rest, hst⟩
        · cases h'
        · cases h'
        · exact ⟨_, (hlib hv22).1, gas, rest, hst⟩
    · obtain ⟨nsd, msgs, -⟩ := G.libPersists _ F hfork rfl (hcode.trans hl) hent x hx
      refine ⟨nsd, fun h => ?_, fun h => ?_⟩
      · rcases msgs _ h with h' | h' <;> cases h'
      · rcases msgs _ h with h' | h' <;> cases h'

/-- The code clause of `UsdcFrmT`, as `frame_operands` asks it, for a frame running as a member. -/
theorem runs_of_frm {T : List Address} {root : TopLevel.Execution} {F : Frame.Run.Node}
    (frm : UsdcFrmT S T root F) (hA : F.start.context.recipient ∈ usdc :: S.members) :
    ∃ c ∈ usdc :: S.members, F.start.context.code = S.codeOf c ∧
      (c = usdc → F.start.context.recipient = usdc) := by
  by_cases hu : F.start.context.recipient = usdc
  · obtain ⟨c, hc, hcode⟩ := frm.2.1 hu
    exact ⟨c, hc, hcode, fun _ => hu⟩
  · have hB : F.start.context.recipient ∈ S.members := (List.mem_cons.mp hA).resolve_left hu
    obtain ⟨c, hc, hcode⟩ := frm.2.2.1 hB
    refine ⟨c, List.mem_cons_of_mem _ hc, hcode, fun h => ?_⟩
    subst h
    exact absurd hc G.usdcOutside

/-- The property where a root is entered, from its checkpoint. -/
theorem running_inv {root : TopLevel.Execution} (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    {Q : (U256 → U256) → Prop} (h : Q (wordsOf usdc root.frame.checkpoint.world)) :
    Q (wordsOf usdc root.running.state.world) := by
  have hroot := hca usdc List.mem_cons_self
  have hcp : (root.frame.checkpoint.world.state.get usdc).code.size ≠ 0 := by
    change (root.frame.checkpoint.world.state.getCode usdc).size ≠ 0
    rw [hroot.checkpoint]
    exact G.memberCodes.size_ne usdc List.mem_cons_self
  have kent := (enterWith_keeps_account usdc root.frame root.frame.checkpoint (Or.inr hcp)
    hroot.depositOther).1 root.running root.entered
  have heq : wordsOf usdc root.running.state.world = wordsOf usdc root.frame.checkpoint.world := by
    funext x
    unfold wordsOf
    rw [kent.storage]
  rw [heq]
  exact h

end

/-- An upgrader's conduct at a call into USDC gives an allowed call, when `usdcAdmin` is a
target. -/
theorem allowed_of_conduct {impls T : List Address} (hT : usdcAdmin ∈ T) {w : UsdcWindow}
    {ctx : CallContext} {s : Storage}
    (h2 : s.get (2 : Nat).toU256 = w.new.toU256) (h3 : s.get (3 : Nat).toU256 = usdcAdmin.toU256)
    (hnew : w.new ∈ impls)
    (hc : (selW ctx = selUpgradeTo ∧ argW ctx = s.get (2 : Nat).toU256 &&& mask160) ∨
      (selW ctx = selChangeAdmin ∧ argW ctx = s.get (3 : Nat).toU256 &&& mask160) ∨
      (selW ctx ≠ selUpgradeTo ∧ selW ctx ≠ selUpgradeToAndCall ∧ selW ctx ≠ selChangeAdmin)) :
    AdminAllowed impls T ctx := by
  rcases hc with ⟨hsel, harg⟩ | ⟨hsel, harg⟩ | ⟨h1, h2', h3'⟩
  · rw [h2, mask_addr] at harg
    refine ⟨fun h => absurd (hsel.symm.trans h) (Ne.symm sel_ne.1), fun _ => ⟨w.new, hnew, harg⟩⟩
  · rw [h3, mask_addr] at harg
    refine ⟨fun _ => ⟨usdcAdmin, hT, harg⟩, fun h => ?_⟩
    rcases h with h | h <;> rw [hsel] at h
    · exact absurd h sel_ne.1
    · exact absurd h sel_ne.2
  · exact ⟨fun h => absurd h h3', fun h => by rcases h with h | h <;> contradiction⟩

/-- The implementations an admin can install can form a smaller set than
the implementations that may already be installed during a window. -/
structure Targets (S : UsdcPlaceSetup) (T : List Address) (root : TopLevel.Execution)
    (J : List Address) : Prop where
  adminKinds : ∀ a ∈ S.admins, a = usdcAdmin ∨ ∃ w ∈ usdcWindows, a = w.upgrader ∧ w.new ∈ J
  adminSends : ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
    u.node.start.context.caller = usdcAdmin → AdminAllowed J T u.node.start.context

theorem allTargets {S : UsdcPlaceSetup} {T : List Address} {root : TopLevel.Execution}
    (P : UsdcRootInputs S T root) : Targets S T root S.impls :=
  ⟨P.adminKinds, P.adminSends⟩

/-- **The admin path's provenance at a visited frame**, from the root's inputs, given what the
route of the call says when the caller is an upgrader. -/
theorem prov_of_targets {S : UsdcPlaceSetup} {T : List Address} {root : TopLevel.Execution}
    {J : List Address} (P : Targets S T root J) {G : Frame.Run.Node} (hG : VisitIn (rootNode root) G)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world))
    (hup : ∀ w ∈ usdcWindows, w.upgrader ∈ S.admins → G.start.context.caller = w.upgrader →
      wordsOf usdc G.start.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 → w.new ∈ J →
      AdminAllowed J T G.start.context)
    (hrec : G.start.context.recipient = usdc)
    (hcaller : G.start.context.caller.toU256 = admW G.start.context G.start.state.world &&& mask160) :
    AdminAllowed J T G.start.context := by
  obtain ⟨a, ha, haeq⟩ := hinv.2.1
  have hadm : admW G.start.context G.start.state.world = a.toU256 := by
    unfold admW
    rw [hrec]
    exact haeq
  rw [hadm, mask_addr] at hcaller
  have hca : G.start.context.caller = a := Address.toU256_inj hcaller
  rcases P.adminKinds a ha with rfl | ⟨w, hw, rfl, hnew⟩
  · obtain ⟨u, hu, hs, rfl⟩ := hG
    exact P.adminSends u hu hs hrec hca
  · refine hup w hw ha hca ?_ hnew
    unfold admW at hadm
    rw [hrec] at hadm
    exact hadm

theorem prov_of_admin {S : UsdcPlaceSetup} {T : List Address} {root : TopLevel.Execution}
    (P : UsdcRootInputs S T root) {G : Frame.Run.Node} (hG : VisitIn (rootNode root) G)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world))
    (hup : ∀ w ∈ usdcWindows, w.upgrader ∈ S.admins → G.start.context.caller = w.upgrader →
      wordsOf usdc G.start.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 → w.new ∈ S.impls →
      AdminAllowed S.impls T G.start.context)
    (hrec : G.start.context.recipient = usdc)
    (hcaller : G.start.context.caller.toU256 = admW G.start.context G.start.state.world &&& mask160) :
    AdminAllowed S.impls T G.start.context :=
  prov_of_targets (allTargets P) hG hinv hup hrec hcaller

/-- A frame's hash premise, from the root's. -/
theorem apart_of_visit {S : UsdcPlaceSetup} {T : List Address} {root : TopLevel.Execution}
    (P : UsdcRootInputs S T root) {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F)
    (hrec : F.start.context.recipient = usdc) {I : UsdcVersion} (hcode : F.start.context.code = S.codes.code I) :
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] := by
  obtain ⟨u, hu, hs, rfl⟩ := hF
  exact P.hashedApart u hu hs hrec I hcode

/-! ## 6. The place rules for USDC at a root -/

section

variable {S : UsdcPlaceSetup} {T : List Address} {root : TopLevel.Execution} (P : UsdcRootInputs S T root)
include P

/-- **An `SSTORE` into USDC keeps the property.** -/
theorem usdc_sstore (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : UsdcFrmT S T root F)
    (upTo : SpineUpTo (fun w => UsdcInv S.impls S.admins (wordsOf usdc w)) F i)
    (hrec : c.r.context.recipient = usdc) (st : Blanc.Lift.IsSStoreNode (nextNode c)) :
    UsdcInv S.impls S.admins (Function.update (wordsOf usdc c.r.state.world)
      (Blanc.Lift.SStoreKey (nextNode c)) (Blanc.Lift.SStoreVal (nextNode c))) := by
  obtain ⟨hentF, hblk, hcodes⟩ := visit_facts P.toUsdcSetupFacts hca hent frm.1
  have hfork : UsdcForkScope F.start.context.block.fork := by rw [hblk]; exact P.fork
  have member : nextNode c ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctxEq : c.r.context = F.start.context := spine_context F.run (nextNode c) member
  have hrecF : F.start.context.recipient = usdc := ctxEq ▸ hrec
  have before : UsdcInv S.impls S.admins (wordsOf usdc c.r.state.world) :=
    upTo i (Nat.le_refl i) (nextNode c) c.onSpine
  have startInv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world) := spine_start_inv upTo
  have hpost := post_words c st hrec
  obtain ⟨cc, hcc, hcode⟩ := frm.2.1 hrecF
  rcases List.mem_cons.mp hcc with rfl | hcB
  · rw [P.proxyOf] at hcode
    by_cases hst : F.start.context.isStatic = true
    · have kept := (static_step_sk (ctxEq ▸ hst : c.r.context.isStatic = true) c.stepped).2 usdc
      have heq : wordsOf usdc c.state.world = wordsOf usdc c.r.state.world := by
        funext x
        unfold wordsOf
        rw [kept]
      rw [← hpost, heq]
      exact before
    · have g := proxy_frame hcode hentF (nextNode c) member
      have hop : opOf (nextNode c) = some (.next (.plain .sstore)) := st.1
      obtain ⟨hcall, kk, rest, hstack, hcases⟩ := g.2.2.1 hop
      have allowed := frm.2.2.2 hrecF hcode (Bool.eq_false_iff.mpr hst) hcall
      have hkey : Blanc.Lift.SStoreKey (nextNode c) = kk := by
        unfold Blanc.Lift.SStoreKey
        rw [hstack]
        rfl
      have hval : Blanc.Lift.SStoreVal (nextNode c) = argW F.start.context := by
        unfold Blanc.Lift.SStoreVal
        rw [hstack]
        rfl
      rw [hkey, hval]
      obtain ⟨⟨v, hv, hveq⟩, ⟨a, ha, haeq⟩, hwf⟩ := before
      rcases hcases with ⟨rfl, hsel⟩ | ⟨rfl, hsel⟩
      · obtain ⟨a', ha', harg⟩ := allowed.1 hsel
        refine ⟨⟨v, hv, ?_⟩, ⟨a', P.targets a' ha', ?_⟩, ?_⟩
        · rw [Function.update_of_ne implSlot_ne_admin]
          exact hveq
        · rw [Function.update_self]
          exact harg
        · exact wfWords_update hwf plain_ne_admin.1 plain_ne_admin.2.1 plain_ne_admin.2.2.1
            plain_ne_admin.2.2.2 _
      · obtain ⟨v', hv', harg⟩ := allowed.2 hsel
        refine ⟨⟨v', hv', ?_⟩, ⟨a, ha, ?_⟩, ?_⟩
        · rw [Function.update_self]
          exact harg
        · rw [Function.update_of_ne (Ne.symm implSlot_ne_admin)]
          exact haeq
        · exact wfWords_update hwf plain_ne_impl.1 plain_ne_impl.2.1 plain_ne_impl.2.2.1
            plain_ne_impl.2.2.2 _
  · rcases P.memberKinds cc hcB with ⟨I, hI, hlib⟩ | hl
    · have runs : UsdcRuns S.codes I F.start.context.block.fork F :=
        ⟨beq_iff_eq.mpr hrecF, hcode.trans hI, rfl, hentF, fun h => by
          rw [hcodes _ (List.mem_cons_of_mem _ (hlib h).1), (hlib h).2]⟩
      have apart := apart_of_visit P frm.1 hrecF (hcode.trans hI)
      have wf0 : UsdcFrameWellFormed F.start.state.world := startInv.2.2
      have untouched := P.slotsUntouched I _ F hfork runs wf0 apart (nextNode c) member st
      have wfPost := P.storesKeep I _ F hfork runs wf0 apart (nextNode c) member st before.2.2
        ⟨_, _, c.rest⟩ rfl
      obtain ⟨⟨v, hv, hveq⟩, ⟨a, ha, haeq⟩, -⟩ := before
      refine ⟨⟨v, hv, ?_⟩, ⟨a, ha, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (Ne.symm untouched.1)]
        exact hveq
      · rw [Function.update_of_ne (Ne.symm untouched.2)]
        exact haeq
      · rw [← hpost]
        exact wfPost
    · exact absurd st (P.libPersists _ F hfork rfl (hcode.trans hl) hentF (nextNode c) member).2.2

/-- Any write to a wiring slot lies in its corresponding set of targets. -/
theorem wiring_store {J : List Address} (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (frm : UsdcFrmT { S with impls := J } T root F)
    (startInv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world))
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) (st : Blanc.Lift.IsSStoreNode x)
    (hrec : x.start.context.recipient = usdc) :
    (Blanc.Lift.SStoreKey x = usdcAdminSlot.toU256 → ∃ a ∈ T, Blanc.Lift.SStoreVal x = a.toU256) ∧
    (Blanc.Lift.SStoreKey x = usdcImplSlot.toU256 → ∃ v ∈ J, Blanc.Lift.SStoreVal x = v.toU256) := by
  obtain ⟨hentF, hblk, hcodes⟩ := visit_facts P.toUsdcSetupFacts hca hent frm.1
  have hfork : UsdcForkScope F.start.context.block.fork := by rw [hblk]; exact P.fork
  have ctxEq : x.start.context = F.start.context := spine_context F.run x hx
  have hrecF : F.start.context.recipient = usdc := ctxEq ▸ hrec
  obtain ⟨cc, hcc, hcode⟩ := frm.2.1 hrecF
  rcases List.mem_cons.mp hcc with rfl | hcB
  · rw [P.proxyOf] at hcode
    have hst : F.start.context.isStatic = false := ctxEq ▸ sstore_not_static st
    have g := proxy_frame hcode hentF x hx
    have hop : opOf x = some (.next (.plain .sstore)) := st.1
    obtain ⟨hcall, kk, rest, hstack, hcases⟩ := g.2.2.1 hop
    have allowed := frm.2.2.2 hrecF hcode hst hcall
    have hkey : Blanc.Lift.SStoreKey x = kk := by
      unfold Blanc.Lift.SStoreKey
      rw [hstack]
      rfl
    have hval : Blanc.Lift.SStoreVal x = argW F.start.context := by
      unfold Blanc.Lift.SStoreVal
      rw [hstack]
      rfl
    rcases hcases with ⟨rfl, hsel⟩ | ⟨rfl, hsel⟩
    · obtain ⟨a', ha', harg⟩ := allowed.1 hsel
      exact ⟨fun _ => ⟨a', ha', hval.trans harg⟩, fun hk =>
        absurd (hk.symm.trans hkey) implSlot_ne_admin⟩
    · obtain ⟨v, hv, harg⟩ := allowed.2 hsel
      exact ⟨fun hk => absurd (hkey.symm.trans hk) implSlot_ne_admin,
        fun _ => ⟨v, hv, hval.trans harg⟩⟩
  · rcases P.memberKinds cc hcB with ⟨I, hI, hlib⟩ | hl
    · have runs : UsdcRuns S.codes I F.start.context.block.fork F :=
        ⟨beq_iff_eq.mpr hrecF, hcode.trans hI, rfl, hentF, fun h => by
          rw [hcodes _ (List.mem_cons_of_mem _ (hlib h).1), (hlib h).2]⟩
      have apart := apart_of_visit P frm.1 hrecF (hcode.trans hI)
      have away := P.slotsUntouched I _ F hfork runs startInv.2.2 apart x hx st
      exact ⟨fun h => absurd h away.2, fun h => absurd h away.1⟩
    · exact absurd st (P.libPersists _ F hfork rfl (hcode.trans hl) hentF x hx).2.2

/-- **An `SSTORE` into USDC's admin word writes one of the targets** `T`: on the spine of an
admitted frame where the property holds at its start. -/
theorem admin_store (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (frm : UsdcFrmT S T root F)
    (startInv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world))
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) (st : Blanc.Lift.IsSStoreNode x)
    (hrec : x.start.context.recipient = usdc) (hk : Blanc.Lift.SStoreKey x = usdcAdminSlot.toU256) :
    ∃ a ∈ T, Blanc.Lift.SStoreVal x = a.toU256 :=
  (wiring_store P (J := S.impls) hca hent frm startInv hx st hrec).1 hk

/-- **No frame running as USDC self-destructs.** -/
theorem usdc_noDestruct (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i) (frm : UsdcFrmT S T root F)
    (upTo : SpineUpTo (fun w => UsdcInv S.impls S.admins (wordsOf usdc w)) F i)
    (hrec : c.r.context.recipient = usdc) : c.r.getOp ≠ some (.halt .selfdestruct) := by
  obtain ⟨hentF, hblk, -⟩ := visit_facts P.toUsdcSetupFacts hca hent frm.1
  have hfork : UsdcForkScope F.start.context.block.fork := by rw [hblk]; exact P.fork
  have member : (⟨c.r, c.out, .halt c.stepped⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
    List.mem_of_getElem? c.onSpine
  have hrecF : F.start.context.recipient = usdc := (spine_context F.run _ member) ▸ hrec
  have hA : F.start.context.recipient ∈ usdc :: S.members := by rw [hrecF]; exact List.mem_cons_self
  exact (frame_operands P.toUsdcSetupFacts hentF hfork (runs_of_frm P.toUsdcSetupFacts frm hA)
    (spine_start_inv upTo) _ member).1

/-- **Every child of a spine node of an admitted frame is admitted**, rolled back or not. -/
theorem usdc_child_to {J : List Address} (A : Targets S T root J)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (frm : UsdcFrmT S T root F)
    (startInv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world))
    {n G : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run) (hG : childNode? n = some G)
    (childInv : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world)) : UsdcFrmT { S with impls := J } T root G := by
  obtain ⟨hentF, hblk, hcodes⟩ := visit_facts P.toUsdcSetupFacts hca hent frm.1
  have hfork : UsdcForkScope F.start.context.block.fork := by rw [hblk]; exact P.fork
  have hsgF : F.start.context.block.rules.stateGas = none := by
    rw [hblk]
    exact (hca usdc List.mem_cons_self).noStateGas
  have ctxEq : n.start.context = F.start.context := spine_context F.run n hn
  have hsg : n.start.context.block.rules.stateGas = none := by rw [ctxEq]; exact hsgF
  have hcodesN : CodesHeld (usdc :: S.members) S.codeOf n.start.state.world.state := fun b hb =>
    (spine_keep_code F.run (P.memberCodes.size_ne b hb) (hcodes b hb)).1 n hn
  obtain ⟨c, hc, hsite, p, pc, hs, he⟩ := spine_child_call F.run [] true true [] 0 hn hG
  have hGctx : G.start.context = c.child.message.context := Frame.enter_run_context he
  have hmB := memberCodes_tail P.memberCodes
  have opsN : n.start.context.recipient ∈ usdc :: S.members → OperandSafe S.members n := fun hA =>
    frame_operands P.toUsdcSetupFacts hentF hfork (runs_of_frm P.toUsdcSetupFacts frm (ctxEq ▸ hA))
      startInv n hn
  have hdel : n.start.context.recipient ∈ usdc :: S.members →
      (n.start.getOp = some (.next (.message .delegatecall)) ∨
        n.start.getOp = some (.next (.message .callcode))) →
      ∃ t ∈ S.members, c.child.message.codeAddress = some t := fun hA hop =>
    (delegateSafe_of_operand hmB hsg (codesHeld_tail hcodesN) (opsN hA)).2 _ _ _ hs hop
  have hsiteMem : c.site.node ∈ Frame.Run.spine F.run := by rw [hsite]; exact hn
  refine ⟨visitIn_child frm.1 hn hG, fun hrec => ?_, fun hrec => ?_, fun hrec hcode hns hcaller => ?_⟩
  · rw [hGctx] at hrec ⊢
    refine spawn_runs_member_code P.memberCodes hs hsg hcodesN (fun hA hop => ?_)
      (by rw [hrec]; exact List.mem_cons_self)
    obtain ⟨t, ht, h⟩ := hdel hA hop
    exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
  · rw [hGctx] at hrec ⊢
    exact spawn_runs_member_code hmB hs hsg (codesHeld_tail hcodesN)
      (fun hB hop => hdel (List.mem_cons_of_mem _ hB) hop) hrec
  · refine prov_of_targets A (visitIn_child frm.1 hn hG) childInv ?_ hrec hcaller
    intro w hw hwA hcw hadmG hnew
    have hadmN : wordsOf usdc c.site.node.start.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 := by
      rw [hsite, ← (child_start_words (P.memberCodes.size_ne usdc List.mem_cons_self) hs he
        (hcodesN usdc List.mem_cons_self)).1]
      exact hadmG
    rw [hGctx] at hrec hcode hns hcw ⊢
    have hA : c.child.message.context.recipient = n.start.context.recipient →
        n.start.context.recipient ∈ usdc :: S.members := fun h => by
      rw [← h, hrec]
      exact List.mem_cons_self
    obtain ⟨op, hop, ho⟩ := spawn_opcode hs
    cases op with
    | call =>
      obtain ⟨g0, target, value, ii, size, oi, os, rest, h7⟩ := Blanc.Lift.call_spawn_stack hsg ho
      obtain ⟨-, -, -, hcaller', -⟩ := Blanc.Lift.call_spawn_message h7 hsg ho
      have hFrec : F.start.context.recipient = w.upgrader := by rw [← ctxEq, ← hcaller', hcw]
      obtain ⟨u, hu, hus, hun⟩ := frm.1
      subst hun
      obtain ⟨hcodeU, hbound, h2, h3⟩ := P.upgraderHeld u hu hus w hw hwA hFrec c hc hsiteMem hrec hadmN
      exact allowed_of_conduct P.homeTarget h2 h3 hnew
        (P.upgraders w hw u.node hentF hsgF hFrec hcodeU hbound c hc hsiteMem hrec
          (by rw [hsite]; exact hop))
    | staticcall =>
      obtain ⟨g0, target, ii, size, oi, os, rest, h6⟩ := Blanc.Lift.staticcall_spawn_stack hsg ho
      have hstatic := (Blanc.Lift.message_step_spawn_eq_of_staticcall h6 hsg ho).2.1
      rw [hstatic] at hns
      cases hns
    | callcode =>
      have hr := (delegate_spawn_route hs hsg (.inr hop)).1
      exact absurd hop (opsN (hA hr)).2.1
    | delegatecall =>
      obtain ⟨hr, hroute⟩ := delegate_spawn_route hs hsg (.inl hop)
      obtain ⟨t, ht, hct⟩ := hdel (hA hr) (.inl hop)
      exact absurd (((hcodesN t (List.mem_cons_of_mem _ ht)).symm.trans (hroute t hct).symm).trans hcode)
        (P.proxyApart t ht)
    | create =>
      have hk := message_create_kind n.start.context n.start.state
      rw [ho] at hk
      have hcoded : (n.start.state.world.state.get usdc).code.size ≠ 0 := by
        change (n.start.state.world.state.getCode usdc).size ≠ 0
        rw [hcodesN usdc List.mem_cons_self]
        exact P.memberCodes.size_ne usdc List.mem_cons_self
      rcases create_recipient_ne hs hcoded with h | h
      · cases hk.symm.trans h
      · exact absurd hrec h
    | create2 =>
      have hk := message_create2_kind n.start.context n.start.state
      rw [ho] at hk
      have hcoded : (n.start.state.world.state.get usdc).code.size ≠ 0 := by
        change (n.start.state.world.state.getCode usdc).size ≠ 0
        rw [hcodesN usdc List.mem_cons_self]
        exact P.memberCodes.size_ne usdc List.mem_cons_self
      rcases create_recipient_ne hs hcoded with h | h
      · cases hk.symm.trans h
      · exact absurd hrec h

theorem usdc_child (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (frm : UsdcFrmT S T root F)
    (startInv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world))
    {n G : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run) (hG : childNode? n = some G)
    (childInv : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world)) : UsdcFrmT S T root G :=
  usdc_child_to P (allTargets P) hca hent frm startInv hn hG childInv

/-- **The place rules for USDC at a root**, and the frame predicate passes to every child. -/
theorem rules_at_root (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered) :
    PlaceRules usdc (UsdcInv S.impls S.admins) (UsdcFrmT S T root) ∧
      DescendAll usdc (UsdcInv S.impls S.admins) (UsdcFrmT S T root) := by
  refine ⟨⟨fun c frm upTo hrec st => usdc_sstore P hca hent c frm upTo hrec st,
    fun c frm upTo hrec => usdc_noDestruct P hca hent c frm upTo hrec,
    fun c frm upTo entry _ => usdc_child P hca hent frm (spine_start_inv upTo) c.node_mem rfl entry⟩,
    ?_⟩
  intro F frm spineInv n hn G hG
  obtain ⟨-, -, hcodes⟩ := visit_facts P.toUsdcSetupFacts hca hent frm.1
  obtain ⟨f, p, pc, hs, he⟩ := childNode?_spawn hG
  have hC := P.memberCodes.size_ne usdc List.mem_cons_self
  have codeN := (spine_keep_code F.run hC (hcodes usdc List.mem_cons_self)).1 n hn
  have words := (child_start_words hC hs he codeN).1
  have hF : F ∈ Frame.Run.spine F.run := by
    rcases F with ⟨r, out, t⟩
    exact List.mem_of_getElem? (spine_zero t)
  exact usdc_child P hca hent frm (spineInv F hF) hn hG (words ▸ spineInv n hn)

/-- **The root's own frame is admitted.** -/
theorem frm_root_to {J : List Address} (A : Targets S T root J) (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    UsdcFrmT { S with impls := J } T root (rootNode root) := by
  refine ⟨visitIn_self _, fun hrec => ?_, fun hrec => ?_, fun hrec _ _ hcaller => ?_⟩
  · exact ⟨usdc, List.mem_cons_self, (hca usdc List.mem_cons_self).executes hrec⟩
  · exact ⟨_, hrec, (hca _ (List.mem_cons_of_mem _ hrec)).executes rfl⟩
  · exact prov_of_targets A (visitIn_self _) hinv
      (fun w hw hwA hcw hadm _ => absurd hcw (P.noUpgraderRoot w hw hwA hadm)) hrec hcaller

theorem frm_root (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    UsdcFrmT S T root (rootNode root) :=
  frm_root_to P (allTargets P) hca hinv

/-- **Every visit of a root sees the property, and every frame start is admitted.** -/
theorem visits_at_root (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    ∀ v ∈ root.run.visits, UsdcInv S.impls S.admins (wordsOf usdc v.node.start.state.world) ∧
      (v.frameStart = true → UsdcFrmT S T root v.node) := by
  obtain ⟨rules, all⟩ := rules_at_root P hca hent
  exact visits_place rules all (P.memberCodes.size_ne usdc List.mem_cons_self) (rootNode root)
    (frm_root P hca hinv) (hca usdc List.mem_cons_self).entry hinv

/-- Record one further fact at every frame start. The induction uses only the
parent frame facts and the storage invariant on entry to each frame. -/
theorem visits_with (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    {H : Frame.Run.Node → Prop} (initial : H (rootNode root))
    (child : ∀ {F : Frame.Run.Node}, UsdcFrmT S T root F →
      UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world) →
      ∀ {n G : Frame.Run.Node}, n ∈ Frame.Run.spine F.run → childNode? n = some G →
      UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world) → H G) :
    ∀ F, VisitIn (rootNode root) F → H F := by
  obtain ⟨rules, all⟩ := rules_at_root P hca hent
  let Good := fun F => UsdcFrmT S T root F ∧ H F
  have stronger : PlaceRules usdc (UsdcInv S.impls S.admins) Good := by
    refine ⟨fun c h => rules.sstore c h.1, fun c h => rules.noDestruct c h.1, ?_⟩
    intro F i c h prior entry ok
    exact ⟨rules.descend c h.1 prior entry ok,
      child h.1 (spine_start_inv prior) c.node_mem rfl entry⟩
  have descend : DescendAll usdc (UsdcInv S.impls S.admins) Good := by
    intro F h prior n hn G edge
    have g := all F h.1 prior n hn G edge
    have start : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world) := by
      obtain ⟨u, hu, -, eq⟩ := g.1
      rw [← eq]
      exact (visits_at_root P hca hent hinv u hu).1
    exact ⟨g, child h.1 (prior F (Blanc.Lift.spine_self_mem F)) hn edge start⟩
  rintro _ ⟨u, hu, fresh, rfl⟩
  exact ((visits_place stronger descend (P.memberCodes.size_ne usdc List.mem_cons_self)
    (rootNode root) ⟨frm_root P hca hinv, initial⟩ (hca usdc List.mem_cons_self).entry hinv u hu).2 fresh).2

/-- Restrict the destinations of proxy upgrades without narrowing the initial implementation. -/
theorem visits_to {J : List Address} (A : Targets S T root J)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    ∀ F, VisitIn (rootNode root) F → UsdcFrmT { S with impls := J } T root F :=
  visits_with P hca hent hinv (frm_root_to P A hca hinv)
    (fun {_} frm start {_ _} hx edge inv => usdc_child_to P A hca hent frm start hx edge inv)

/-- **The members' guard at a root**, from the operand facts at its visits. -/
theorem guard_at_root (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    MemberGuarded (usdc :: S.members) S.codeOf root.run.visits := by
  have vp := visits_at_root P hca hent hinv
  refine memberGuarded_of_operands P.memberCodes hca hent fun u hu hs hentU hA _ => ?_
  obtain ⟨hinvU, hfrmU⟩ := vp u hu
  have frmU := hfrmU hs
  obtain ⟨-, hblk, -⟩ := visit_facts P.toUsdcSetupFacts hca hent frmU.1
  have hfork : UsdcForkScope u.node.start.context.block.fork := by rw [hblk]; exact P.fork
  intro x hx
  exact operandSafe_cons usdc (frame_operands P.toUsdcSetupFacts hentU hfork
    (runs_of_frm P.toUsdcSetupFacts frmU hA) hinvU x hx)

/-- **Every `SSTORE` into USDC's admin word among a root's visits writes one of the targets.** -/
theorem admin_stores (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) {F : Frame.Run.Node}
    (hF : VisitIn (rootNode root) F) {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run)
    (st : Blanc.Lift.IsSStoreNode x) (hrec : x.start.context.recipient = usdc)
    (hk : Blanc.Lift.SStoreKey x = usdcAdminSlot.toU256) :
    ∃ a ∈ T, Blanc.Lift.SStoreVal x = a.toU256 := by
  obtain ⟨u, hu, hs, rfl⟩ := hF
  obtain ⟨hinvU, hfrmU⟩ := visits_at_root P hca hent hinv u hu
  exact admin_store P hca hent (hfrmU hs) hinvU hx st hrec hk

end

end Root

/-! ## 7. The range's facts at the visits of a root -/

section

variable {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup} (P : UsdcPlaceInputs hist n0 k e S)
include P

/-- **What a visited frame inherits from its root**: entered fresh, the root's block, and the
members' codes where it starts. -/
theorem visit_facts {root : TopLevel.Execution}
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F) :
    F.start.Entered ∧ F.start.context.block = root.running.context.block ∧
      CodesHeld (usdc :: S.members) S.codeOf F.start.state.world.state :=
  Root.visit_facts P.facts hca hent hF

/-- **The operand facts of a frame running as USDC or a member**, given which code it runs and the
property where it starts. -/
theorem frame_operands {F : Frame.Run.Node} (hent : F.start.Entered)
    (hfork : UsdcForkScope F.start.context.block.fork)
    (hrun : ∃ c ∈ usdc :: S.members, F.start.context.code = S.codeOf c ∧
      (c = usdc → F.start.context.recipient = usdc))
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world)) :
    ∀ x ∈ Frame.Run.spine F.run, OperandSafe S.members x :=
  Root.frame_operands P.facts hent hfork hrun hinv

/-- The code clause of `UsdcFrm`, as `frame_operands` asks it, for a frame running as a member. -/
theorem runs_of_frm {root : TopLevel.Execution} {F : Frame.Run.Node} (frm : UsdcFrm S root F)
    (hA : F.start.context.recipient ∈ usdc :: S.members) :
    ∃ c ∈ usdc :: S.members, F.start.context.code = S.codeOf c ∧
      (c = usdc → F.start.context.recipient = usdc) :=
  Root.runs_of_frm P.facts frm hA

/-- **The admin path's provenance at a visited frame**: if the frame runs the proxy as USDC, not
statically, and its caller is the admin word where it starts, the call is allowed, given what the
route of the call says when the caller is an upgrader. -/
theorem prov_of_admin {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    {G : Frame.Run.Node} (hG : VisitIn (rootNode root) G)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world))
    (hup : ∀ w ∈ usdcWindows, w.upgrader ∈ S.admins → G.start.context.caller = w.upgrader →
      wordsOf usdc G.start.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 → w.new ∈ S.impls →
      AdminAllowed S.impls S.admins G.start.context)
    (hrec : G.start.context.recipient = usdc)
    (hcaller : G.start.context.caller.toU256 = admW G.start.context G.start.state.world &&& mask160) :
    AdminAllowed S.impls S.admins G.start.context :=
  Root.prov_of_admin (P.atRoot hroot) hG hinv hup hrec hcaller

/-- An upgrader's conduct at a call into USDC gives an allowed call. -/
theorem allowed_of_conduct {w : UsdcWindow} {ctx : CallContext} {s : Storage}
    (h2 : s.get (2 : Nat).toU256 = w.new.toU256) (h3 : s.get (3 : Nat).toU256 = usdcAdmin.toU256)
    (hnew : w.new ∈ S.impls)
    (hc : (selW ctx = selUpgradeTo ∧ argW ctx = s.get (2 : Nat).toU256 &&& mask160) ∨
      (selW ctx = selChangeAdmin ∧ argW ctx = s.get (3 : Nat).toU256 &&& mask160) ∨
      (selW ctx ≠ selUpgradeTo ∧ selW ctx ≠ selUpgradeToAndCall ∧ selW ctx ≠ selChangeAdmin)) :
    AdminAllowed S.impls S.admins ctx :=
  Root.allowed_of_conduct P.adminIn h2 h3 hnew hc


/-- A frame's hash premise, from the history's. -/
theorem apart_of_visit {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F) (hrec : F.start.context.recipient = usdc)
    {I : UsdcVersion} (hcode : F.start.context.code = S.codes.code I) :
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] :=
  Root.apart_of_visit (P.atRoot hroot) hF hrec hcode

/-- The property where a root is entered, from its checkpoint. -/
theorem running_inv {root : TopLevel.Execution} (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    {Q : (U256 → U256) → Prop} (h : Q (wordsOf usdc root.frame.checkpoint.world)) :
    Q (wordsOf usdc root.running.state.world) :=
  Root.running_inv P.facts hca h

end

/-! ## 8. The place rules for USDC -/

section

variable {hist : History} {n0 k e : Nat} {S : UsdcPlaceSetup} (P : UsdcPlaceInputs hist n0 k e S)
include P

/-- **An `SSTORE` into USDC keeps the property.** -/
theorem usdc_sstore {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : UsdcFrm S root F)
    (upTo : SpineUpTo (fun w => UsdcInv S.impls S.admins (wordsOf usdc w)) F i)
    (hrec : c.r.context.recipient = usdc) (st : Blanc.Lift.IsSStoreNode (nextNode c)) :
    UsdcInv S.impls S.admins (Function.update (wordsOf usdc c.r.state.world)
      (Blanc.Lift.SStoreKey (nextNode c)) (Blanc.Lift.SStoreVal (nextNode c))) :=
  Root.usdc_sstore (P.atRoot hroot) hca hent c frm upTo hrec st

/-- **No frame running as USDC self-destructs.** -/
theorem usdc_noDestruct {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i) (frm : UsdcFrm S root F)
    (upTo : SpineUpTo (fun w => UsdcInv S.impls S.admins (wordsOf usdc w)) F i)
    (hrec : c.r.context.recipient = usdc) : c.r.getOp ≠ some (.halt .selfdestruct) :=
  Root.usdc_noDestruct (P.atRoot hroot) hca hent c frm upTo hrec

/-- **Every child of a spine node of an admitted frame is admitted**, rolled back or not. -/
theorem usdc_child {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    {F : Frame.Run.Node} (frm : UsdcFrm S root F)
    (startInv : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world))
    {n G : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run) (hG : childNode? n = some G)
    (childInv : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world)) : UsdcFrm S root G :=
  Root.usdc_child (P.atRoot hroot) hca hent frm startInv hn hG childInv

/-- **The place rules for USDC at a root**, and the frame predicate passes to every child. -/
theorem rules_at_root {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered) :
    PlaceRules usdc (UsdcInv S.impls S.admins) (UsdcFrm S root) ∧
      DescendAll usdc (UsdcInv S.impls S.admins) (UsdcFrm S root) :=
  Root.rules_at_root (P.atRoot hroot) hca hent

/-- **The root's own frame is admitted.** -/
theorem frm_root {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    UsdcFrm S root (rootNode root) :=
  Root.frm_root (P.atRoot hroot) hca hinv

/-- **Every visit of a root sees the property, and every frame start is admitted.** -/
theorem visits_at_root {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    ∀ v ∈ root.run.visits, UsdcInv S.impls S.admins (wordsOf usdc v.node.start.state.world) ∧
      (v.frameStart = true → UsdcFrm S root v.node) :=
  Root.visits_at_root (P.atRoot hroot) hca hent hinv

/-- **The members' guard at a root**, from the operand facts at its visits. -/
theorem guard_at_root {root : TopLevel.Execution} (hroot : RootsIn hist k e root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    MemberGuarded (usdc :: S.members) S.codeOf root.run.visits :=
  Root.guard_at_root (P.atRoot hroot) hca hent hinv

end


/-! ## 9. The carry -/

/-- **USDC's proxy slots and well-formedness at every point of blocks `k` to `e`.** From the
members' codes and the property at the seed (the end of block `k - 1`, or the history's start):
at the end of every block from `k` to `e`, at each of their roots' checkpoints, and at every visit
of each root (rolled-back frames included), the implementation slot holds one of `impls`, the
admin slot one of `admins`, and USDC is well-formed; every frame running as USDC there runs
the proxy's code or a member's; and USDC and the members hold their codes at those block ends. -/
theorem usdc_place_points_of_roots (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (k e : Nat)
    (S : UsdcPlaceSetup) (setup : UsdcSetupFacts S)
    (inputs : ∀ root, RootsIn hist k e root → UsdcRootInputs S S.admins root)
    (h0 : k = 0 → CodesHeld (usdc :: S.members) S.codeOf hist.start.state ∧
      WordsHold (UsdcInv S.impls S.admins) (hist.start.state.get usdc).storage)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld (usdc :: S.members) S.codeOf r.post.state ∧
        WordsHold (UsdcInv S.impls S.admins) (r.post.state.get usdc).storage) :
    ∀ i r, hist.runs[i]? = some r → k ≤ i → i ≤ e →
      CodesHeld (usdc :: S.members) S.codeOf r.post.state ∧
      WordsHold (UsdcInv S.impls S.admins) (r.post.state.get usdc).storage ∧
      ∀ root ∈ r.body.executions,
        UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world) ∧
        ∀ v ∈ root.run.visits, UsdcInv S.impls S.admins (wordsOf usdc v.node.start.state.world) ∧
          (v.frameStart = true → v.node.start.context.recipient = usdc →
            RunsMemberCode (usdc :: S.members) S.codeOf v.node.start.context) := by
  have main := history_place_carry_range hist hcov setup.memberCodes List.mem_cons_self k e (fun root => UsdcFrmT S S.admins root)
    (fun i r hr hk he root hrt hca hinv =>
      have hroot : RootsIn hist k e root := ⟨i, r, hr, hk, he, hrt⟩
      have hent := (r.executions_run_entered root hrt).2
      have P := inputs root hroot
      have hinv0 := Root.running_inv setup hca hinv
      ⟨Root.guard_at_root P hca hent hinv0, (Root.rules_at_root P hca hent).1,
        Root.frm_root P hca hinv0⟩)
    h0 hs
  intro i r hr hk he
  obtain ⟨hcodes, hpost, hroots⟩ := main i r hr hk he
  refine ⟨hcodes, hpost, fun root hrt => ?_⟩
  obtain ⟨hca, hinv, -⟩ := hroots root hrt
  have hroot : RootsIn hist k e root := ⟨i, r, hr, hk, he, hrt⟩
  have vp := Root.visits_at_root (inputs root hroot) hca
    (r.executions_run_entered root hrt).2 (Root.running_inv setup hca hinv)
  exact ⟨hinv, fun v hv => ⟨(vp v hv).1, fun hs' hrec => ((vp v hv).2 hs').2.1 hrec⟩⟩
/-- The USDC point carry using uniform inputs for the whole range. -/
theorem usdc_place_points (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 k e : Nat)
    (S : UsdcPlaceSetup) (P : UsdcPlaceInputs hist n0 k e S)
    (h0 : k = 0 → CodesHeld (usdc :: S.members) S.codeOf hist.start.state ∧
      WordsHold (UsdcInv S.impls S.admins) (hist.start.state.get usdc).storage)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld (usdc :: S.members) S.codeOf r.post.state ∧
        WordsHold (UsdcInv S.impls S.admins) (r.post.state.get usdc).storage) :
    ∀ i r, hist.runs[i]? = some r → k ≤ i → i ≤ e →
      CodesHeld (usdc :: S.members) S.codeOf r.post.state ∧
      WordsHold (UsdcInv S.impls S.admins) (r.post.state.get usdc).storage ∧
      ∀ root ∈ r.body.executions,
        UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world) ∧
        ∀ v ∈ root.run.visits, UsdcInv S.impls S.admins (wordsOf usdc v.node.start.state.world) ∧
          (v.frameStart = true → v.node.start.context.recipient = usdc →
            RunsMemberCode (usdc :: S.members) S.codeOf v.node.start.context) :=
  usdc_place_points_of_roots hist hcov k e S P.facts (fun _ => P.atRoot) h0 hs

end Blanc.V4.Usdc.PlacePoints

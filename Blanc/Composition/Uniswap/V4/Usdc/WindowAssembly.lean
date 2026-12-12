import Blanc.Composition.Uniswap.V4.Usdc.PlacePoints
import Blanc.Composition.Uniswap.V4.Usdc.Seed
import Blanc.Composition.Uniswap.V4.Usdc.ProxyCarry
import Blanc.Chain.RootSender

/-! # USDC's implementation track from `S*` to `F`: the window-indexed assembly

Goal `blanc-uniswap-line-v1`, the USDC point carry (part (iii)). `PlacePoints.usdc_place_points`
applied over seven stretches of blocks and glued at their edges:

* the gaps between the windows (from `S*`, between windows, up to `F`): the implementation slot is
  the one implementation of the gap, the admin `usdcAdmin`;
* each window, from its opening block to its closing block: the implementation slot is the old or
  the new implementation, the admin `usdcAdmin` or the window's upgrader.

Each stretch is seeded at the end of the block before it: by the reader premises at `S*`; at a
window's opening by the previous gap's carry, with the next implementation's code read there; after
a window's closing by the window's carry for well-formedness and the members' codes, and by the
edge reads for the two slots. The members (implementations, and the library from the window to
v2.2 on) only grow, so each stretch's members hold their codes where it is seeded.

The conclusion is `UsdcImplTrack` (the weakened window claim: strictly inside a window the
implementation is the old or the new one).

The upgraders' facts reach the carry only inside their window and only where the upgrader is the
admin (`PlacePoints.UpgraderHeld`, `PlacePoints.NoUpgraderRoots`); they are named here per window
(`UpgraderWindowFacts`).
-/

namespace Blanc.V4.Usdc.WindowAssembly

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.V4.Headline Blanc.V4.Usdc
  Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.PlacePoints

/-! ## 1. The code map, the windows by name, the inputs -/

/-- The code map of the carry: the proxy's at `usdc`, `codeOf` elsewhere. -/
def codeMap (codeOf : Address → ByteArray) (a : Address) : ByteArray :=
  if a = usdc then proxyCode else codeOf a

/-- A stretch's setup. -/
def setupOf (codes : UsdcCodes) (codeOf : Address → ByteArray) (upgraderCode : UsdcWindow → ByteArray)
    (members impls admins : List Address) : UsdcPlaceSetup :=
  ⟨codes, members, codeMap codeOf, impls, admins, upgraderCode⟩

/-- The window to v2. -/
def win1 : UsdcWindow := ⟨10743406, 10743414, 0xed24bd79a3f2ba4325e9c553164e299c65e272fc, usdcImplV1, usdcImplV2⟩

/-- The window to v2.1. -/
def win2 : UsdcWindow := ⟨12317806, 12317814, 0xd13689e8da0ed95b55100e27b7dbc95c03b5259b, usdcImplV2, usdcImplV21⟩

/-- The window to v2.2. -/
def win3 : UsdcWindow := ⟨18963710, 18963716, 0x9999fa87f5a1d1c64e7c709838b92006ab0cc1ad, usdcImplV21, usdcImpl⟩

theorem usdcWindows_eq : usdcWindows = [win1, win2, win3] := rfl

theorem win1_mem : win1 ∈ usdcWindows := by rw [usdcWindows_eq]; exact List.mem_cons_self
theorem win2_mem : win2 ∈ usdcWindows := by
  rw [usdcWindows_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
theorem win3_mem : win3 ∈ usdcWindows := by
  rw [usdcWindows_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The interface and history facts the assembly takes**, besides `UsdcWindowPremises`: the seed
at `S*` (`UsdcSeedAt`, for well-formedness), the codes `codeOf` names as the implementation side's
`codes`, their byte facts, the forks of the range, the hash premise over the range, and the
implementation side's (D), (E′), (E″) and (L). -/
structure UsdcAssemblyInputs (hist : History) (n0 : Nat) (codeOf : Address → ByteArray)
    (codes : UsdcCodes) : Prop where
  seed : UsdcSeedAt hist (proxyFrom - n0)
  codesOf : codeOf usdcImplV1 = codes.v1 ∧ codeOf usdcImplV2 = codes.v2 ∧
    codeOf usdcImplV21 = codes.v21 ∧ codeOf usdcImpl = codes.v22 ∧ codeOf usdcSignatureChecker = codes.lib
  libAddr : codes.libAddr = usdcSignatureChecker
  /-- The implementations' and the library's codes are nonempty and no designators (byte rows). -/
  memberCodes : MemberCodes usdcRunsAs codeOf
  /-- None of them is the proxy's code (byte rows). -/
  proxyApart : ∀ a ∈ usdcRunsAs, codeOf a ≠ proxyCode
  /-- The blocks after `S*` up to `F` run under USDC's forks. -/
  forks : ∀ j r, hist.runs[j]? = some r → proxyFrom < n0 + j → n0 + j ≤ proxyTo →
    ∀ root ∈ r.body.executions, UsdcForkScope root.running.context.block.fork
  /-- The hash premise of USDC's implementation frames, over the blocks after `S*` up to `F`. -/
  hashedApart : UsdcHashedApart hist codes (proxyFrom + 1 - n0) (proxyTo - n0)
  delegatesOnly : ∀ I, UsdcDelegatesOnly codes I
  libPersists : LibraryPersists codes
  slotsUntouched : ∀ I, UsdcSlotsUntouched codes I
  storesKeep : ∀ I, UsdcStoresKeepWellFormed codes I

/-- **The upgrader holds its code wherever a root of blocks `k` to `e` is entered with it as the
admin.** -/
def UpgraderCodedAsAdmin (hist : History) (k e : Nat) (w : UsdcWindow) (code : ByteArray) : Prop :=
  ∀ root, RootsIn hist k e root →
    wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = w.upgrader.toU256 →
    root.running.state.world.state.getCode w.upgrader = code

/-- **The upgraders' facts, per window**: inside its window, where it is the admin, the upgrader
runs its code with slots 2 and 3 as read when it calls USDC (`UpgraderHeld`), and it holds its
code, longer than a delegation designator, where a root is entered (`UpgraderCodedAsAdmin`), so
Jaune's sender check rejects any transaction it would send (`noUpgraderRoots_of_coded`). -/
structure UpgraderWindowFacts (hist : History) (n0 : Nat) (upgraderCode : UsdcWindow → ByteArray) :
    Prop where
  held : ∀ w ∈ usdcWindows,
    UpgraderHeld hist (w.opens - n0) (w.closes - n0) upgraderCode [usdcAdmin, w.upgrader]
  coded : ∀ w ∈ usdcWindows, UpgraderCodedAsAdmin hist (w.opens - n0) (w.closes - n0) w (upgraderCode w)
  /-- The upgraders' runtimes are longer than a designator (byte rows). -/
  codeLong : ∀ w ∈ usdcWindows, 23 < (upgraderCode w).size

/-! ## 2. Small facts -/

theorem usdc_not_runsAs : usdc ∉ usdcRunsAs := by decide +kernel

theorem upgrader_ne_admin : ∀ w ∈ usdcWindows, w.upgrader ≠ usdcAdmin := by decide +kernel

theorem codeMap_usdc (codeOf : Address → ByteArray) : codeMap codeOf usdc = proxyCode := ite_eq_left rfl

theorem codeMap_of {codeOf : Address → ByteArray} {a : Address} (h : a ∈ usdcRunsAs) :
    codeMap codeOf a = codeOf a :=
  ite_eq_right fun (he : a = usdc) => usdc_not_runsAs (he ▸ h)

theorem wfWords_of_wf {s : State} (h : UsdcFrameWellFormed (stateWorld s)) :
    WFWords (fun k => (s.get usdc).storage.get k) := h

theorem rootsIn_mono {hist : History} {k e K E : Nat} (hk : K ≤ k) (he : e ≤ E)
    {root : TopLevel.Execution} (h : RootsIn hist k e root) : RootsIn hist K E root := by
  obtain ⟨j, r, hr, h1, h2, hm⟩ := h
  exact ⟨j, r, hr, by omega, by omega, hm⟩

theorem usdcInv_mono {impls admins impls' admins' : List Address} (hi : ∀ v ∈ impls, v ∈ impls')
    (ha : ∀ a ∈ admins, a ∈ admins') {wd : U256 → U256} (h : UsdcInv impls admins wd) :
    UsdcInv impls' admins' wd := by
  obtain ⟨⟨v, hv, h1⟩, ⟨a, haa, h2⟩, h3⟩ := h
  exact ⟨⟨v, hi v hv, h1⟩, ⟨a, ha a haa, h2⟩, h3⟩

theorem code_at {hist : History} {j : Nat} {a : Address} {c : ByteArray} (h : CodeAtBlockEnd hist j a c) :
    ∀ r, hist.runs[j]? = some r → r.post.state.getCode a = c := by
  obtain ⟨hj, hc⟩ := h
  intro r hr
  rw [List.getElem?_eq_getElem hj] at hr
  obtain rfl := Option.some.inj hr
  exact hc

theorem slot_at {hist : History} {j : Nat} {a : Address} {slot : Nat} {v : Address}
    (h : SlotAtBlockEnd hist j a slot v) :
    ∀ r, hist.runs[j]? = some r → (r.post.state.get a).storage.get slot.toU256 = v.toU256 := by
  obtain ⟨hj, hc⟩ := h
  intro r hr
  rw [List.getElem?_eq_getElem hj] at hr
  obtain rfl := Option.some.inj hr
  exact hc

theorem slot_of_words {hist : History} {j : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    {v : Address} (h : (r.post.state.get usdc).storage.get usdcImplSlot.toU256 = v.toU256) :
    SlotAtBlockEnd hist j usdc usdcImplSlot v := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  exact ⟨hj, h⟩

theorem one_impl {v : Address} {admins : List Address} {s : Storage}
    (h : WordsHold (UsdcInv [v] admins) s) : s.get usdcImplSlot.toU256 = v.toU256 := by
  obtain ⟨⟨v', hv', heq⟩, -, -⟩ := h
  rw [List.mem_singleton.mp hv'] at heq
  exact heq

theorem two_impl {v v' : Address} {admins : List Address} {s : Storage}
    (h : WordsHold (UsdcInv [v, v'] admins) s) :
    s.get usdcImplSlot.toU256 = v.toU256 ∨ s.get usdcImplSlot.toU256 = v'.toU256 := by
  obtain ⟨⟨x, hx, heq⟩, -, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl heq
  · exact .inr heq

theorem upgraderHeld_none (hist : History) (k e : Nat) (uc : UsdcWindow → ByteArray) :
    UpgraderHeld hist k e uc [usdcAdmin] := by
  intro _ _ _ _ _ w hw hwA
  exact absurd (List.mem_singleton.mp hwA) (upgrader_ne_admin w hw)

theorem noUpgraderRoots_none (hist : History) (k e : Nat) : NoUpgraderRoots hist k e [usdcAdmin] := by
  intro _ _ w hw hwA
  exact absurd (List.mem_singleton.mp hwA) (upgrader_ne_admin w hw)

theorem implFor_1 {n : Nat} (h : n < 10743414) : implFor n = usdcImplV1 := ite_eq_left h

theorem implFor_2 {n : Nat} (h1 : 10743414 ≤ n) (h2 : n < 12317814) : implFor n = usdcImplV2 := by
  unfold implFor
  rw [ite_eq_right (by omega), ite_eq_left h2]

theorem implFor_3 {n : Nat} (h1 : 12317814 ≤ n) (h2 : n < 18963716) : implFor n = usdcImplV21 := by
  unfold implFor
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem implFor_4 {n : Nat} (h1 : 18963716 ≤ n) : implFor n = usdcImpl := by
  unfold implFor
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A member code of a stretch is the proxy's or one of `usdcRunsAs`'s. -/
theorem runs_conv {codeOf : Address → ByteArray} {members : List Address}
    (hsub : ∀ m ∈ members, m ∈ usdcRunsAs) {ctx : CallContext}
    (h : RunsMemberCode (usdc :: members) (codeMap codeOf) ctx) :
    ctx.code = proxyCode ∨ ∃ a ∈ usdcRunsAs, ctx.code = codeOf a := by
  obtain ⟨c, hc, hcode⟩ := h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inl (hcode.trans (codeMap_usdc codeOf))
  · exact .inr ⟨c, hsub c hc, hcode.trans (codeMap_of (hsub c hc))⟩

theorem system_ne_upgrader : ∀ w ∈ usdcWindows, systemAddress ≠ w.upgrader := by decide +kernel

/-- **No upgrader sends a root while it is the admin**: where a root of the window is entered with
the upgrader as the admin, the upgrader holds its code, longer than a designator, and Jaune admits
no transaction from a sender holding such code (`Chain.root_caller_ne_of_code`). -/
theorem noUpgraderRoots_of_coded {hist : History} (hcov : hist.ForksSatisfy HistoryFork) {k e : Nat}
    {w : UsdcWindow} (hw : w ∈ usdcWindows) {code : ByteArray} (hsize : 23 < code.size)
    (h : UpgraderCodedAsAdmin hist k e w code) : NoUpgraderRoots hist k e [usdcAdmin, w.upgrader] := by
  intro root hroot w' hw' hwA hadm
  have hu : w'.upgrader = w.upgrader := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwA
    exact hwA.resolve_left (upgrader_ne_admin w' hw')
  rw [hu] at hadm ⊢
  obtain ⟨j, r, hr, hk, hje, hrt⟩ := hroot
  exact root_caller_ne_of_code r (hcov r (List.mem_of_getElem? hr)) hrt (system_ne_upgrader w hw)
    (by rw [h root ⟨j, r, hr, hk, hje, hrt⟩ hadm]; exact hsize)

/-! ## 3. One stretch -/

section

variable {hist : History} {n0 : Nat} {codeOf : Address → ByteArray}
  {upgraderCode : UsdcWindow → ByteArray} {codes : UsdcCodes}

/-- The USDC member and implementation facts shared by every root of a stretch. -/
theorem setup_facts (I : UsdcAssemblyInputs hist n0 codeOf codes) {members impls admins : List Address}
    (hmem : ∀ m ∈ members, m ∈ usdcRunsAs)
    (hlib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (himpls : ∀ v ∈ impls, v ∈ members) :
    UsdcSetupFacts (setupOf codes codeOf upgraderCode members impls admins) := by
  obtain ⟨c1, c2, c21, c22, cl⟩ := I.codesOf
  refine
    { memberCodes := ⟨fun c hc => ?_, fun c hc => ?_⟩
      proxyOf := codeMap_usdc codeOf
      usdcOutside := fun h => usdc_not_runsAs (hmem _ h)
      memberKinds := fun m hm => ?_
      proxyApart := fun m hm => by
        change codeMap codeOf m ≠ proxyCode
        rw [codeMap_of (hmem m hm)]
        exact I.proxyApart m (hmem m hm)
      implsMembers := himpls
      delegatesOnly := I.delegatesOnly
      libPersists := I.libPersists
      slotsUntouched := I.slotsUntouched
      storesKeep := I.storesKeep }
  · change (codeMap codeOf c).size ≠ 0
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [codeMap_usdc]; exact ProxyCarry.code_size_ne
    · rw [codeMap_of (hmem c hc)]; exact I.memberCodes.size_ne c (hmem c hc)
  · change ¬ isValidDelegation (codeMap codeOf c)
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [codeMap_usdc]; exact ProxyCarry.code_not_designator
    · rw [codeMap_of (hmem c hc)]; exact I.memberCodes.not_designator c (hmem c hc)
  · have hr := hmem m hm
    change (∃ J, codeMap codeOf m = codes.code J ∧
      (J = .v22 → codes.libAddr ∈ members ∧ codeMap codeOf codes.libAddr = codes.lib)) ∨
      codeMap codeOf m = codes.lib
    rw [codeMap_of hr]
    simp only [usdcRunsAs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨.v1, c1, fun h => by cases h⟩
    · exact .inl ⟨.v2, c2, fun h => by cases h⟩
    · exact .inl ⟨.v21, c21, fun h => by cases h⟩
    · refine .inl ⟨.v22, c22, fun _ => ⟨?_, ?_⟩⟩
      · rw [I.libAddr]; exact hlib hm
      · rw [I.libAddr, codeMap_of (by decide +kernel)]; exact cl
    · exact .inr cl

/-- **The carry's inputs for the stretch of blocks `a` to `b`**, from the window premises and the
assembly's inputs, given the stretch's lists and the upgraders' facts for it. -/
theorem place_inputs (W : UsdcWindowPremises hist n0 codeOf upgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) {a b : Nat} {members impls admins : List Address}
    (hra : proxyFrom < a) (hab : a ≤ b) (hrb : b ≤ proxyTo)
    (hmem : ∀ m ∈ members, m ∈ usdcRunsAs)
    (hlib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (himpls : ∀ v ∈ impls, v ∈ members) (hadmIn : usdcAdmin ∈ admins)
    (hadmK : ∀ x ∈ admins, x = usdcAdmin ∨ ∃ w ∈ usdcWindows, x = w.upgrader ∧ w.new ∈ impls)
    (htargets : ∀ w ∈ usdcWindows, a ≤ w.opens → w.opens ≤ b → w.upgrader ∈ admins)
    (hheld : UpgraderHeld hist (a - n0) (b - n0) upgraderCode admins)
    (hroots : NoUpgraderRoots hist (a - n0) (b - n0) admins) :
    UsdcPlaceInputs hist n0 (a - n0) (b - n0) (setupOf codes codeOf upgraderCode members impls admins) := by
  have hn0 : n0 ≤ proxyFrom := W.covers.1
  have G := setup_facts (upgraderCode := upgraderCode) (admins := admins) I hmem hlib himpls
  exact
    { memberCodes := G.memberCodes
      proxyOf := G.proxyOf
      usdcOutside := G.usdcOutside
      memberKinds := G.memberKinds
      proxyApart := G.proxyApart
      implsMembers := G.implsMembers
      adminIn := hadmIn
      adminKinds := hadmK
      adminTargets := fun w hw h1 h2 => htargets w hw (by omega) (by omega)
      range := ⟨by omega, by omega⟩
      adminSends := W.adminSends
      forks := fun root hroot => by
        obtain ⟨j, r, hr, hk, he, hm⟩ := hroot
        exact I.forks j r hr (by omega) (by omega) root hm
      hashedApart := fun root hroot => I.hashedApart root (rootsIn_mono (by omega) (by omega) hroot)
      upgraderHeld := hheld
      upgraders := W.upgraders
      noUpgraderRoots := hroots
      delegatesOnly := G.delegatesOnly
      libPersists := G.libPersists
      slotsUntouched := G.slotsUntouched
      storesKeep := G.storesKeep }

/-- What a stretch gives at a block end of it. -/
abbrev StretchAt (hist : History) (codeOf : Address → ByteArray) (members impls admins : List Address)
    (r : Block.Run hist.cfg) : Prop :=
  CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
    WordsHold (UsdcInv impls admins) (r.post.state.get usdc).storage ∧
    ∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
      u.node.start.context.recipient = usdc →
        u.node.start.context.code = proxyCode ∨ ∃ a ∈ usdcRunsAs, u.node.start.context.code = codeOf a

/-- In a stretch that admits V2.2, any active upgrader installs V2.2. -/
abbrev FinalTargets (impls admins : List Address) : Prop :=
  usdcImpl ∈ impls → ∀ w ∈ usdcWindows, w.upgrader ∈ admins → w.new = usdcImpl

/-- Code at entry to the block and the storage invariant at its checkpoints.
The setup and the endpoints of the stretch may vary from block to block. -/
def BlockFacts (hist : History) (n0 : Nat) (codes : UsdcCodes) (map : Address → ByteArray)
    (r : Block.Run hist.cfg) : Prop :=
  ∃ k e S, UsdcPlaceInputs hist n0 k e S ∧ S.codes = codes ∧ S.codeOf = map ∧
    (∀ v ∈ S.impls, v ∈ usdcRunsAs) ∧ FinalTargets S.impls S.admins ∧
    CodesHeld (usdc :: S.members) S.codeOf r.parent.state ∧
    ∀ root ∈ r.body.executions, RootsIn hist k e root ∧
      UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world)

/-- **One stretch**: from the seed at the end of block `a - 1`, at the end of every block from `a`
to `b` the members hold their codes and the property holds, and every frame running as USDC in
those blocks runs the proxy's code or a member's. -/
theorem stretch (hcov : hist.ForksSatisfy HistoryFork) {a b : Nat} {S : UsdcPlaceSetup}
    (P : UsdcPlaceInputs hist n0 (a - n0) (b - n0) S) (hn0 : n0 < a)
    (members : ∀ v ∈ S.impls, v ∈ usdcRunsAs) (final : FinalTargets S.impls S.admins)
    (seed : ∀ r, hist.runs[a - 1 - n0]? = some r → CodesHeld (usdc :: S.members) S.codeOf r.post.state ∧
      WordsHold (UsdcInv S.impls S.admins) (r.post.state.get usdc).storage) :
    ∀ n, a ≤ n → n ≤ b → ∀ r, hist.runs[n - n0]? = some r →
      CodesHeld (usdc :: S.members) S.codeOf r.post.state ∧
      WordsHold (UsdcInv S.impls S.admins) (r.post.state.get usdc).storage ∧
      (∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
        u.node.start.context.recipient = usdc →
          RunsMemberCode (usdc :: S.members) S.codeOf u.node.start.context) ∧
      BlockFacts hist n0 S.codes S.codeOf r := by
  have main := usdc_place_points hist hcov n0 (a - n0) (b - n0) S P (fun h => absurd h (by omega))
    (fun i r hr hi => by
      have : i = a - 1 - n0 := by omega
      subst this
      exact seed r hr)
  intro n han hnb r hr
  obtain ⟨hc, hw, hroots⟩ := main (n - n0) r hr (by omega) (by omega)
  refine ⟨hc, hw, (fun root hrt u hu hs hrec => ((hroots root hrt).2 u hu).2 hs hrec),
    _, _, S, P, rfl, rfl, members, final, ?_, fun root hrt => ⟨⟨n - n0, r, hr, by omega, by omega, hrt⟩,
      (hroots root hrt).1⟩⟩
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  have prev : n - 1 - n0 + 1 = n - n0 := by omega
  have eq := CallView.consecutive_block_boundary hist.isHistory (n - 1 - n0) (by omega)
  simp only [prev] at eq
  rw [← eq]
  have previous := List.getElem?_eq_getElem (show n - 1 - n0 < hist.runs.length by omega)
  by_cases first : n = a
  · subst n
    exact (seed _ previous).1
  exact (main _ _ previous (by omega) (by omega)).1

/-- The two together, for a setup built by `setupOf`. -/
theorem stretch_of (W : UsdcWindowPremises hist n0 codeOf upgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork)
    {a b : Nat} {members impls admins : List Address}
    (hra : proxyFrom < a) (hab : a ≤ b) (hrb : b ≤ proxyTo)
    (hmem : ∀ m ∈ members, m ∈ usdcRunsAs)
    (hlib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (himpls : ∀ v ∈ impls, v ∈ members) (hadmIn : usdcAdmin ∈ admins)
    (hadmK : ∀ x ∈ admins, x = usdcAdmin ∨ ∃ w ∈ usdcWindows, x = w.upgrader ∧ w.new ∈ impls)
    (htargets : ∀ w ∈ usdcWindows, a ≤ w.opens → w.opens ≤ b → w.upgrader ∈ admins)
    (hheld : UpgraderHeld hist (a - n0) (b - n0) upgraderCode admins)
    (hroots : NoUpgraderRoots hist (a - n0) (b - n0) admins)
    (final : FinalTargets impls admins)
    (seed : ∀ r, hist.runs[a - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv impls admins) (r.post.state.get usdc).storage) :
    ∀ n, a ≤ n → n ≤ b → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members impls admins r ∧ BlockFacts hist n0 codes (codeMap codeOf) r := by
  have hn0 : n0 < a := by have := W.covers.1; omega
  have h := stretch (S := setupOf codes codeOf upgraderCode members impls admins) hcov
    (place_inputs W I hra hab hrb hmem hlib himpls hadmIn hadmK htargets hheld hroots) hn0
    (fun v hv => hmem v (himpls v hv)) final seed
  intro n han hnb r hr
  obtain ⟨hc, hw, hf, facts⟩ := h n han hnb r hr
  exact ⟨⟨hc, hw, fun root hrt u hu hs hrec => runs_conv hmem (hf root hrt u hu hs hrec)⟩, facts⟩

end

/-! ## 4. The assembly -/

/-- The members of each stretch: they only grow. -/
abbrev mem1 : List Address := [usdcImplV1]
abbrev mem2 : List Address := [usdcImplV1, usdcImplV2]
abbrev mem3 : List Address := [usdcImplV1, usdcImplV2, usdcImplV21]

/-- A gap's seed after a window: the members' codes and well-formedness from the window's carry,
the two slots from the closing edge. -/
theorem gap_seed {hist : History} {w : UsdcWindow} {codeOf : Address → ByteArray} {members impls : List Address}
    {r : Block.Run hist.cfg} (h : StretchAt hist codeOf members impls [usdcAdmin, w.upgrader] r)
    {v : Address} (himpl : (r.post.state.get usdc).storage.get usdcImplSlot.toU256 = v.toU256)
    (hadm : (r.post.state.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256) :
    CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [v] [usdcAdmin]) (r.post.state.get usdc).storage :=
  ⟨h.1, ⟨v, List.mem_singleton_self _, himpl⟩, ⟨usdcAdmin, List.mem_singleton_self _, hadm⟩, h.2.1.2.2⟩

/-- A window's seed: the previous gap's carry, and the new members' codes. -/
theorem window_seed {hist : History} {codeOf : Address → ByteArray} {old new : Address}
    {members members' : List Address} {r : Block.Run hist.cfg}
    (h : StretchAt hist codeOf members [old] [usdcAdmin] r)
    (hnew : ∀ b ∈ members', b ∈ members ∨ r.post.state.getCode b = codeOf b)
    (hrun : ∀ b ∈ members', b ∈ usdcRunsAs) (upgrader : Address) :
    CodesHeld (usdc :: members') (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [old, new] [usdcAdmin, upgrader]) (r.post.state.get usdc).storage := by
  refine ⟨fun b hb => ?_, usdcInv_mono (fun v hv => by
    rw [List.mem_singleton.mp hv]; exact List.mem_cons_self)
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.mem_cons_self) h.2.1⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h.1 _ List.mem_cons_self
  · rcases hnew b hb with hb' | hc
    · exact h.1 _ (List.mem_cons_of_mem _ hb')
    · rw [codeMap_of (hrun b hb)]; exact hc

/-- A window's seed retains the preceding gap's home admin word alongside the setup for the
two implementations. -/
theorem window_seed_with_home {hist : History} {codeOf : Address → ByteArray} {old new : Address}
    {members members' : List Address} {r : Block.Run hist.cfg}
    (h : StretchAt hist codeOf members [old] [usdcAdmin] r)
    (hnew : ∀ b ∈ members', b ∈ members ∨ r.post.state.getCode b = codeOf b)
    (hrun : ∀ b ∈ members', b ∈ usdcRunsAs) (upgrader : Address) :
    CodesHeld (usdc :: members') (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [old, new] [usdcAdmin, upgrader]) (r.post.state.get usdc).storage ∧
      (r.post.state.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
  obtain ⟨codes, inv⟩ := window_seed h hnew hrun upgrader
  obtain ⟨a, ha, eq⟩ := h.2.1.2.1
  exact ⟨codes, inv, (List.mem_singleton.mp ha) ▸ eq⟩

/-- A window proof given the seed from the preceding gap. The proof can establish a property of
the window together with the storage and runtime facts at each block. -/
def SeededWindow (hist : History) (n0 : Nat) (codeOf : Address → ByteArray) (P : UsdcWindow → Prop) : Prop :=
  ∀ w ∈ usdcWindows, ∀ members, (∀ m ∈ members, m ∈ usdcRunsAs) →
    (usdcImpl ∈ members → usdcSignatureChecker ∈ members) → (∀ t ∈ [w.old, w.new], t ∈ members) →
    (∀ r, hist.runs[w.opens - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [w.old, w.new] [usdcAdmin, w.upgrader]) (r.post.state.get usdc).storage ∧
      (r.post.state.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256) →
    P w ∧ ∀ n, w.opens ≤ n → n ≤ w.closes → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members [w.old, w.new] [usdcAdmin, w.upgrader] r

/-- Also retain a property of each block, such as its checkpoint facts. -/
private def SeededBlocks (hist : History) (n0 : Nat) (codeOf : Address → ByteArray) (P : UsdcWindow → Prop)
    (Q : Block.Run hist.cfg → Prop) : Prop :=
  ∀ w ∈ usdcWindows, ∀ members, (∀ m ∈ members, m ∈ usdcRunsAs) →
    (usdcImpl ∈ members → usdcSignatureChecker ∈ members) → (∀ t ∈ [w.old, w.new], t ∈ members) →
    (∀ r, hist.runs[w.opens - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [w.old, w.new] [usdcAdmin, w.upgrader]) (r.post.state.get usdc).storage ∧
      (r.post.state.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256) →
    P w ∧ ∀ n, w.opens ≤ n → n ≤ w.closes → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members [w.old, w.new] [usdcAdmin, w.upgrader] r ∧ Q r

/-- The four gaps have no admin-sent frame into USDC. The proof is scoped to the blocks it
inspects, so it can use the opening schedule before any window has been carried. -/
def GapNoAdminSends (hist : History) (n0 : Nat) : Prop :=
  ∀ a b, proxyFrom < a → b ≤ proxyTo →
    (∀ w ∈ usdcWindows, a ≤ w.opens → w.opens ≤ b → False) →
    ∀ j r, hist.runs[j]? = some r → a - n0 ≤ j → j ≤ b - n0 → ∀ root ∈ r.body.executions,
      ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
      u.node.start.context.caller ≠ usdcAdmin

section

variable {hist : History} {n0 : Nat} {codeOf : Address → ByteArray}
  {upgraderCode : UsdcWindow → ByteArray} {codes : UsdcCodes}

/-- A gap carries USDC with only the home admin and only its one implementation. -/
theorem gap_stretch (R : UsdcWindowReadings hist n0 codeOf upgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork)
    (noAdmin : GapNoAdminSends hist n0) {a b : Nat} {members : List Address} {impl : Address}
    (lo : proxyFrom < a) (hi : b ≤ proxyTo)
    (noOpen : ∀ w ∈ usdcWindows, a ≤ w.opens → w.opens ≤ b → False)
    (hmem : ∀ m ∈ members, m ∈ usdcRunsAs)
    (hlib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (himpl : ∀ t ∈ [impl], t ∈ members)
    (seed : ∀ r, hist.runs[a - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [impl] [usdcAdmin]) (r.post.state.get usdc).storage) :
    ∀ n, a ≤ n → n ≤ b → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members [impl] [usdcAdmin] r := by
  let S := setupOf codes codeOf upgraderCode members [impl] [usdcAdmin]
  have G : UsdcSetupFacts S := setup_facts I hmem hlib himpl
  have hn0 := R.covers.1
  have inputs : ∀ root, RootsIn hist (a - n0) (b - n0) root → UsdcRootInputs S S.admins root := by
    intro root hroot
    obtain ⟨j, r, hr, hlow, hhigh, hrt⟩ := hroot
    exact {
      toUsdcSetupFacts := G
      homeTarget := List.mem_singleton_self _
      targets := fun _ h => h
      adminKinds := fun _ h => .inl (List.mem_singleton.mp h)
      adminSends := fun u hu hs hrec hcal => (noAdmin a b lo hi noOpen j r hr hlow hhigh root hrt u hu hs hrec hcal).elim
      fork := I.forks j r hr (by omega) (by omega) root hrt
      hashedApart := I.hashedApart root ⟨j, r, hr, by omega, by omega, hrt⟩
      upgraderHeld := fun _ _ _ w hw ha => (upgrader_ne_admin w hw (List.mem_singleton.mp ha)).elim
      upgraders := R.upgraders
      noUpgraderRoot := fun w hw ha => (upgrader_ne_admin w hw (List.mem_singleton.mp ha)).elim }
  have carried := usdc_place_points_of_roots hist hcov (a - n0) (b - n0) S G inputs
    (fun h => by omega) (fun i r hr hi' => by
      have eq : i = a - 1 - n0 := by omega
      subst i
      exact seed r hr)
  intro n hlo hhi r hr
  obtain ⟨hc, hp, roots⟩ := carried (n - n0) r hr (by omega) (by omega)
  exact ⟨hc, hp, fun root hrt u hu hs hrec => runs_conv hmem (((roots root hrt).2 u hu).2 hs hrec)⟩

end

/-- A proof of each constant-implementation gap with the block property used by the caller. -/
private def GapBlocks (hist : History) (n0 : Nat) (codeOf : Address → ByteArray)
    (Q : Block.Run hist.cfg → Prop) : Prop :=
  ∀ {a b : Nat} {members : List Address} {impl : Address}, proxyFrom < a → a ≤ b → b ≤ proxyTo →
    (∀ w ∈ usdcWindows, a ≤ w.opens → w.opens ≤ b → False) →
    (∀ m ∈ members, m ∈ usdcRunsAs) →
    (usdcImpl ∈ members → usdcSignatureChecker ∈ members) →
    (∀ t ∈ [impl], t ∈ members) →
    (∀ r, hist.runs[a - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [impl] [usdcAdmin]) (r.post.state.get usdc).storage) →
    ∀ n, a ≤ n → n ≤ b → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members [impl] [usdcAdmin] r ∧ Q r

/-- Assemble the implementation track with each window proved from its actual preceding seed. -/
private theorem assemble (hist : History) (n0 : Nat)
    (codeOf : Address → ByteArray) (upgraderCode : UsdcWindow → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowReadings hist n0 codeOf upgraderCode) (I : UsdcAssemblyInputs hist n0 codeOf codes)
    {P : UsdcWindow → Prop} {Q : Block.Run hist.cfg → Prop}
    (gap : GapBlocks hist n0 codeOf Q) (provide : SeededBlocks hist n0 codeOf P Q) :
    (UsdcImplTrack hist n0 codeOf ∧ ∀ w ∈ usdcWindows, P w) ∧
      ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r → Q r := by
  have hn0 : n0 ≤ proxyFrom := W.covers.1
  have hlen : proxyTo - n0 < hist.runs.length := W.covers.2
  have get : ∀ n, n ≤ proxyTo → ∃ r, hist.runs[n - n0]? = some r := fun n hn =>
    ⟨_, List.getElem?_eq_getElem (show n - n0 < hist.runs.length by omega)⟩
  have sh : ∀ m n, m = n → ∀ r, hist.runs[m - n0]? = some r → hist.runs[n - n0]? = some r := by
    intro m n h r hr; rw [← h]; exact hr
  -- the reads at the windows' edges and the codes before them
  have e1 := W.edges win1 win1_mem
  have e2 := W.edges win2 win2_mem
  have e3 := W.edges win3 win3_mem
  have k1 := W.implCode.2 win1 win1_mem
  have k2 := W.implCode.2 win2 win2_mem
  have k3 := W.implCode.2 win3 win3_mem
  have k3l := k3.2 rfl
  -- B0: from S* to the block before the first window
  have B0 := gap (members := mem1) (impl := usdcImplV1)
    (a := proxyFrom + 1) (b := 10743405) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hr' : hist.runs[proxyFrom - n0]? = some r := by
        rw [show proxyFrom - n0 = proxyFrom + 1 - 1 - n0 by omega]; exact hr
      refine ⟨fun b hb => ?_, ⟨usdcImplV1, List.mem_singleton_self _, slot_at W.start.2 r hr'⟩,
        ⟨usdcAdmin, List.mem_singleton_self _, slot_at W.start.1 r hr'⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [codeMap_usdc]; exact code_at W.proxyCode r hr'
        · rw [codeMap_of (by decide +kernel)]; exact code_at W.implCode.1 r hr'
      · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hr'
        exact wfWords_of_wf (usdc_seed_well_formed hist _ I.seed hj))
  -- W1
  have window1 := provide win1 win1_mem mem2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hb := B0 10743405 (by decide) le_rfl r hr
      refine window_seed_with_home hb.1 (fun b hb' => ?_) (by decide +kernel) _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact .inl List.mem_cons_self
      · exact .inr (code_at k1.1 r hr))
  have W1 := window1.2
  -- B1
  have B1 := gap (members := mem2) (impl := usdcImplV2)
    (a := 10743415) (b := 12317805) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hr' := sh _ 10743414 (by omega) r hr
      exact gap_seed (W1 10743414 (by decide) le_rfl r hr').1 (slot_at e1.2.2.2 r hr')
        (slot_at e1.2.2.1 r hr'))
  -- W2
  have window2 := provide win2 win2_mem mem3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hb := B1 12317805 (by decide) le_rfl r hr
      refine window_seed_with_home hb.1 (fun b hb' => ?_) (by decide +kernel) _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl | rfl
      · exact .inl List.mem_cons_self
      · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact .inr (code_at k2.1 r hr))
  have W2 := window2.2
  -- B2
  have B2 := gap (members := mem3) (impl := usdcImplV21)
    (a := 12317815) (b := 18963709) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hr' := sh _ 12317814 (by omega) r hr
      exact gap_seed (W2 12317814 (by decide) le_rfl r hr').1 (slot_at e2.2.2.2 r hr')
        (slot_at e2.2.2.1 r hr'))
  -- W3
  have window3 := provide win3 win3_mem usdcRunsAs (fun _ h => h)
    (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hb := B2 18963709 (by decide) le_rfl r hr
      refine window_seed_with_home hb.1 (fun b hb' => ?_) (fun _ h => h) _
      simp only [usdcRunsAs, List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl | rfl | rfl | rfl
      · exact .inl List.mem_cons_self
      · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact .inr (code_at k3.1 r hr)
      · exact .inr (code_at k3l r hr))
  have W3 := window3.2
  -- B3: after the last window, up to F
  have B3 := gap (members := usdcRunsAs) (impl := usdcImpl)
    (a := 18963717) (b := proxyTo) (by decide) (by decide) le_rfl
    (by decide +kernel) (fun _ h => h) (by decide +kernel) (by decide +kernel) (fun r hr => by
      have hr' := sh _ 18963716 (by omega) r hr
      exact gap_seed (W3 18963716 (by decide) le_rfl r hr').1 (slot_at e3.2.2.2 r hr')
        (slot_at e3.2.2.1 r hr'))
  -- the conclusion
  have inside : ∀ n, ∀ w ∈ usdcWindows, InsideWindow w n → w.opens ≤ n ∧ n ≤ w.closes :=
    fun n w _ h => ⟨by have := h.1; omega, by have := h.2; omega⟩
  have selected : ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r →
      (∀ root ∈ r.body.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
        u.node.start.context.recipient = usdc →
          u.node.start.context.code = proxyCode ∨ ∃ a ∈ usdcRunsAs, u.node.start.context.code = codeOf a) ∧
        Q r := by
    intro n h1 h2 r hr
    by_cases a1 : n ≤ 10743405
    · have h := B0 n (by omega) a1 r hr
      exact ⟨h.1.2.2, h.2⟩
    by_cases a2 : n ≤ 10743414
    · have h := W1 n (by change 10743406 ≤ n; omega) a2 r hr
      exact ⟨h.1.2.2, h.2⟩
    by_cases a3 : n ≤ 12317805
    · have h := B1 n (by omega) a3 r hr
      exact ⟨h.1.2.2, h.2⟩
    by_cases a4 : n ≤ 12317814
    · have h := W2 n (by change 12317806 ≤ n; omega) a4 r hr
      exact ⟨h.1.2.2, h.2⟩
    by_cases a5 : n ≤ 18963709
    · have h := B2 n (by omega) a5 r hr
      exact ⟨h.1.2.2, h.2⟩
    by_cases a6 : n ≤ 18963716
    · have h := W3 n (by change 18963710 ≤ n; omega) a6 r hr
      exact ⟨h.1.2.2, h.2⟩
    · have h := B3 n (by omega) h2 r hr
      exact ⟨h.1.2.2, h.2⟩

  refine ⟨?_, fun n h1 h2 r hr => (selected n h1 h2 r hr).2⟩
  refine ⟨?_, fun w hw => ?_⟩
  swap
  · rw [usdcWindows_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact window1.1
    · exact window2.1
    · exact window3.1
  refine ⟨fun n h1 h2 hout => ?_, fun n w hw hin => ?_, fun n h1 h2 r hr root hrt u hu hs hrec => ?_⟩
  · obtain ⟨_, r⟩ := get n h2
    have n1 := hout win1 win1_mem
    have n2 := hout win2 win2_mem
    have n3 := hout win3 win3_mem
    simp only [InsideWindow, win1, win2, win3, not_and, not_lt] at n1 n2 n3
    by_cases a0 : n = proxyFrom
    · subst a0; rw [implFor_1 (by decide)]; exact W.start.2
    by_cases a1 : n ≤ 10743405
    · rw [implFor_1 (by omega)]
      exact slot_of_words r (one_impl (B0 n (by omega) a1 _ r).1.2.1)
    by_cases a2 : n = 10743406
    · subst a2; rw [implFor_1 (by decide)]; exact e1.2.1
    by_cases a3 : n = 10743414
    · subst a3; rw [implFor_2 (by decide) (by decide)]; exact e1.2.2.2
    by_cases a4 : n ≤ 12317805
    · rw [implFor_2 (by omega) (by omega)]
      exact slot_of_words r (one_impl (B1 n (by omega) a4 _ r).1.2.1)
    by_cases a5 : n = 12317806
    · subst a5; rw [implFor_2 (by decide) (by decide)]; exact e2.2.1
    by_cases a6 : n = 12317814
    · subst a6; rw [implFor_3 (by decide) (by decide)]; exact e2.2.2.2
    by_cases a7 : n ≤ 18963709
    · rw [implFor_3 (by omega) (by omega)]
      exact slot_of_words r (one_impl (B2 n (by omega) a7 _ r).1.2.1)
    by_cases a8 : n = 18963710
    · subst a8; rw [implFor_3 (by decide) (by decide)]; exact e3.2.1
    by_cases a9 : n = 18963716
    · subst a9; rw [implFor_4 (by decide)]; exact e3.2.2.2
    · rw [implFor_4 (by omega)]
      exact slot_of_words r (one_impl (B3 n (by omega) h2 _ r).1.2.1)
  · obtain ⟨o, c⟩ := inside n w hw hin
    rw [usdcWindows_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · obtain ⟨_, r⟩ := get n (by simp only [win1] at c; unfold proxyTo; omega)
      rcases two_impl (W1 n o c _ r).1.2.1 with h | h
      · exact .inl (slot_of_words r h)
      · exact .inr (slot_of_words r h)
    · obtain ⟨_, r⟩ := get n (by simp only [win2] at c; unfold proxyTo; omega)
      rcases two_impl (W2 n o c _ r).1.2.1 with h | h
      · exact .inl (slot_of_words r h)
      · exact .inr (slot_of_words r h)
    · obtain ⟨_, r⟩ := get n (by simp only [win3] at c; unfold proxyTo; omega)
      rcases two_impl (W3 n o c _ r).1.2.1 with h | h
      · exact .inl (slot_of_words r h)
      · exact .inr (slot_of_words r h)
  · exact (selected n h1 h2 r hr).1 root hrt u hu hs hrec

/-- Assemble the implementation track with each window proved from its actual preceding seed. -/
theorem usdcImplTrack_of_local_carries (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (upgraderCode : UsdcWindow → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowReadings hist n0 codeOf upgraderCode) (I : UsdcAssemblyInputs hist n0 codeOf codes)
    (noAdmin : GapNoAdminSends hist n0)
    {P : UsdcWindow → Prop} (provide : SeededWindow hist n0 codeOf P) :
    UsdcImplTrack hist n0 codeOf ∧ ∀ w ∈ usdcWindows, P w := by
  refine (assemble hist n0 codeOf upgraderCode codes W I (Q := fun _ => True)
    (P := P) ?_ ?_).1
  · intro a b members impl lo _ord hi noOpen hmem hlib himpl seed n lower upper r hr
    exact ⟨gap_stretch W I hcov noAdmin lo hi noOpen hmem hlib himpl seed n lower upper r hr, trivial⟩
  intro w hw members hmem hlib himpl seed
  obtain ⟨proof, blocks⟩ := provide w hw members hmem hlib himpl seed
  exact ⟨proof, fun n lo hi r hr => ⟨blocks n lo hi r hr, trivial⟩⟩

/-- The seeded window interface when the global admin-send fact is already available. -/
theorem usdcImplTrack_of_seeded_windows (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (upgraderCode : UsdcWindow → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowPremises hist n0 codeOf upgraderCode) (I : UsdcAssemblyInputs hist n0 codeOf codes)
    {P : UsdcWindow → Prop} (provide : SeededWindow hist n0 codeOf P) :
    UsdcImplTrack hist n0 codeOf ∧ ∀ w ∈ usdcWindows, P w := by
  refine usdcImplTrack_of_local_carries hist hcov n0 codeOf upgraderCode codes W.readings I ?_ provide
  intro a b lo hi noOpen j r hr hlow hhigh root hrt u hu hs hrec hcal
  have hn0 := W.covers.1
  have send := W.adminSends (n0 + j) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at send
  obtain ⟨w, hw, block, -⟩ := send r hr root hrt u hu hs hrec hcal
  exact noOpen w hw (by omega) (by omega)

/-- Preserve the checkpoints and membership inputs of all seven stretches
alongside the implementation track. -/
theorem track_and_blocks (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (upgraderCode : UsdcWindow → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowPremises hist n0 codeOf upgraderCode) (I : UsdcAssemblyInputs hist n0 codeOf codes)
    (U : UpgraderWindowFacts hist n0 upgraderCode) :
    UsdcImplTrack hist n0 codeOf ∧
      ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r →
        BlockFacts hist n0 codes (codeMap codeOf) r := by
  suffices h : (UsdcImplTrack hist n0 codeOf ∧ ∀ _w ∈ usdcWindows, True) ∧
      ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r →
        BlockFacts hist n0 codes (codeMap codeOf) r from ⟨h.1.1, h.2⟩
  refine assemble hist n0 codeOf upgraderCode codes W.readings I (P := fun _ => True) ?_ ?_
  · intro a b members impl lo ord hi noOpen hmem hlib himpl seed
    refine stretch_of W I hcov lo ord hi hmem hlib himpl List.mem_cons_self ?_
      (fun w hw l u => (noOpen w hw l u).elim) (upgraderHeld_none _ _ _ _)
      (noUpgraderRoots_none _ _ _) ?_ seed
    · exact fun x hx => .inl (List.mem_singleton.mp hx)
    · exact fun _ w hw mem => (upgrader_ne_admin w hw (List.mem_singleton.mp mem)).elim
  intro w hw members hmem hlib himpl seed
  have bounds : ∀ v ∈ usdcWindows, proxyFrom < v.opens ∧ v.opens ≤ v.closes ∧ v.closes ≤ proxyTo := by
    decide +kernel
  have only : ∀ v ∈ usdcWindows, ∀ t ∈ usdcWindows, v.opens ≤ t.opens → t.opens ≤ v.closes →
      t.upgrader ∈ [usdcAdmin, v.upgrader] := by
    decide +kernel
  have final : ∀ v ∈ usdcWindows, FinalTargets [v.old, v.new] [usdcAdmin, v.upgrader] := by
    unfold FinalTargets
    decide +kernel
  obtain ⟨lo, ord, hi⟩ := bounds w hw
  refine ⟨trivial, stretch_of W I hcov lo ord hi hmem hlib himpl List.mem_cons_self ?_
    (fun t ht => only w hw t ht) (U.held w hw)
    (noUpgraderRoots_of_coded hcov hw (U.codeLong w hw) (U.coded w hw))
    (final w hw) (fun r hr => ⟨(seed r hr).1, (seed r hr).2.1⟩)⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨w, hw, rfl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

/-- **The window claim, from the window premises, the assembly's inputs and the upgraders' facts.**
`UsdcWindowsClaim` with `UsdcAssemblyInputs` (the seed, the codes as the implementation side names
them, the forks, the hash premise, and (D), (E′), (E″), (L)) and `UpgraderWindowFacts` added. -/
theorem usdcImplTrack_of_inputs (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (upgraderCode : UsdcWindow → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowPremises hist n0 codeOf upgraderCode) (I : UsdcAssemblyInputs hist n0 codeOf codes)
    (U : UpgraderWindowFacts hist n0 upgraderCode) : UsdcImplTrack hist n0 codeOf :=
  (track_and_blocks hist hcov n0 codeOf upgraderCode codes W I U).1

end Blanc.V4.Usdc.WindowAssembly

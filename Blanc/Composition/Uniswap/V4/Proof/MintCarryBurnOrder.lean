import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Composition.Uniswap.V4.Proof.MintCarryAction
import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnAmount
import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnDelta
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedPosition
import Blanc.Uniswap.V4.Proof.F7BeforeHook
import Blanc.Composition.Uniswap.V4.Proof.AsAskedSuccess
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnFreeSpec
import Blanc.Composition.Lift.UniswapV4.PositionManager.BurnReach
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnSuccess

/-! # The burn store order of an action frame

Goal `blanc-uniswap-line-v1`, brief `v4-mac-burnwalk-20261212`. `burnStoreOrder_of` proves
`BurnStoreOrder` (`MintCarryWalks`) for every action frame. The request walk (`requestWalk`) runs
at the obligation `FrameStore F x ∧ OrderStore F x`: every action's walk as in `frameSpecs`, with
the burn's (`HandlerBurnFreeSpec.burnSpecFree`) handing its record clear `RecordClearFacts` and
its owner clear `OwnerClearFacts`, and the mint's giving WSL's `MintCheck`
(`MintStoreClauses.ownerPath`/`infoPath`). A store to a token's owner or record word is then a
mint's after its check, the burn's record clear, or the burn's owner clear after the record clear.

At the record clear (`recordClearLiq`): no store and only static calls since the check's node `g`,
so the position manager's words, and the manager's liquidity, are as at `g`, where the handler
read the liquidity (`burnRead_exact`). If it is zero the position holds none; otherwise the
finishing frame reaches the burn's manager call (`burnReachCall`), which succeeds
(`burnCall_success`), names the position (`positionNamed_posmCall`) and asks to remove all of it
(`burnLiquidityAsked`). Spine facts become index facts by `at_after`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecs)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (BurnStore BurnStoreOf BalPath RecordClearNode
  SideStore isStatic_of_sstore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintStore StoreFree)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnFreeSpec (RecordClearFacts OwnerClearFacts
  nodeSpawn_of_store)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (hashed)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)

/-- The burn handler's liquidity read, exact. -/
abbrev LiqExact : World → U256 → U256 → Prop := fun w t v => v.toNat = Lp.liquidity w t

/-- **The order facts at a store** of frame `F`: under the hash premise, a store to `t`'s owner or
record word is a mint's after its check (`MintCheck`), the burn's record clear
(`RecordClearFacts`), or the burn's owner clear (`OwnerClearFacts`). -/
def OrderStore (F x : Frame.Run.Node) : Prop :=
  ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
    (StoreTo F x (tokenSlot t Posm.ownerOfBase) ∨ StoreTo F x (tokenSlot t Posm.infoBase)) →
    MintCheck F x t ∨ (StoreTo F x (tokenSlot t Posm.infoBase) ∧ RecordClearFacts F LiqExact t x) ∨
      (StoreTo F x (tokenSlot t Posm.ownerOfBase) ∧ OwnerClearFacts F LiqExact t x)

section
variable {ref : World} {t : U256} {a : Address}

private theorem wOwner : Posm.tokenPre t Posm.ownerOfBase ∈ watchedPre ref t a := by
  simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]

private theorem wInfo : Posm.tokenPre t Posm.infoBase ∈ watchedPre ref t a := by
  simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]

end

/-- A store keyed by a pair the frame hashed, to `t`'s owner or record word, is keyed by `t` and
that word's base. -/
theorem keyed_base {F x : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {tok b : U256}
    (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey x = keccakTwoWords tok b)
    (st : StoreTo F x (tokenSlot t Posm.ownerOfBase) ∨ StoreTo F x (tokenSlot t Posm.infoBase)) :
    (tok = t ∧ b = Posm.ownerOfBase.toU256 ∧ StoreTo F x (tokenSlot t Posm.ownerOfBase)) ∨
      (tok = t ∧ b = Posm.infoBase.toU256 ∧ StoreTo F x (tokenSlot t Posm.infoBase)) := by
  rcases st with s | s
  · have h := tokenStore_align apart seen key wOwner s
    exact .inl ⟨h.1, h.2, s⟩
  · have h := tokenStore_align apart seen key wInfo s
    exact .inr ⟨h.1, h.2, s⟩

theorem orderStore_side {F x : Frame.Run.Node} {tok : U256} (side : SideStore F tok x) : OrderStore F x := by
  intro ref t a apart st
  rcases side with ⟨k, seen, key⟩ | ⟨seen, key⟩
  · rcases keyed_base apart seen key st with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> exact absurd e (by decide)
  · rcases keyed_base apart seen key st with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> exact absurd e (by decide)

theorem orderStore_sub {F x : Frame.Run.Node} (store : BurnSubStore F x) : OrderStore F x := by
  intro ref t a apart st
  obtain ⟨g, tok, guard, loc, inG, seen, key, -⟩ := store
  rcases keyed_base apart seen key st with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> exact absurd e (by decide)

theorem orderStore_rec {F x : Frame.Run.Node} {tok : U256} (facts : RecordClearFacts F LiqExact tok x) :
    OrderStore F x := by
  intro ref t a apart st
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, seen, key, -⟩, -⟩ := id facts
  rcases keyed_base apart seen key st with ⟨-, e, -⟩ | ⟨rfl, -, s⟩
  · exact absurd e (by decide)
  · exact .inr (.inl ⟨s, facts⟩)

theorem orderStore_own {F x : Frame.Run.Node} {tok : U256} (facts : OwnerClearFacts F LiqExact tok x) :
    OrderStore F x := by
  intro ref t a apart st
  obtain ⟨seen, key, -⟩ := id facts
  rcases keyed_base apart seen key st with ⟨rfl, -, s⟩ | ⟨-, e, -⟩
  · exact .inr (.inr ⟨s, facts⟩)
  · exact absurd e (by decide)

theorem orderStore_mint {F x : Frame.Run.Node} (frame : PosmFrame F) (store : MintStore F x) :
    OrderStore F x := by
  intro ref t a apart st
  have m := mintStore_clauses frame apart store
  rcases st with s | s
  · exact .inl (m.ownerPath s)
  · exact .inl (m.infoPath s)

/-- **Every action's walk at the frame's obligations and the order facts** (`frameSpecs`, with the
burn's walk `burnSpecFree`). -/
theorem orderSpecs {F : Frame.Run.Node} (frame : PosmFrame F) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (installed : ∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager) :
    ActionSpecs F (fun x => FrameStore F x ∧ OrderStore F x) (HandlerCallRule F) fun _ => True :=
  have rules := frame.noStateGas
  have reads := lockerIsAtHandlerReads
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have hLiq := fun x0 => burn_hLiq (x0 := x0) frame reads entry static sized
  have hMint : ∀ x, MintStore F x → FrameStore F x ∧ OrderStore F x :=
    fun _ st => ⟨fun _ _ _ apart => Or.inr (mintStore_clauses frame apart st), orderStore_mint frame st⟩
  have hBurn : ∀ x, BurnStore F x → FrameStore F x :=
    fun _ st _ _ _ apart => Or.inl (burnStore_clauses frame reads entry static sized apart st)
  Blanc.Lift.UniswapV4.PositionManager.ShellLoop.allSpecs
    (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.increaseSpec rules hLiq
      (fun _ _ _ head => HandlerCallRule.of_head_d8 head))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.decreaseSpec rules hLiq
      (fun _ _ _ head => HandlerCallRule.of_head_d8 head))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintSpec rules hMint (mint_hCall frame))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerBurnFreeSpec.burnSpecFree (R := LiqExact)
      (burnRead_exact rules handlerCallRule_sendsSafe recipient installed ordinary) rules
      (fun _ x facts st => ⟨hBurn x (Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.BurnStore.of st),
        orderStore_rec facts⟩)
      (fun _ x st side => ⟨hBurn x (Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.BurnStore.of st),
        orderStore_side side⟩)
      (fun _ x facts st => ⟨hBurn x (Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.BurnStore.of st),
        orderStore_own facts⟩)
      (fun _ st => ⟨fun _ _ _ apart => Or.inl (burnSubStore_clauses frame reads entry static sized apart st),
        orderStore_sub st⟩)
      handlerCallRule_sendsSafe hLiq (fun _ _ _ head => HandlerCallRule.of_head_b1 head))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.deltasSpec rules handlerCallRule_sendsSafe hLiq
      (fun _ _ _ head => HandlerCallRule.of_head_d8 head))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasSpec rules hMint
      handlerCallRule_sendsSafe (mint_hCall frame))
    ⟨body0b rules handlerCallRule_sendsSafe, body0d rules handlerCallRule_sendsSafe,
      body0e rules handlerCallRule_sendsSafe, body11 rules handlerCallRule_sendsSafe,
      body12 rules handlerCallRule_sendsSafe, body13 rules handlerCallRule_sendsSafe,
      body14 rules handlerCallRule_sendsSafe, body15 rules handlerCallRule_sendsSafe,
      body16 rules handlerCallRule_sendsSafe⟩

/-! ### From the spine to indices -/

/-- **Nodes after `x` by index**: a node `y` reached from `x` (at index `i`) through `pre` is at
index `i + pre.length`, and the nodes between are those of `pre`. -/
theorem at_after {A x y : Frame.Run.Node} {i : Nat} {pre : List Frame.Run.Node}
    (atX : (Frame.Run.spine A.run)[i]? = some x) (eq : pre ++ Frame.Run.spine y.run = Frame.Run.spine x.run) :
    (Frame.Run.spine A.run)[i + pre.length]? = some y ∧
      ∀ m, i ≤ m → m < i + pre.length → ∀ z, (Frame.Run.spine A.run)[m]? = some z → z ∈ pre := by
  have h : ∀ j, (Frame.Run.spine A.run)[i + j]? = (pre ++ Frame.Run.spine y.run)[j]? := fun j => by
    rw [eq, spine_drop A.run i x atX, List.getElem?_drop]
  refine ⟨?_, fun m lo hi z atZ => ?_⟩
  · rw [h, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact spine_zero y.run
  · obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
    rw [h, List.getElem?_append_left (by omega)] at atZ
    exact List.mem_of_getElem? atZ

/-- The index of a node on a frame's spine. -/
theorem index_of_mem {A x : Frame.Run.Node} (h : x ∈ Frame.Run.spine A.run) :
    ∃ i : Nat, (Frame.Run.spine A.run)[i]? = some x := by
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem h
  exact ⟨i, by rw [List.getElem?_eq_getElem hi, hx]⟩

/-- The record's word for `t` is its key's slot. -/
theorem storeTo_of_key {F x : Frame.Run.Node} {t b : U256} {n : Nat} (mem : x ∈ Frame.Run.spine F.run)
    (st : IsSStoreNode x) (key : SStoreKey x = keccakTwoWords t b) (hb : b.toNat = n) :
    StoreTo F x (tokenSlot t n) :=
  ⟨mem, st, by rw [key, ← hb]; exact (Posm.tokenSlot_eq t b).symm⟩

/-- **The mint's stores by index** (`MintCheck`). -/
theorem mintOrder {F x : Frame.Run.Node} {t : U256} {i : Nat}
    (atX : (Frame.Run.spine F.run)[i]? = some x) (mint : MintCheck F x t) :
    ∃ i' g, i' ≤ i ∧ (Frame.Run.spine F.run)[i']? = some g ∧ Unminted t (nodeWorldN g) ∧
      OnlyStoresFromTo F (fun y => BalanceStore F y ∨ StoreTo F y (tokenSlot t Posm.ownerOfBase)) i' i := by
  obtain ⟨g, zero, loc, p, eq, safe⟩ := mint
  obtain ⟨i', atG⟩ := index_of_mem (loc.subset (spine_self_mem g))
  obtain ⟨atX', inside⟩ := at_after atG eq
  have same := spine_index_unique F.run atX atX'
  refine ⟨i', g, by omega, atG, zero, fun m lo hi y atY => (safe y (inside m lo (by omega) y atY)).1, ?_⟩
  intro m lo hi y atY store
  rcases (safe y (inside m lo (by omega) y atY)).2 store with ⟨k, hk, key⟩ | key
  · exact .inl ⟨k, hk, key⟩
  · exact .inr (storeTo_of_key (List.mem_of_getElem? atY) store key (by decide))

/-- The position manager's words decide the token's position. -/
theorem position_of_word {w w' : World} (h : Posm.word w = Posm.word w') (t : U256) :
    Lp.position w t = Lp.position w' t := by
  have s : ∀ k, sload Posm.addr w k = sload Posm.addr w' k := fun k => by
    unfold sload
    exact congrArg U256.toNat (congrFun h k.toU256)
  unfold Lp.position Lp.poolKey filedUnder Posm.info
  simp only [s]

/-- **A successful call to the manager did not finish at its entry** (the manager's address is no
precompile). -/
theorem atEntry_false_of_manager {y : Frame.Run.Node} {s : Spawn}
    (noGas : y.start.context.block.rules.stateGas = none)
    (hop : y.start.context.code.getOp y.start.pc = some (.next (.message .call)))
    (spawn : nodeSpawn y = some s) (toMgr : s.child.message.context.recipient = manager)
    (ok : succeeded s.result = true) : s.atEntry = false := by
  rcases y with ⟨r, out, run⟩
  have done : ∀ {f : Frame} {p : Pending} {pc : Nat} {res : Except Fault Frame.Result},
      step r = .ok (.spawn f p pc) → enter f = .done res → f.message.context.recipient = manager →
      succeeded res = true → False := by
    intro f p pc res hs he hm hok
    obtain ⟨res', rfl⟩ : ∃ res', res = .ok res' := by
      cases res with
      | error e => cases hok
      | ok r' => exact ⟨r', rfl⟩
    obtain ⟨op, hgo, ho⟩ := spawn_opcode hs
    have h2 : r.getOp = some (.next (.message .call)) := hop
    have e : (some (Op.next (NextOp.message op)) : Option Op) = some (.next (.message .call)) :=
      hgo.symm.trans h2
    simp only [Option.some.injEq, Op.next.injEq, NextOp.message.injEq] at e
    subst e
    have small := enter_done_small (call_spawn_codeAddress noGas ho) he
    rw [hm] at small
    exact absurd small (by have := manager_big; omega)
  cases run with
  | callDone hs he _ _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at spawn
    subst spawn
    exact (done hs he toMgr ok).elim
  | callDoneEnd hs he _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at spawn
    subst spawn
    exact (done hs he toMgr ok).elim
  | callRan _ _ _ _ _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at spawn
    subst spawn
    rfl
  | callRanEnd _ _ _ _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at spawn
    subst spawn
    rfl
  | halt _ => simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at spawn
  | next _ _ => simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at spawn

/-- The burn's call site starts with a `CALL`. -/
theorem burnCallSite_op {y : Frame.Run.Node} {e : Option Frame.Run.Node}
    (run : SFunc.RunPrefix cert y Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall.burnCallSite e) :
    y.start.context.code.getOp y.start.pc = some (.next (.message .call)) := by
  unfold Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall.burnCallSite at run
  cases run with
  | cut op _ => exact op
  | next op _ _ _ _ => exact op

/-- **The burn's record clear opens the burn window**: where it stores, the position holds no
liquidity, or the next state-changing call is the burn's call naming it. -/
theorem recordClearLiq {F x : Frame.Run.Node} {t : U256} {i : Nat} (frame : PosmFrame F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (installed : ∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode)
    (fin : Frame.rawFinished F.exit = true) (atX : (Frame.Run.spine F.run)[i]? = some x)
    (facts : RecordClearFacts F LiqExact t x) :
    Lp.liquidity (nodeWorldN x) t = 0 ∨
      ∃ k, i < k ∧ StaticFromTo F i k ∧ BurnCallAt F t (Lp.position (nodeWorldN x) t) k := by
  obtain ⟨g, x4, guard, nz, loc, sp, reach, sf, rc, len⟩ := facts
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have gIn : g ∈ Frame.Run.spine F.run := loc.subset (spine_self_mem g)
  have xIn : x ∈ Frame.Run.spine F.run := List.mem_of_getElem? atX
  have word : Posm.word (nodeWorldN x) = Posm.word (nodeWorldN g) := by
    obtain ⟨a, eqa, free⟩ := sf
    obtain ⟨q, eqq, static⟩ := sp
    have same : a = q := List.append_cancel_right (eqa.trans eqq.symm)
    subst same
    funext k
    exact storage_of_static_stretch a g x eqa free static (spine_coded coded g gIn) k
  have posEq : Lp.position (nodeWorldN x) t = Lp.position (nodeWorldN g) t := position_of_word word t
  have mgrCoded : (g.start.state.world.state.get manager).code.size ≠ 0 := by
    change (g.start.state.world.state.getCode manager).size ≠ 0
    rw [installed g gIn]
    exact managerCode_size_ne
  have liqEq : Lp.liquidity (nodeWorldN x) t = Lp.liquidity (nodeWorldN g) t := by
    unfold Lp.liquidity
    rw [posEq]
    exact burnLiquidity_kept recipient loc sp mgrCoded _
  obtain ⟨y, sxy, p1, tl, o, info, liq, tu, x1, x2, x3, ret, rest, M, ek, pos, amount, hs, hc, hst, hm, fmp⟩ :=
    reach fin
  by_cases z : liq = 0
  · left
    rw [liqEq]
    show Lp.liquidity g.start.state.world t = 0
    rw [← amount, z]
    rfl
  right
  have yIn : Frame.Run.spine y.run <:+ Frame.Run.spine F.run :=
    (spine_suffix_of_mem sxy.mem).trans ((spine_suffix_of_mem sp.mem).trans loc)
  obtain ⟨y', syy, run', ctx', calls⟩ :=
    Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.burnReachCall frame.noStateGas pos z len fmp
      hs hc hst hm yIn fin
  have y'In : Frame.Run.spine y'.run <:+ Frame.Run.spine F.run := (spine_suffix_of_mem syy.mem).trans yIn
  have rules' : y'.start.context.block.rules.stateGas = none := by rw [ctx']; exact frame.noStateGas
  obtain ⟨s, spawn, kept⟩ :=
    Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall.burnCall_success rules' run' y'In fin
  obtain ⟨toMgr, stat, sel, salt, bytes⟩ := calls s spawn
  have sxy' := sxy.trans syy
  obtain ⟨q, eqq, staticQ⟩ := sxy'
  obtain ⟨atY, inside⟩ := at_after atX eqq
  have notStatic : F.start.context.isStatic = false := by
    rw [← spine_context F.run x xIn]
    exact isStatic_of_sstore rc.1
  refine ⟨i + q.length, ?_, fun m lo hi z' s' sz sp' => staticQ z' (inside m lo hi z' sz) s' sp',
    y', s, atY, spawn, atEntry_false_of_manager rules' (burnCallSite_op run') spawn toMgr kept,
    stat.trans notStatic, toMgr, sel, salt, ?_, kept, ?_⟩
  · by_contra le
    have zero : q.length = 0 := by omega
    rw [zero, Nat.add_zero] at atY
    obtain rfl := Option.some.inj (atX.symm.trans atY)
    rw [nodeSpawn_of_store rc.1] at spawn
    cases spawn
  · intro made msg
    have caller := posm_spawn_caller frame (y'In.subset (spine_self_mem y')) spawn toMgr
    unfold Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk.word at bytes
    rw [recipient] at bytes
    rw [posEq]
    exact positionNamed_posmCall ((congrArg (fun m : Message => m.context.calldata) msg).trans bytes)
      ((congrArg (fun m : Message => m.context.caller) msg).trans caller)
  · rw [posEq]
    exact burnLiquidityAsked recipient loc (sp.trans (sxy.trans syy)) (installed g gIn) amount bytes

/-- **The burn store order of an action frame** (`BurnStoreOrder`). -/
theorem burnStoreOrder_of {F : Frame.Run.Node}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (installed : ∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager) (t : U256) : BurnStoreOrder F t := by
  have entry' : entrySelector F ∈ rowB2ef := by
    rcases entry with e | e <;> rw [e] <;> simp only [rowB2ef, List.mem_cons, true_or, or_true]
  have walk := requestWalk (orderSpecs frame entry' static sized installed ordinary) entry frame sized
  intro fin ref a apart i x atX st
  have xIn : x ∈ Frame.Run.spine F.run := List.mem_of_getElem? atX
  have xSt : IsSStoreNode x := by rcases st with s | s <;> exact s.2.1
  rcases ((walk x xIn).1 xSt).2 ref t a apart st with mint | ⟨info, rec⟩ | ⟨own, seen2, key2, x₁, rec₁, path⟩
  · exact .inl (mintOrder atX mint)
  · exact .inr (.inl ⟨info, recordClearLiq frame coded installed fin atX rec⟩)
  · right; right
    obtain ⟨g, x4, guard, nz, loc, sp, reach, ⟨sfa, sfeq, -⟩, rc, len⟩ := id rec₁
    have x₁In : x₁ ∈ Frame.Run.spine F.run :=
      loc.subset (sfeq ▸ List.mem_append_right _ (spine_self_mem x₁))
    obtain ⟨i₁, at₁⟩ := index_of_mem x₁In
    obtain ⟨pre, eqp, safe⟩ := path
    obtain ⟨atX', inside⟩ := at_after at₁ eqp
    have same := spine_index_unique F.run atX atX'
    simp only [List.length_cons] at same inside
    refine ⟨own, i₁, x₁, by omega, at₁,
      ⟨storeTo_of_key x₁In rc.1 rc.2.2.1 (by decide), recordClearLiq frame coded installed fin at₁ rec₁⟩, ?_, ?_⟩
    · intro m lo hi z atZ
      rcases List.mem_cons.mp (inside m (by omega) (by omega) z atZ) with rfl | mem
      · have := spine_index_unique F.run atZ at₁
        omega
      · exact (safe z mem).1
    · intro m lo hi z atZ store
      rcases List.mem_cons.mp (inside m (by omega) (by omega) z atZ) with rfl | mem
      · have := spine_index_unique F.run atZ at₁
        omega
      · obtain ⟨k, hk, key⟩ := (safe z mem).2 store
        exact .inl ⟨k, hk, key⟩

end Blanc.V4.Proof

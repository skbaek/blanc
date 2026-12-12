import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntryBurn
import Blanc.Composition.Uniswap.V4.Proof.IntegrityActionBridge
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBridgeIncDec
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBridgeMint
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellReadsHeld
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShell

/-!
# Rows B2e and B2f: the request entries' frame rules

Goal `blanc-uniswap-line-v1`, D14, rows B2e/B2f. The request entries (`rowB2ef`):
`modifyLiquidities`, `modifyLiquiditiesWithoutUnlock` and `unlockCallback`.

**The frame's obligations.** One store obligation and one spawn obligation serve every walk of a
frame `F`:

* `FrameStore F x`: for every `ref`, `t`, `a` under the hash premise, the store at `x` meets the
  burn's clauses (`BurnStoreClauses`) or the minting's (`MintStoreClauses`); `storesOf` turns
  either into `PosmFrameStores`.
* `HandlerCallRule F` (the burn bridge's): the spawn sends no `unlock`, and a `modifyLiquidity`
  with salt `t` follows the locker's check for `t` or a minting's check that `t` has no owner
  (`SafeCall`). The walks prove it of every spawn, static or not: their static reads of the
  manager (`extsload`, `exttload`) and the bodies' (`exttload`, tokens' `balanceOf`) send data
  whose first byte is neither `0x5a` nor `0x48` (`HandlerKit.SendsSafe`,
  `handlerCallRule_sendsSafe`).

`frameSpecs` gives every action's walk at these obligations: the six handlers' from their
bridges (burn, mint, `mintFromDeltas`, increase, decrease, increase from deltas, with B2e's
`lockerIsAtHandlerReads`), the nine others' from `ActionBodies` (`handlerCallRule_sendsSafe`).
`requestAhead` walks the two entries that run the actions in their own frame from the frame's
first instruction (`ShellLoop`).

**The handlers' static spawns.** `HandlerStaticSpawnsSafe` (a static spawn of the two entries
that run the actions in their own frame, to the manager, is `SafeCall`) is proved
(`handlerStaticSpawnsSafe`): `requestAhead` gives `HandlerCallRule`, which is `SafeCall`, at every
spawn. It is stated as `SafeCall`, not as "neither selector": in a static frame (the callback
entered under a static context) a handler's `CALL` of `modifyLiquidity` spawns a static child,
whose selector is `modifyLiquidity`; `SafeCall` still holds there (the handler checked first).

**One named hypothesis remains.**

* `ModifyCallsApart`: a `modifyLiquidities` frame sends the manager no `modifyLiquidity`. Its one
  call is `unlock` at `0x21ba` (`CallSites.modifyLiquidities_spawn_at_unlock`), whose data the
  selector word at the free-memory pointer and the encoder `166` build; the encoder's memory
  writes are not walked here.

The modifyLiquidities frame stores nothing (`ModifyStoreFree.modify_noSStore`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecs)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (BurnStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintStore)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)

/-! ### The frame's obligations -/

/-- **The store obligation of a request frame**: under the hash premise for any `ref`, `t`, `a`,
the store meets the burn's clauses or the minting's. -/
def FrameStore (F x : Frame.Run.Node) : Prop :=
  ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
    BurnStoreClauses F ref t a x ∨ MintStoreClauses F ref t a x

/-- **A safe call**: `HandlerCallRule`. It sends no `unlock`, and a `modifyLiquidity` with salt `t`
follows the locker's check for `t` or a minting's check that `t` has no owner. -/
def SafeCall (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  HandlerCallRule F x s

/-- The rule is `SafeCall`. -/
theorem HandlerCallRule.safe {F x : Frame.Run.Node} {s : Spawn} (rule : HandlerCallRule F x s) :
    SafeCall F x s :=
  rule

/-- **The handlers' static spawns are safe** (formerly a named hypothesis). In a frame entered by
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`, under the antecedents of the frame rules,
every static spawn to the manager is a `SafeCall`. -/
def HandlerStaticSpawnsSafe : Prop :=
  ∀ F : Frame.Run.Node,
    (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
    PosmFrame F → AllStaticProtectedKept F → FrameSized F →
      ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
        s.child.message.context.isStatic = true → s.child.message.context.recipient = manager →
          SafeCall F c s

/-- **Named hypothesis: `modifyLiquidities` sends no `modifyLiquidity`.** In a frame entered by
`modifyLiquidities`, under the antecedents of the frame rules, no spawn to the manager carries the
selector of `modifyLiquidity` (its one call is `unlock`). -/
def ModifyCallsApart : Prop :=
  ∀ F : Frame.Run.Node, entrySelector F = selModifyLiquidities → PosmFrame F →
    AllStaticProtectedKept F → FrameSized F →
      ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
        s.child.message.context.recipient = manager →
          calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity

/-- **The stores' clauses from the frame's store obligation.** -/
theorem storesOf {F : Frame.Run.Node}
    (h : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → FrameStore F w) :
    ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
      PosmFrameStores F ref t a := by
  intro ref t a apart
  have cl : ∀ w, w ∈ Frame.Run.spine F.run → IsSStoreNode w →
      BurnStoreClauses F ref t a w ∨ MintStoreClauses F ref t a w :=
    fun w hw st => h w hw st ref t a apart
  refine ⟨fun w st => ?_, fun w st => ?_, fun w st => ?_, fun w st => ?_, fun w st => ?_,
    fun w j hj st => ?_⟩
  · rcases cl w st.1 st.2.1 with b | m
    · exact Or.inr (Or.inl (b.owner st))
    · exact Or.inr (Or.inr (m.owner st))
  · rcases cl w st.1 st.2.1 with b | m
    · exact Or.inr (Or.inl (b.approved st))
    · exact (m.approved st).elim
  · rcases cl w st.1 st.2.1 with b | m
    · exact (b.operator st).elim
    · exact (m.operator st).elim
  · rcases cl w st.1 st.2.1 with b | m
    · exact Or.inr (b.subscriber st)
    · exact (m.subscriber st).elim
  · rcases cl w st.1 st.2.1 with b | m
    · exact Or.inr (Or.inl (b.info st))
    · exact Or.inr (Or.inr (m.info st))
  · rcases cl w st.1 st.2.1 with b | m
    · exact (b.filed j hj st).elim
    · exact (m.filed j hj st).checkedBefore

/-! ### Every action's walk -/

/-- **Every action's walk at the frame's obligations**, for a request frame under the antecedents
of the frame rules. -/
theorem frameSpecs {F : Frame.Run.Node} (frame : PosmFrame F) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    ActionSpecs F (FrameStore F) (HandlerCallRule F) fun _ => True :=
  have rules := frame.noStateGas
  have reads := lockerIsAtHandlerReads
  have hLiq := fun x0 => burn_hLiq (x0 := x0) frame reads entry static sized
  have hMint : ∀ x, MintStore F x → FrameStore F x :=
    fun _ st _ _ _ apart => Or.inr (mintStore_clauses frame apart st)
  Blanc.Lift.UniswapV4.PositionManager.ShellLoop.allSpecs
    (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.increaseSpec rules hLiq
      (fun _ _ _ head => HandlerCallRule.of_head_d8 head))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.decreaseSpec rules hLiq
      (fun _ _ _ head => HandlerCallRule.of_head_d8 head))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintSpec rules hMint (mint_hCall frame))
    (Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn.burnSpec rules
      (fun _ st _ _ _ apart => Or.inl (burnStore_clauses frame reads entry static sized apart st))
      (fun _ st _ _ _ apart => Or.inl (burnSubStore_clauses frame reads entry static sized apart st))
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

/-! ### The two entries that run the actions in their own frame -/

/-- **A frame of `modifyLiquiditiesWithoutUnlock` or `unlockCallback`, at any obligations**, from
its first instruction: given every action's walk at `S` and `C`, every store meets `S` and every
spawn `C`. -/
theorem requestWalk {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} (specs : ActionSpecs F S C fun _ => True)
    (e : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ x ∈ Frame.Run.spine F.run, (IsSStoreNode x → S x) ∧ ∀ s, nodeSpawn x = some s → C x s := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  rcases e with e | e
  · rw [show selModifyLiquiditiesWithoutUnlock = 0x4afe393c by decide +kernel] at e
    have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector e (by decide)
    rw [show (0x4afe393c : Nat).toU256 =
      Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
        decide +kernel] at word
    have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
      (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (e.trans (by decide +kernel))
    exact Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrame specs word long sized.1
      spine rfl frame.entered.stack memory rfl List.suffix_rfl
  · rw [show selCallbackEntry = 0x91dd7346 by decide +kernel] at e
    have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector e (by decide)
    rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
      decide +kernel] at word
    have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
      (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (e.trans (by decide +kernel))
    exact Blanc.Lift.UniswapV4.PositionManager.ShellLoop.callbackFrame specs word long sized.1
      spine rfl frame.entered.stack memory rfl List.suffix_rfl

/-- **A frame of `modifyLiquiditiesWithoutUnlock` or `unlockCallback`**, from its first
instruction: every store meets `FrameStore` and every spawn `HandlerCallRule`. -/
theorem requestAhead {F : Frame.Run.Node}
    (e : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → FrameStore F x) ∧ ∀ s, nodeSpawn x = some s → HandlerCallRule F x s := by
  have entry : entrySelector F ∈ rowB2ef := by
    rcases e with e | e <;> rw [e] <;> simp only [rowB2ef, List.mem_cons, true_or, or_true]
  exact requestWalk (frameSpecs frame entry static sized) e frame sized

/-! ### The rows -/

/-- **The handlers' static spawns are safe**: every spawn of these frames meets
`HandlerCallRule` (`requestAhead`), static or not. -/
theorem handlerStaticSpawnsSafe : HandlerStaticSpawnsSafe :=
  fun _ e frame static sized c s hc spawn _ _ => ((requestAhead e frame static sized c hc).2 s spawn).safe

/-- **Row B2f: no handler sends `unlock`.** -/
theorem handlersSendNoUnlock : HandlersSendNoUnlock := by
  intro F e frame static sized c s hc spawn _
  exact ((requestAhead e frame static sized c hc).2 s spawn).1

/-- **Row B2f's part of the request entries' frame rules** (`liquidityCalls` and
`PosmFrameStores`), given `modifyLiquidities`' one call. -/
theorem posmHandlerRules_rowB2ef (modifyCalls : ModifyCallsApart) :
    PosmHandlerRulesOn (· ∈ rowB2ef) := by
  intro F selected frame static sized
  simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with e | e | e
  · have e1 := e
    rw [show selModifyLiquidities = 0xdd46508f by decide +kernel] at e1
    have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector e1 (by decide)
    rw [show (0xdd46508f : Nat).toU256 =
      Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
    have noStore := Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frame.code
      frame.entered.pc frame.entered.stack word
    exact ⟨fun _ c s hc spawn toManager sel _ =>
        (modifyCalls F e frame static sized c s hc spawn toManager sel).elim,
      storesOf fun w hw st => (noStore w hw st).elim⟩
  all_goals
    have e' : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨
        entrySelector F = selCallbackEntry := by
      first | exact Or.inl e | exact Or.inr e
    have ahead := requestAhead e' frame static sized
    refine ⟨fun t c s hc spawn _ sel salt => ?_, storesOf fun w hw st => (ahead w hw).1 st⟩
    exact ((ahead c hc).2 s spawn).2 t sel salt

/-- **The request entries' frame rules** (rows B2e and B2f), given `modifyLiquidities`' one
call. -/
theorem posmFrameRules_rowB2ef (modifyCalls : ModifyCallsApart) :
    PosmFrameRulesOn (· ∈ rowB2ef) :=
  posmFrameRulesOn_rowB2ef (posmShellRules_rowB2ef handlersSendNoUnlock)
    (posmHandlerRules_rowB2ef modifyCalls)

end Blanc.V4.Proof

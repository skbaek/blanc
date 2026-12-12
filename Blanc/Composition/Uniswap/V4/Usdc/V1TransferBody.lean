import Blanc.Composition.Uniswap.V4.Usdc.V1WriteWalk
import Blanc.Composition.Uniswap.V4.Usdc.V1BalancePreservation

/-! Actual balance effects on a return from the certified V1 transfer body. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

/-- The successful transfer's debit and credit, with the hashes observed in the frame. -/
structure V1TransferEffect (F : Frame.Run.Node) (before after : World)
    (source target : Address) (amount : Nat) : Prop where
  writes : ∃ mid debit credit, V1BalanceStore source debit before mid ∧
    V1BalanceStore target credit mid after ∧ debit + amount = usdcWord before source ∧
    credit = usdcWord mid target + amount
  sourceHash : (mapPre (addrWord source) 9, 0) ∈ usdcFrameRefs F
  targetHash : (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F

theorem V1TransferEffect.preserves {F : Frame.Run.Node} {before after : World}
    {source target : Address} {amount : Nat}
    (effect : V1TransferEffect F before after source target amount)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf .v1) after (sload usdc after 11) := by
  obtain ⟨_, _, _, first, second, less, more⟩ := effect.writes
  obtain ⟨apartSource, supplySource⟩ := v1BalanceSlot_apart effect.sourceHash apart
  obtain ⟨apartTarget, supplyTarget⟩ := v1BalanceSlot_apart effect.targetHash apart
  exact v1Transfer_preserves_balances covered first second less more
    apartSource apartTarget supplySource supplyTarget

theorem V1TransferEffect.keeps_allowance {F : Frame.Run.Node} {before after : World}
    {source target owner spender : Address} {amount : Nat}
    (effect : V1TransferEffect F before after source target amount)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  obtain ⟨_, _, _, debit, credit, _, _⟩ := effect.writes
  exact (credit.keeps_allowance effect.targetHash apart).trans
    (debit.keeps_allowance effect.sourceHash apart)

theorem transfer_call {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {idx : Nat} {g f : SFunc} {ctx : CallContext}
    {dest : U256} {rest : List U256} {mem : Memory} {w : World}
    (found : cert.prog[idx]? = some g) (free : g.noSStore noEntries = true)
    (hs : SFunc.RunPrefix cert nd (.callNext idx f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = dest :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ inner resumed, SFunc.RunSpine cert inner g (some resumed) →
      inner.start.context = ctx → inner.start.state.stack = rest →
      inner.start.state.memory.ByteEq mem → inner.start.state.world = w →
      resumed.start.context = ctx → SFunc.RunPrefix cert resumed f endN →
      Returns F Q resumed endN) : Returns F Q nd endN := by
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ hg hop next _ subrun =>
    cases Option.some.inj (hg.symm.trans found)
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    exact fun _ => ⟨StoresToReturn.quiet noEntries_checked subrun free, fun _ eq => by cases eq⟩
  | callRet d _ hg hop next burn subrun _ cont =>
    intro loc
    cases Option.some.inj (hg.symm.trans found)
    have input := burn.stack_eq
    rw [hst, List.singleton_append] at input
    have innerCtx := (parentNext_context next).1.trans hc
    obtain ⟨stores, effect⟩ := k _ _ subrun.toSpine innerCtx (List.cons.inj input).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hm j))
      (burn.world_eq.trans hw) (subrun.end_context.1.trans innerCtx) cont
      (subrun.toSpine.returnAt (loc.next next))
    refine ⟨SpineStep.step hop rfl (by intro h; cases h) next ?_, effect⟩
    intro after
    refine StoresToReturn.quiet (P := UsdcStoreKind F) noEntries_checked subrun free ?_
    intro returned eq
    cases Option.some.inj eq
    exact stores after

theorem v1BalanceKey_toNat (a : Address) : ((mapPre (addrWord a) 9).keccak).toNat = v1BalanceSlot a := by
  exact (hashSlot_zero (mapPre (addrWord a) 9)).symm

theorem sload_balance (w : World) (a : Address) :
    ((w.state.get usdc).storage.get ((mapPre (addrWord a) 9).keccak)).toNat = usdcWord w a := by
  change ((w.state.get usdc).storage.get ((mapPre (addrWord a) 9).keccak)).toNat =
    ((w.state.get usdc).storage.get (v1BalanceSlot a).toU256).toNat
  rw [← v1BalanceKey_toNat, toU256_toNat]

theorem v1MappingInput (mem : Memory) (a : Address) :
    (((mem.write 0 a.toU256.toBytes).write 32 (9 : U256).toBytes).read 0 64).1 =
      mapPre (addrWord a) 9 := readMapping mem a.toU256 9

private theorem transfer_after_credit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount credit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_26fa_c31 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      credit :: target.toU256 :: ctx.caller.toU256 :: 0 :: amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun returned => V1BalanceStore target credit.toNat w returned.start.state.world ∧
      (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F) nd endN := by
  dsimp only [t_26fa_c31] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem target) ?_
  intro nx hs hc hst hm hw hash
  step_spine_all
  refine storeMapping hs hc asUsdc (mapPre_length target 9) (v1BalanceKey_toNat target) hash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨post, hw⟩ : ∃ post, nx.start.state.world = post := ⟨_, rfl⟩
  rw [hw] at store
  step_spine_all
  refine logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_ret hs hc hst hm hw ?_
  intro resumed ended _ _ _ hw _
  refine ⟨fun after => after _ ended, ?_⟩
  intro mid same
  cases Option.some.inj (ended.symm.trans same)
  rw [hw]
  exact ⟨⟨store.writes, store.other⟩, hash⟩

private theorem transfer_after_debit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount debit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_2665_c31 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      debit :: target.toU256 :: ctx.caller.toU256 :: 0 :: amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (less : debit.toNat + amount.toNat = usdcWord w ctx.caller) :
    Returns F (fun returned =>
      V1TransferEffect F w returned.start.state.world ctx.caller target amount.toNat) nd endN := by
  dsimp only [t_2665_c31] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem ctx.caller) ?_
  intro nx hs hc hst hm hw sourceHash
  step_spine_all
  refine storeMapping hs hc asUsdc (mapPre_length ctx.caller 9) (v1BalanceKey_toNat ctx.caller) sourceHash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨mid, hw⟩ : ∃ mid, nx.start.state.world = mid := ⟨_, rfl⟩
  rw [hw] at store
  iterate 20 step_spine
  let m := (mem.write 0 ctx.caller.toU256.toBytes).write 32 (9 : U256).toBytes
  change Memory.ByteEq _ ((m.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput m target) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine transfer_call (show cert.prog[45]? = some t_2e2b_c45 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨more, outStack, outMem, outWorld⟩ :=
    transfer_credit_return run innerCtx inStack inMem inWorld
  rw [sload_balance] at more
  have written := transfer_after_credit (F := F) cont resumedCtx asUsdc outStack outMem outWorld
  intro loc
  obtain ⟨stores, effect⟩ := written loc
  refine ⟨stores, ?_⟩
  intro endpoint ended
  obtain ⟨second, targetHash⟩ := effect endpoint ended
  exact ⟨⟨mid, _, _, ⟨store.writes, store.other⟩, second, less, more⟩, sourceHash, targetHash⟩

private theorem transfer_before_debit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_2613_c31 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      target.toU256 :: ctx.caller.toU256 :: 0 :: amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun returned =>
      V1TransferEffect F w returned.start.state.world ctx.caller target amount.toNat) nd endN := by
  dsimp only [t_2613_c31] at hs
  iterate 20 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem ctx.caller) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine transfer_call (show cert.prog[44]? = some t_2e12_c44 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨less, outStack, outMem, outWorld⟩ :=
    transfer_debit_return run innerCtx inStack inMem inWorld
  rw [sload_balance] at less
  exact transfer_after_debit cont resumedCtx asUsdc outStack outMem outWorld less

/-- The certified internal transfer body yields ordered balance effects on its actual return. -/
theorem v1Transfer_prefix {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {target : Address}
    {amount ret : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_24ab_c31 endN)
    (loc : (⟨some F⟩ : SpineOrigin).At nd)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    StoresToReturn (UsdcStoreKind F) nd endN ∧
      ∀ mid, endN = some mid → V1TransferEffect F w mid.start.state.world ctx.caller target amount.toNat := by
  suffices walk : Returns F (fun returned =>
      V1TransferEffect F w returned.start.state.world ctx.caller target amount.toNat) nd endN from
    walk loc
  dsimp only [t_24ab_c31] at hs
  step_spine_all
  refine exponent hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_24c5_c31] at hs
    step_spine_all
    exact reverted hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_24c9_c31] at hs
    step_spine_all
    refine exponent hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_2525_c31] at hs
      step_spine_all
      exact reverted hs
    · intro nx _ hs hc hst hm hw
      dsimp only [t_2529_c31] at hs
      step_spine_all
      refine exponent hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      step_spine_all
      refine cpsPre_branch hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_2585_c31] at hs
        step_spine_all
        exact reverted hs
      · intro nx _ hs hc hst hm hw
        dsimp only [t_2589_c31] at hs
        step_spine_all
        refine cpsPre_branch hs hc hst hm hw ?_ ?_
        · intro nx _ hs hc hst hm hw
          dsimp only [t_25c1_c31] at hs
          step_spine_all
          exact reverted hs
        · intro nx _ hs hc hst hm hw
          dsimp only [t_25c5_c31] at hs
          step_spine_all
          refine cpsPre_branch hs hc hst hm hw ?_ ?_
          · intro nx _ hs hc hst hm hw
            dsimp only [t_260f_c31] at hs
            step_spine_all
            exact reverted hs
          · intro nx _ hs hc hst hm hw
            exact transfer_before_debit hs hc asUsdc hst hm hw

theorem v1Transfer_body {F nd mid : Frame.Run.Node} {ctx : CallContext} {target : Address}
    {amount ret : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunSpine cert nd t_24ab_c31 (some mid))
    (loc : (⟨some F⟩ : SpineOrigin).At nd)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    V1TransferEffect F w mid.start.state.world ctx.caller target amount.toNat :=
  (v1Transfer_prefix hs.toPrefix loc hc asUsdc hst hm hw).2 mid rfl

end Blanc.V4.Usdc

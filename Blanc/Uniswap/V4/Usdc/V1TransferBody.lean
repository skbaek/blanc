import Blanc.Lift.StorePrefix
import Blanc.Uniswap.V4.Usdc.StoreKinds
import Blanc.Lift.Usdc.ImplV1.TransferArithmetic
import Blanc.Lift.WordBits
import Blanc.Uniswap.V4.Usdc.V1TransferLedger

/-! Actual balance effects on a return from the certified V1 transfer body. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline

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

private def noEntries : List Bool := List.replicate cert.prog.length false

private theorem noEntries_checked : entriesNoSStore cert.prog noEntries = true := by
  decide +kernel

/-- Storage obligations are unconditional, while the balance effect is required at a return. -/
private def TransferReturns (F : Frame.Run.Node) (Q : Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At nd → StoresToReturn (UsdcStoreKind F) nd endN ∧
    ∀ mid, endN = some mid → Q mid

private instance {F : Frame.Run.Node} {Q : Frame.Run.Node → Prop} :
    SpineStep (TransferReturns F Q) where
  step hop quiet free next k loc := by
    obtain ⟨stores, effect⟩ := k (loc.next next)
    exact ⟨SpineStep.step hop quiet free next stores, effect⟩

private instance {F : Frame.Run.Node} {Q : Frame.Run.Node → Prop} :
    SpineCut (TransferReturns F Q) where
  cut hop quiet free last _ := ⟨SpineCut.cut hop quiet free last, fun _ eq => by cases eq⟩

private theorem transfer_revert {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} (hs : SFunc.RunPrefix cert nd (.last .revert) endN) :
    TransferReturns F Q nd endN := by
  intro _
  refine ⟨StoresToReturn.quiet noEntries_checked hs rfl, ?_⟩
  intro mid eq
  subst endN
  cases hs

private theorem transfer_call {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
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
      TransferReturns F Q resumed endN) : TransferReturns F Q nd endN := by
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

private theorem transfer_store {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext} {holder : Address}
    {key value : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .sstore) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (slot : key.toNat = v1BalanceSlot holder)
    (seen : (mapPre (addrWord holder) 9, 0) ∈ usdcFrameRefs F)
    (hst : nd.start.state.stack = key :: value :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      V1BalanceStore holder value.toNat w nx.start.state.world → TransferReturns F Q nx endN) :
    TransferReturns F Q nd endN := by
  have classified : UsdcStoreKind F nd := by
    refine .mapping _ ?_ seen ?_
    · rw [mapPre, List.length_append, addrWord_length, show (wordOf 9).length = 32 from U256.length_toBytes _]
    · simpa only [SStoreKey, hst, List.headD_cons, v1BalanceSlot] using slot
  intro loc
  cases hs with
  | cut _ last => exact ⟨StoresToReturn.last last (fun _ => classified), fun _ eq => by cases eq⟩
  | next _ run next _ tail =>
    obtain ⟨stack, memEq, _, _, _, _, _⟩ := step_sstore_world hst run
    have store := V1BalanceStore.of_sstore ((congrArg CallContext.recipient hc).trans asUsdc) slot hst run
    obtain ⟨stores, effect⟩ := k _ tail ((parentNext_context next).1.trans hc) stack (memEq ▸ hm)
      (hw ▸ store) (loc.next next)
    exact ⟨StoresToReturn.next next (fun _ => classified) stores, effect⟩

private theorem transfer_log {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext}
    {off sz t0 t1 t2 : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain (.log 3)) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = off :: sz :: t0 :: t1 :: t2 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → TransferReturns F Q nx endN) : TransferReturns F Q nd endN := by
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | next hop run next _ tail =>
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    have st : nd.start.state.stack = off :: sz :: [t0, t1, t2] ++ rest := hst
    obtain ⟨hs', hm', hw'⟩ := step_log st rfl run
    exact k _ tail ((parentNext_context next).1.trans hc) hs'
      (fun j => (hm' j).trans (hm j)) (hw'.trans hw)

private theorem transfer_exp {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext}
    {x y : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .exp) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: y :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = U256.exp x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → TransferReturns F Q nx endN) :
    TransferReturns F Q nd endN := by
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | next hop run next _ tail =>
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    obtain ⟨_, ⟨base, exponent⟩, rest', stack, memory, world, out⟩ := step_word_ok rfl run
    change nd.start.state.stack = base :: exponent :: rest' at stack
    rw [hst] at stack
    obtain ⟨rfl, fields⟩ := List.cons.inj stack
    obtain ⟨rfl, rfl⟩ := List.cons.inj fields
    exact k _ tail ((parentNext_context next).1.trans hc) out (memory ▸ hm)
      (world.trans hw)

private def v1BalanceKey (a : Address) : U256 := keccakTwoWords a.toU256 9

private theorem v1BalanceKey_toNat (a : Address) : (v1BalanceKey a).toNat = v1BalanceSlot a := by
  change _ = ((keccakTwoWords a.toU256 9).toNat + 0) % 2 ^ 256
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]
  rfl

private theorem sload_balance (w : World) (a : Address) :
    ((w.state.get usdc).storage.get (v1BalanceKey a)).toNat = usdcWord w a := by
  change ((w.state.get usdc).storage.get (v1BalanceKey a)).toNat =
    ((w.state.get usdc).storage.get (v1BalanceSlot a).toU256).toNat
  rw [← v1BalanceKey_toNat, toU256_toNat]

private theorem v1MappingInput (mem : Memory) (a : Address) :
    (((mem.write 0 a.toU256.toBytes).write 32 (9 : U256).toBytes).read 0 64).1 =
      mapPre (addrWord a) 9 := readMapping mem a.toU256 9

private theorem transfer_hash {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext} {holder : Address}
    {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (input : (mem.read 0 64).1 = mapPre (addrWord holder) 9)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v1BalanceKey holder :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → (mapPre (addrWord holder) 9, 0) ∈ usdcFrameRefs F →
      TransferReturns F Q nx endN) : TransferReturns F Q nd endN := by
  intro loc
  cases hs with
  | cut hop last =>
    exact ⟨SpineCut.cut hop rfl (by intro h; cases h) last, fun _ eq => by cases eq⟩
  | next hop run next _ tail =>
    have inSpine := (loc F rfl).subset (spine_self_mem nd)
    have stepSeen := mem_everywhere (spine_step_mem_did F.run nd inSpine)
    have asHere : RunsAs usdc nd.start.context = true := by
      rw [hc]
      exact beq_iff_eq.mpr asUsdc
    have readEq := (Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input
    have hashed : mapPre (addrWord holder) 9 ∈ hashedBy usdc (did F.run) := by
      refine List.mem_filterMap.mpr ⟨.step nd.start, stepSeen, ?_⟩
      change (if RunsAs usdc nd.start.context = true then hashInput? nd.start else none) = _
      rw [ite_eq_left asHere]
      unfold hashInput?
      change (match nd.start.getOp, nd.start.state.stack with
        | some (.next (.plain .keccak256)), i :: sz :: _ =>
          some (nd.start.state.memory.read i.toNat sz.toNat).1
        | _, _ => none) = _
      rw [show nd.start.getOp = some (.next (.plain .keccak256)) from hop, hst]
      exact congrArg some readEq
    have refs : (mapPre (addrWord holder) 9, 0) ∈ usdcFrameRefs F := by
      unfold usdcFrameRefs
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·, 0)) hashed))
    obtain ⟨hs', hm', hw'⟩ := step_keccak256 hst run
    change _ = (nd.start.state.memory.read 0 64).1.keccak :: rest at hs'
    rw [readEq] at hs'
    obtain ⟨stores, effect⟩ := k _ tail ((parentNext_context next).1.trans hc) hs'
      (fun j => (hm' j).trans (hm j)) (hw'.trans hw) refs (loc.next next)
    exact ⟨SpineStep.step hop rfl (by intro h; cases h) next stores, effect⟩

private def encodedMask : U256 := Nat.toU256 (2 ^ 160 - 1)

private theorem twice_mask (a : Address) : encodedMask &&& (encodedMask &&& a.toU256) = a.toU256 := by
  rw [WordBits.U256.and_comm encodedMask a.toU256]
  change encodedMask &&& (a.toU256 &&& Nat.toU256 (2 ^ 160 - 1)) = _
  rw [Address.toU256_and_mask160, WordBits.U256.and_comm]
  exact Address.toU256_and_mask160 a

private theorem transfer_after_credit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount credit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_26fa_c31 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      credit :: target.toU256 :: ctx.caller.toU256 :: 0 :: amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    TransferReturns F (fun returned => V1BalanceStore target credit.toNat w returned.start.state.world ∧
      (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F) nd endN := by
  dsimp only [t_26fa_c31] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine transfer_hash hs hc asUsdc hst hm hw (v1MappingInput mem target) ?_
  intro nx hs hc hst hm hw hash
  step_spine_all
  refine transfer_store hs hc asUsdc (v1BalanceKey_toNat target) hash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨post, hw⟩ : ∃ post, nx.start.state.world = post := ⟨_, rfl⟩
  rw [hw] at store
  step_spine_all
  refine transfer_log hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_ret hs hc hst hm hw ?_
  intro resumed ended _ _ _ hw _
  refine ⟨fun after => after _ ended, ?_⟩
  intro mid same
  cases Option.some.inj (ended.symm.trans same)
  exact ⟨hw.symm ▸ store, hash⟩

private theorem transfer_after_debit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount debit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_2665_c31 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      debit :: target.toU256 :: ctx.caller.toU256 :: 0 :: amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (less : debit.toNat + amount.toNat = usdcWord w ctx.caller) :
    TransferReturns F (fun returned =>
      V1TransferEffect F w returned.start.state.world ctx.caller target amount.toNat) nd endN := by
  dsimp only [t_2665_c31] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine transfer_hash hs hc asUsdc hst hm hw (v1MappingInput mem ctx.caller) ?_
  intro nx hs hc hst hm hw sourceHash
  step_spine_all
  refine transfer_store hs hc asUsdc (v1BalanceKey_toNat ctx.caller) sourceHash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨mid, hw⟩ : ∃ mid, nx.start.state.world = mid := ⟨_, rfl⟩
  rw [hw] at store
  iterate 20 step_spine
  let m := (mem.write 0 ctx.caller.toU256.toBytes).write 32 (9 : U256).toBytes
  change Memory.ByteEq _ ((m.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine transfer_hash hs hc asUsdc hst hm hw (v1MappingInput m target) ?_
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
  exact ⟨⟨mid, _, _, store, second, less, more⟩, sourceHash, targetHash⟩

private theorem transfer_before_debit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_2613_c31 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      target.toU256 :: ctx.caller.toU256 :: 0 :: amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    TransferReturns F (fun returned =>
      V1TransferEffect F w returned.start.state.world ctx.caller target amount.toNat) nd endN := by
  dsimp only [t_2613_c31] at hs
  iterate 20 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine transfer_hash hs hc asUsdc hst hm hw (v1MappingInput mem ctx.caller) ?_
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
  suffices walk : TransferReturns F (fun returned =>
      V1TransferEffect F w returned.start.state.world ctx.caller target amount.toNat) nd endN from
    walk loc
  dsimp only [t_24ab_c31] at hs
  step_spine_all
  refine transfer_exp hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_24c5_c31] at hs
    step_spine_all
    exact transfer_revert hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_24c9_c31] at hs
    step_spine_all
    refine transfer_exp hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_2525_c31] at hs
      step_spine_all
      exact transfer_revert hs
    · intro nx _ hs hc hst hm hw
      dsimp only [t_2529_c31] at hs
      step_spine_all
      refine transfer_exp hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      step_spine_all
      refine cpsPre_branch hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_2585_c31] at hs
        step_spine_all
        exact transfer_revert hs
      · intro nx _ hs hc hst hm hw
        dsimp only [t_2589_c31] at hs
        step_spine_all
        refine cpsPre_branch hs hc hst hm hw ?_ ?_
        · intro nx _ hs hc hst hm hw
          dsimp only [t_25c1_c31] at hs
          step_spine_all
          exact transfer_revert hs
        · intro nx _ hs hc hst hm hw
          dsimp only [t_25c5_c31] at hs
          step_spine_all
          refine cpsPre_branch hs hc hst hm hw ?_ ?_
          · intro nx _ hs hc hst hm hw
            dsimp only [t_260f_c31] at hs
            step_spine_all
            exact transfer_revert hs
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

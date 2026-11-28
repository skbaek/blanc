import Blanc.Lift.AbsSound
import Blanc.Lift.UniswapV4.PoolManager.SwapPoolTrace

/-! # The manager's protocol fee write on return from Pool.swap -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

private theorem feeScratchAddress (x : U256) : mask160W.and x = x.toAddress.toU256 := by
  exact (U256.and_comm mask160W x).trans (mask160_and_toAddress_toU256 x)

private theorem fee_preimage (currency : U256) :
    (mask160W.and currency).toBytes ++ (Bytes.toU256 [1]).toBytes = V4.feesPre currency.toAddress := by
  rw [feeScratchAddress]
  rfl

/-- The nonzero protocol branch hashes the input currency and mapping slot one before
every subsequent call or finish in the same frame. -/
theorem swapProtocol_hashedBefore {nd : Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {currency protocol f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : U256}
    {rest : List U256} (hs : SFunc.RunSpine cert nd t_07d3_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = currency :: protocol :: f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 ::
      f8 :: f9 :: f10 :: f11 :: f12 :: Bytes.toU256 [32] :: rest) (hm : nd.start.state.memory.ByteEq M) :
    SpineSegH (NodeOb.hashedBefore (V4.feesPre currency.toAddress)) (fun _ _ => True) [] nd none := by
  dsimp only [t_07d3_c236] at hs
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx M1 hs hc hst hm first => ?_
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx M2 hs hc hst hm second => ?_
  step_h_nom_all
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  apply SpineSegH.hashedBefore_of_mem
  rw [scratch_pair_bytes first second, fee_preimage]
  exact List.mem_singleton_self _

/-- The mapping word wraps modulo 2^256. Every other manager word, every
other account, and all transient storage retain their values. -/
structure SwapProtocolCredit (ctx : CallContext) (currency amount : U256) (W W' : World) : Prop where
  accrued : sget W' ctx.recipient (keccakTwoWords currency.toAddress.toU256 1) =
    sget W ctx.recipient (keccakTwoWords currency.toAddress.toU256 1) + amount
  frame : WorldKeeps ctx.recipient [keccakTwoWords currency.toAddress.toU256 1] W W'
  unchanged : amount = 0 → W' = W

private theorem protocol_store {F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node} {f : SFunc}
    {ctx : CallContext} {M : Memory} {W : World} {currency amount : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.next (.plain .sstore) f) endN) (hc : nd.start.context = ctx)
    (hst : let slot := keccakTwoWords currency.toAddress.toU256 1
      nd.start.state.stack = slot :: (sget W ctx.recipient slot + amount) :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (nonzero : amount ≠ 0)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → SwapProtocolCredit ctx currency amount W nx.start.state.world →
      BeforeBoundary F m G nx endN) : BeforeBoundary F m G nd endN := by
  cases hs with
  | next hop run hn _ tail =>
    obtain ⟨stack, mem, tr, val, other, accounts, _⟩ := step_sstore_world hst run
    rw [hc] at val other accounts
    rw [hw] at tr other accounts
    have pre := QuietPrefix.step hn (show OpQuiet nd.start.getOp = true from
      (show nd.start.getOp = some (.next (.plain .sstore)) from hop) ▸ rfl)
    intro loc ahead bound
    exact k _ tail ((Blanc.Lift.parentNext_context hn).1.trans hc) stack (mem ▸ hm)
      ⟨val, ⟨tr, accounts, fun j hj => other j (fun eq => hj (List.mem_singleton.mpr eq))⟩,
       fun eq => (nonzero eq).elim⟩
      (pre.suffix.trans loc) (pre.boundary ahead bound) bound


/-- The internal return and the outer arguments that the caller still holds on its stack. -/
structure SwapCallerResult where
  resultPtr : U256
  fee : U256
  protocol : U256
  delta : U256
  poolId : U256
  params : U256
  currency : U256
  dataOff : U256
  dataLen : U256
  beforeDelta : U256
  keyPtr : U256
  hookPtr : U256
  rest : List U256

def SwapCallerResult.stack (a : SwapCallerResult) : List U256 :=
  a.resultPtr :: a.fee :: a.protocol :: a.delta :: a.poolId :: Bytes.toU256 [255,255,255] ::
    a.params :: a.currency :: a.dataOff :: a.dataLen :: a.beforeDelta :: Bytes.toU256 [0x07,0x8f] ::
    a.keyPtr :: Bytes.toU256 [0x07,0xa2] :: a.hookPtr :: Bytes.toU256 [32] :: a.rest

def SwapCallerResult.eventStack (a : SwapCallerResult) : List U256 :=
  a.fee :: Bytes.toU256 [255,255,255] :: a.poolId :: a.resultPtr :: a.params :: a.delta ::
    a.dataOff :: a.dataLen :: a.beforeDelta :: Bytes.toU256 [0x07,0x8f] :: a.keyPtr ::
    Bytes.toU256 [0x07,0xa2] :: a.hookPtr :: Bytes.toU256 [32] :: a.rest

/-- Between the pool return and the event block the manager either skips a zero
protocol share or adds the returned share to this currency's accrued-fee word. -/
theorem swapProtocol_record {F m nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {a : SwapCallerResult} {G : Prop}
    (hs : SFunc.RunSpine cert nd t_06db_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a.stack) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ event x y N, SFunc.RunSpine cert event t_06e6_c7 none → event.start.context = ctx →
      event.start.state.stack = x :: y :: a.eventStack → event.start.state.memory.ByteEq N →
      (∀ j, 64 ≤ j → N.byteAt j = M.byteAt j) → SwapProtocolCredit ctx a.currency a.protocol W event.start.state.world →
      (a.protocol ≠ 0 → V4.feesPre a.currency.toAddress ∈ V4.Proof.segPreN F m) →
      BeforeBoundary F m G event none) : BeforeBoundary F m G nd none := by
  dsimp only [t_06db_c236] at hs
  dsimp only [SwapCallerResult.stack] at hst
  step_spine_all
  try norm_stack hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx zero run cx st mem world
    refine k nx _ _ M run cx st mem (fun _ _ => rfl) ?_ (fun nz => (nz zero).elim)
    rw [world, zero]
    exact ⟨(U256.add_zero _).symm, .refl _ _ _, fun _ => rfl⟩
  · intro nx nz hs hc hst hm hw loc ahead bound
    have traced := swapProtocol_hashedBefore hs hc hst hm
    have seen := observedHash_mem_segment traced.spineHist (loc.subset (spine_self_mem nx)) ahead bound
    dsimp only [t_07d3_c236] at hs
    refine (show BeforeBoundary F m G nx none from ?_) loc ahead bound
    step_spine_all
    try norm_stack hst
    refine protocol_store (F := F) (m := m) (G := G) (currency := a.currency) (amount := a.protocol)
      (rest := a.eventStack) hs hc ?_ hm hw nz ?_
    · have hash := keccak_scratch (m1 := M) (a := mask160W.and a.currency) (b := Bytes.toU256 [1])
        (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)
      let scratch := (M.write 0 (mask160W.and a.currency).toBytes).write 32 (Bytes.toU256 [1]).toBytes
      let digest := keccakBytes (scratch.read 0 64).1
      have eq : digest = keccakTwoWords a.currency.toAddress.toU256 1 :=
        hash.trans (congrArg (fun x => keccakTwoWords x 1) (feeScratchAddress a.currency))
      change _ = digest :: (sget W ctx.recipient digest + a.protocol) :: a.eventStack at hst
      simpa only [eq] using hst
    · intro nx hs hc hst hm credit
      have hw : nx.start.state.world = nx.start.state.world := rfl
      cases hs with
      | next hop run hn _ hs =>
        obtain ⟨copied, mem, world⟩ := Blanc.Lift.Abs.step_shuffle (row := { shuffle := some (.dup 14) }) rfl rfl run
        obtain ⟨x, _, stack⟩ := Option.map_eq_some_iff.mp copied
        rw [hst] at stack
        have cx := (Blanc.Lift.parentNext_context hn).1.trans hc
        apply SpineStep.step (R := BeforeBoundary F m G) hop rfl (by intro h; cases h) hn
        have hst := stack.symm
        have hm := fun j => (congrArg (fun v => v.byteAt j) mem).trans (hm j)
        have hc := cx
        have hw := world.1
        step_spine_all
        try norm_stack hst
        refine cpsStep_jump (R := BeforeBoundary F m G) (f := t_06e6_c7) rfl hs hc hst hm hw ?_
        intro event run cx st mem world
        refine k event _ _ _ run cx st mem ?_ (world ▸ credit) (fun _ => seen)
        exact scratch_agree (Memory.ByteEq.refl M) (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)


end Blanc.Lift.UniswapV4.PoolManager

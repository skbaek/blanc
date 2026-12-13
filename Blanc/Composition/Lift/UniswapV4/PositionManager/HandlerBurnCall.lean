import Blanc.Lift.UniswapV4.TickWord
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerCallEncoding

/-! # The burn's call to the manager's `modifyLiquidity`

Row B2f of goal `blanc-uniswap-line-v1`. After solmate's `_burn` (`0x425f`), a burn whose position
holds liquidity (`liq ≠ 0`) removes it: it allocates the four parameter words `P` (tick bounds,
the negated liquidity, the salt = the token id), writes the selector `0x5a6bcfda` at the free
pointer `Q₀ = P + 0x80`, encodes the pool key, the parameters and the hook data after it
(`0x43f9`, `0x444a`, `0x23c0`), and calls the manager at `0x433d`; then it decodes the two
returned deltas and checks them against the caller's minima (`0x50b0`, `0x50ed`), and goes on at
`0x4267`, as a burn without liquidity does at once.

`burnLiquidity` walks this stretch. The call's data carries the selector of
`modifyLiquidity` and the token as its ninth word (the salt), by the write chain: every write
after the selector lies at or above `Q₀ + 4`, and every write after the salt's word lies at or
above its end. The shared encoder also carries the pool key and both ticks from the guard.
The hook data has a length bound (`x4 < 2^64`, which the
action's decoder gives). The call is not static, so from it on the walk keeps only that it lies
after the check's node (`EAhead`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn TailKit
open HandlerModifyCall

/-! ### The walk -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **How `W` relates to `W0` across the burn's liquidity call (`0x425f` to `0x4267`)**: either no
external call ran (`liq = 0`, so `W = W0`), or one successful `CALL` to `V4.manager`'s
`modifyLiquidity` took the world from `W0` to `W`. -/
def BurnLiquidityWorld (F : Frame.Run.Node) (W0 W : World) : Prop :=
  W = W0 ∨
    ∃ c c' s, c ∈ Frame.Run.spine F.run ∧ c.parentNext = some c' ∧
      c.start.state.world = W0 ∧ nodeSpawn c = some s ∧
      s.child.message.context.recipient = V4.manager ∧
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity ∧
      (∃ out gl mt sub tr, s.result = .ok (.success out gl mt c'.start.state.world sub tr)) ∧
      W = c'.start.state.world

private theorem callETrack {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
      ∀ s, nodeSpawn nd = some s → s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 →
        C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), nd ∈ Frame.Run.spine F.run →
      nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) →
      nd.parentNext = some nx → SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → EAhead F g S C nx endN) :
    SAhead F g S C nd endN := by
  intro loc pre
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := (message_step_spawn_eq_of_call hst (hc ▸ hn) actual).2.2.2.2.2.1
    exact atNode loc pre s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.call_run_effects hst step
    exact k nx flag bytes (loc.subset pre.mem) hop next tail ((parentNext_context next).1.trans hc)
      stack len (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))
      loc (spine_mem_spine_trans pre.mem (mem_spine_of_parentNext next))

/-- **The burn from `0x425f` to `0x4267`.** With liquidity, it calls the manager once (at
`0x433d`), with the selector of `modifyLiquidity` and the token `x0` as the ninth word, from the
check's node with only static calls between (`hCall` turns that into `C`); every other node
neither stores nor spawns. It goes on at `0x4267` with a valid free-memory pointer, after the
check's node. `len` (the hook data's length is below `2^64`) is the action decoder's. -/
theorem burnLiquidityExact (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {x4 p1 tl x1 x2 x3 o info liq tu x0 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      s.child.message.context.recipient = V4.manager → liq ≠ 0 →
      s.child.message.context.calldata =
        posmCall (word F.start.context g.start.state.world) x0 (0 - liq)
          (F.start.context.calldata.sliceD x3.toNat x4.toNat 0) → C x s)
    (pos : BurnPositionAt F g x0 M p1 tl info tu)
    (len : x4.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_425f_c317 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
      ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (a0 a1 a2 a3 a4 a5 a6 b : U256) (M' : Memory), SFunc.RunPrefix cert nx t_4267_c44 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: o :: info :: liq :: b :: x0 ::
        ret :: rest →
      nx.start.state.memory.ByteEq M' → FmpOk M' → BurnLiquidityWorld F W nx.start.state.world →
      EAhead F g S C nx ek) :
    SAhead F g S C nd ek := by
  dsimp only [t_425f_c317] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact (k nx _ _ _ _ _ _ _ _ _ hs hc hst hm fmp (Or.inl hw)).sahead
  intro nx nz hs hc hst hm hw
  clear * - rules hCall pos len fmp hs hc hst hm hw k nz
  show SAhead F g S C nx ek
  dsimp only [t_4291_c317] at hs
  step_spine_all
  simp only [List.set] at hst
  clear * - rules hCall pos len fmp hs hc hst hm hw k nz
  refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_507e_c294] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_5087_c294] at hs
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear * - rules hCall pos len fmp hs hc hst hm hw k nz
  show SAhead F g S C mid ek
  dsimp only [t_42ac_c317] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_3e06_c150] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2bd1_c150] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[220]? = some t_2b92_c220 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c220] at hs
    step_spine_all
    exact SAhead.drop (Ahead.last hs)
  intro nx _ hs hc hst hm hw
  dsimp only [t_3e2e_c150] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear * - rules hCall pos len fmp hs hc hst hm hw k nz
  show SAhead F g S C mid ek
  generalize hneg : Bytes.toU256 [] - liq = neg at hst
  dsimp only [t_42b1_c317] at hs
  step_spine_all
  simp only [List.set] at hst
  clear * - nz hneg rules hCall pos len fmp hs hc hst hm hw k
  obtain ⟨lo, hi⟩ := fmp
  generalize hP : M.wordAt 0x40 = P at lo hi
  refine SAhead.enterCall (show cert.prog[309]? = some t_2409_c309 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_2409_c309] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hP] at hst
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid Q0 same hc hst hm hw above bound eq
  have hQ := alloc_four_words above eq
  have hs := cont' mid same
  clear cont' same eq above
  show SAhead F g S C mid ek'
  dsimp only [t_02b5_c309] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  obtain ⟨M1, hm, e40, e1⟩ : ∃ M1, mid.start.state.memory.ByteEq M1 ∧ M1.wordAt 0x40 = Q0 ∧
      (KeyBelow M p1 → keyAt M1 p1 = keyAt M p1) :=
    ⟨_, hm, Memory.wordAt_write_self _ _ _, fun kb => keyAt_write _ kb.1 (Or.inr (by decide))⟩
  clear * - nz hneg rules hCall pos len hs hc hst hm hw k lo hi hQ bound e40 e1 hP
  show SAhead F g S C mid ek
  dsimp only [t_42bd_c317] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_jump (show cert.prog[321]? = some t_42c7_c321 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_42c7_c321] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[326]? = some t_42d1_c326 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_42d1_c326] at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  fmp_simp at hst
  fmp_simp at hm
  rw [e40] at hst hm
  rw [pos.lower, pos.upper] at hm
  -- Burn extends each tick once more than increase and decrease before writing it.
  have twice (x : U256) : (Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend x) =
      (Bytes.toU256 [2]).signextend x := V4.signextend_two_idem x
  rw [twice, twice] at hm
  simp only [List.set] at hst
  obtain ⟨M4, hm, pk, lq, tp, e4⟩ := preparedPacket (info := info) (neg := neg) (tok := x0)
    lo hi hQ e40 e1 hP hm
  clear * - nz hneg rules hCall pos len hs hc hst hm hw k lo hi hQ bound pk lq tp e4 hP
  refine SAhead.enterCall (show cert.prog[310]? = some t_43f9_c310 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine encode310 len lo hi hQ bound pk lq tp e4 hP hs hc hst hm hw ?_
  intro mid E M10 same hc hst hm hw facts f1
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_430e_c326] at hs
  step_spine_all
  clear * - nz hneg rules hCall pos hs hc hst hm hw k lo hi hQ bound facts f1
  apply cpsPre_gas hs hc hst hm hw
  intro cNode _ hs hc hst hm hw
  show SAhead F g S C cNode ek
  have callMem := hm
  have callStack := hst
  have callCtx := hc
  have callWorld := hw
  refine callETrack (rules ▸ rfl) hs hc hst hm ?_ ?_
  · intro loc pre s sp data
    obtain ⟨sel, _, salt, _, _, _, _, key, full, read⟩ := facts _ data
    have hop : cNode.start.getOp = some (.next (.message .call)) := by
      cases hs with
      | cut op _ => exact op
      | next op _ _ _ _ => exact op
    obtain ⟨_, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have target := (message_step_spawn_eq_of_call hst (hc ▸ rules) actual).2.2.2.1
    refine hCall cNode s loc pre sp sel salt (target.trans (by decide +kernel)) nz ?_
    subst neg
    rw [full, read ⟨pos.low, pos.high⟩, keyAt_posKeyMem pos.key, pos.record]
    rfl
  intro cNext flag bytes cInF cHop cNextStep hs hc hst _ hm
  have cRetStack := hst
  have hw : cNext.start.state.world = cNext.start.state.world := rfl
  have f1 := f1 bytes
  obtain ⟨M11, hm, f1⟩ : ∃ M11, cNext.start.state.memory.ByteEq M11 ∧ FmpOk M11 := ⟨_, hm, f1⟩
  have q80 : 0x80 ≤ Q0.toNat := by omega
  clear * - hs hc hst hm hw k f1 q80 cInF cHop cNextStep callMem callStack callCtx callWorld cRetStack rules facts
  show EAhead F g S C cNext ek
  step_spine_all
  clear * - hs hc hst hm hw k f1 q80 cInF cHop cNextStep callMem callStack callCtx callWorld cRetStack rules facts
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13c9_c326] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[329]? = some t_23fe_c329 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact EAhead.drop (hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel))
  intro nx flagHz hs hc hst hm hw
  have flagNz : flag ≠ 0 := fun h => by rw [h] at flagHz; exact absurd flagHz (by decide)
  have bridged : BurnLiquidityWorld F W cNext.start.state.world := by
    obtain ⟨sp, hsp, -, -, hrec, -, hcd, -, gl, mt, sub, tr, hok⟩ :=
      callNode_success cHop cNextStep (callCtx ▸ rules) callStack cRetStack flagNz
    obtain ⟨sel, -⟩ := facts sp.child.message.context.calldata
      (hcd.trans (Memory.read_eq_of_agreeOn (callMem.agreeOn _ _)))
    have hmgr : sp.child.message.context.recipient = V4.manager := by
      rw [hrec]
      decide +kernel
    exact Or.inr ⟨cNode, cNext, sp, cInF, cNextStep, callWorld, hsp, hmgr,
      sel, ⟨_, gl, mt, sub, tr, hok⟩, rfl⟩
  clear cInF cHop cNextStep callMem callStack callCtx callWorld cRetStack rules facts flagHz flagNz
  dsimp only [t_4344_c326] at hs
  show EAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    simp only [List.set] at hst
    exact tail434c hs hc hst hm hw (fun nx _ _ _ _ _ _ _ _ hs hc hst hm hw' =>
      k nx _ _ _ _ _ _ _ _ _ hs hc hst hm f1 (hw' ▸ bridged))
  intro nx _ hs hc hst hm hw
  clear * - hs hc hst hm hw k f1 q80 bridged
  simp only [List.set] at hst
  dsimp only [t_436e_c326] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show EAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear * - hs hc hst hm hw k f1 q80 bridged
    simp only [List.set] at hst
    dsimp only [t_4389_c326] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine allocE hs hc hst hm hw ?_
    intro mid n same hc hst hm hw above bound
    have hs := cont mid same
    obtain ⟨M12, hm, f2⟩ : ∃ M12, mid.start.state.memory.ByteEq M12 ∧ FmpOk M12 :=
      ⟨_, hm, FmpOk.set (by omega) bound⟩
    clear * - hs hc hst hm hw k f2 bridged
    show EAhead F g S C mid ek
    dsimp only [t_4393_c326] at hs
    step_spine_all
    refine EAhead.enterCall (show cert.prog[311]? = some t_43e3_c311 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine decode311 hs hc hst hm hw ?_
    intro mid v1 v2 same hc hst hm hw
    have hs := cont mid same
    show EAhead F g S C mid ek
    dsimp only [t_439b_c326] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[46]? = some t_434c_c46 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    simp only [List.set] at hst
    exact tail434c hs hc hst hm hw (fun nx _ _ _ _ _ _ _ _ hs hc hst hm hw' =>
      k nx _ _ _ _ _ _ _ _ _ hs hc hst hm f2 (hw' ▸ bridged))
  intro nx _ hs hc hst hm hw
  clear * - hs hc hst hm hw k f1 q80 bridged
  simp only [List.set] at hst
  dsimp only [t_43a7_c326] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show EAhead F g S C nx ek
  step_spine_all
  refine EAhead.enterCall (show cert.prog[312]? = some t_4389_c312 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_4389_c312] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
  refine allocE hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound
  have hs := cont' mid same
  obtain ⟨M12, hm, f2⟩ : ∃ M12, mid.start.state.memory.ByteEq M12 ∧ FmpOk M12 :=
    ⟨_, hm, FmpOk.set (by omega) bound⟩
  clear * - hs hc hst hm hw k f2 cont bridged
  show EAhead F g S C mid ek'
  dsimp only [t_4393_c312] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[311]? = some t_43e3_c311 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine decode311 hs hc hst hm hw ?_
  intro mid v1 v2 same hc hst hm hw
  have hs := cont mid same
  show EAhead F g S C mid ek
  dsimp only [t_439b_c326] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[46]? = some t_434c_c46 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  simp only [List.set] at hst
  exact tail434c hs hc hst hm hw (fun nx _ _ _ _ _ _ _ _ hs hc hst hm hw' =>
    k nx _ _ _ _ _ _ _ _ _ hs hc hst hm f2 (hw' ▸ bridged))

/-- The position-only walk forgets the manager's exact change. -/
theorem burnLiquidity (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {x4 p1 tl x1 x2 x3 o info liq tu x0 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      (∃ change hook, s.child.message.context.calldata =
        posmCall (word F.start.context g.start.state.world) x0 change hook ∧
        KeyHashed F g.start.state.world x0) → C x s)
    (pos : BurnPositionAt F g x0 M p1 tl info tu)
    (len : x4.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_425f_c317 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x4 :: p1 :: tl :: x1 :: x2 :: x3 :: o :: info :: liq :: tu :: x0 ::
      ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (a0 a1 a2 a3 a4 a5 a6 b : U256) (M' : Memory), SFunc.RunPrefix cert nx t_4267_c44 ek →
      nx.start.context = F.start.context →
      nx.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: o :: info :: liq :: b :: x0 ::
        ret :: rest →
      nx.start.state.memory.ByteEq M' → FmpOk M' → BurnLiquidityWorld F W nx.start.state.world →
      EAhead F g S C nx ek) :
    SAhead F g S C nd ek :=
  burnLiquidityExact rules (fun x s loc pre sp sel salt _ _ bytes =>
    hCall x s loc pre sp sel salt ⟨_, _, bytes, pos.seen⟩) pos len fmp hs hc hst hm hw k

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall

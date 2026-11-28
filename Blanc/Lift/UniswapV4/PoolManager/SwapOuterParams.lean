import Blanc.Lift.UniswapV4.PoolManager.SwapPoolTrace

/-! # The outer swap prepares the five words passed to Pool.swap -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.CL

/-- The ABI struct written by the caller for Pool.swap. -/
def outerSwapMemory (M : Memory) (ptr amount spacing direction limit fee : U256) : Memory :=
  let m := M.write ptr.toNat amount.toBytes
  let m := m.write (ptr + Bytes.toU256 [32]).toNat spacing.toBytes
  let m := m.write (ptr + Bytes.toU256 [64]).toNat direction.toBytes
  let m := m.write (ptr + Bytes.toU256 [96]).toNat limit.toBytes
  m.write (ptr + Bytes.toU256 [128]).toNat ((Bytes.toU256 [255,255,255]).and fee).toBytes

/-- The input currency selected by the direction word in the original public swap parameters. -/
def outerInputCurrency (M : Memory) (keyPtr original : U256) : U256 :=
  (if M.wordAt original.toNat ≠ 0 then M.wordAt keyPtr.toNat
   else M.wordAt (keyPtr + Bytes.toU256 [32]).toNat).and mask160W

/-- The exact call to c154 after writing the effective amount, spacing, direction, price
limit and fee override. The selected input currency remains in the outer caller's stack. -/
theorem outerSwap_prepareStep {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {amount spacing dir limit fee base w6 w7 w8 ptr keyPtr w11 w12 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_0685_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = amount :: spacing :: dir :: limit :: fee :: base :: w6 :: w7 ::
      w8 :: ptr :: keyPtr :: w11 :: w12 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let N := outerSwapMemory M ptr amount spacing dir limit fee
      ∀ nx, SFunc.RunSpine cert nx (.callNext 154 t_06db_c236) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x49,0x59] :: base :: ptr :: Bytes.toU256 [0x06,0xdb] ::
        w11 :: Bytes.toU256 [255,255,255] :: original :: outerInputCurrency N keyPtr original :: w6 :: w7 :: w8 ::
        Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: w12 :: Bytes.toU256 [32] :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  let N := outerSwapMemory M ptr amount spacing dir limit fee
  dsimp only [t_0685_c236] at hs
  step_spine_all
  norm_stack hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    dsimp only [t_06be_c236] at hs
    step_spine_all
    norm_stack hst
    refine k nx hs hc ?_ hm hw
    have hd : N.wordAt original.toNat ≠ 0 := (flag_eq_zero _).mp hz
    rw [outerInputCurrency, ite_eq_left hd]
    exact hst
  · intro nx hn hs hc hst hm hw
    dsimp only [t_0800_c236] at hs
    step_spine_all
    norm_stack hst
    refine k nx hs hc ?_ hm hw
    have hd : N.wordAt original.toNat = 0 := (flag_ne_zero _).mp hn
    rw [outerInputCurrency, ite_eq_right (not_not_intro hd)]
    exact hst

/-- The store-segment specialization of the caller's preparation walk. -/
theorem outerSwap_prepare [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World} {P Q : Frame.Run.Node → Prop}
    {amount spacing dir limit fee base w6 w7 w8 ptr keyPtr w11 w12 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_0685_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = amount :: spacing :: dir :: limit :: fee :: base :: w6 :: w7 ::
      w8 :: ptr :: keyPtr :: w11 :: w12 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let N := outerSwapMemory M ptr amount spacing dir limit fee
      ∀ nx, SFunc.RunSpine cert nx (.callNext 154 t_06db_c236) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x49,0x59] :: base :: ptr :: Bytes.toU256 [0x06,0xdb] ::
        w11 :: Bytes.toU256 [255,255,255] :: original :: outerInputCurrency N keyPtr original :: w6 :: w7 :: w8 ::
        Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: w12 :: Bytes.toU256 [32] :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN :=
  outerSwap_prepareStep hs hc hst hm hw k

/-- Reading the populated struct recovers the effective model parameters and tick spacing.
All words already allocated below the struct retain their values, including the free pointer. -/
theorem outerSwapMemory_reads {M : Memory} {ptr amount spacing dir limit fee : U256}
    (fit : ptr.toNat + 160 < 2^64) :
    let N := outerSwapMemory M ptr amount spacing dir limit fee
    swapEntryParams N ptr = ⟨amount.toInt, decide (dir ≠ 0), limit.toNat % 2^160, fee.toNat % 2^24⟩ ∧
      N.wordAt (ptr.toNat + 32) = spacing ∧ ∀ j, j + 32 ≤ ptr.toNat → N.wordAt j = M.wordAt j := by
  have a32 := addrB (p := ptr) (bs := [32]) (n := 32) (by decide) (by omega)
  have a64 := addrB (p := ptr) (bs := [64]) (n := 64) (by decide) (by omega)
  have a96 := addrB (p := ptr) (bs := [96]) (n := 96) (by decide) (by omega)
  have a128 := addrB (p := ptr) (bs := [128]) (n := 128) (by decide) (by omega)
  have feeWord : ((Bytes.toU256 [255,255,255]).and fee).toNat = fee.toNat % 2^24 := by
    rw [U256.toNat_and, Nat.and_comm, show (Bytes.toU256 [255,255,255]).toNat = 2^24 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  dsimp only [outerSwapMemory, swapEntryParams]
  rw [a32, a64, a96, a128]
  refine ⟨?_, ?_, fun j hj => ?_⟩ <;>
    simp (disch := omega) only [Memory.wordAt_write_self, wordAt_write_ne, feeWord]


private theorem alloc160_fits {ptr : U256}
    (lo : ptr.toNat ≤ (ptr + Nat.toU256 160).toNat)
    (hi : (ptr + Nat.toU256 160).toNat < 2^64) : ptr.toNat + 160 < 2^64 := by
  rw [toNat_add_toU256 _ (by decide)] at lo hi
  have := U256.toNat_lt ptr
  omega

/-- The instructions between the hook return and the parameter allocation. -/
theorem outerSwap_toAllocator {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {fee w1 amount w3 w4 base limitPtr keyPtr w8 w9 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_064e_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      fee :: w1 :: amount :: w3 :: w4 :: base :: limitPtr :: keyPtr :: w8 :: w9 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let ptr := M.wordAt 64
      let spacing := U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)
      let dir := ((M.wordAt original.toNat).eqCheck 0).eqCheck 0
      let limit := mask160W.and (M.wordAt limitPtr.toNat)
      ∀ nx, SFunc.RunSpine cert nx (.callNext 153 t_0685_c236) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x2e,0x12] :: ptr :: Bytes.toU256 [0x06,0x85] :: amount :: spacing :: dir :: limit :: fee :: base :: w3 :: w4 ::
        w1 :: ptr :: keyPtr :: w8 :: w9 :: original :: rest →
      nx.start.state.memory.ByteEq M →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  dsimp only [t_064e_c236] at hs
  step_spine_all
  norm_stack hst
  exact k _ hs hc hst hm hw

/-- On return from beforeSwap, the manager reads the caller's key and price limit, allocates
the internal parameter struct, and reaches the code that populates it. -/
theorem outerSwap_afterHook [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World} {P Q : Frame.Run.Node → Prop}
    {fee w1 amount w3 w4 base limitPtr keyPtr w8 w9 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_064e_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      fee :: w1 :: amount :: w3 :: w4 :: base :: limitPtr :: keyPtr :: w8 :: w9 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let ptr := M.wordAt 64
      let spacing := U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)
      let dir := ((M.wordAt original.toNat).eqCheck 0).eqCheck 0
      let limit := mask160W.and (M.wordAt limitPtr.toNat)
      ∀ nx, SFunc.RunSpine cert nx t_0685_c236 endN → nx.start.context = ctx →
      nx.start.state.stack = amount :: spacing :: dir :: limit :: fee :: base :: w3 :: w4 ::
        w1 :: ptr :: keyPtr :: w8 :: w9 :: original :: rest →
      nx.start.state.memory.ByteEq (M.write 64 (ptr + Nat.toU256 160).toBytes) →
      nx.start.state.world = W → ptr.toNat + 160 < 2^64 → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  let ptr := M.wordAt 64
  apply outerSwap_toAllocator hs hc hst hm hw
  dsimp only
  intro nx hs hc hst hm hw
  refine cpsW_callNext nw_ok hs hc hst hm hw
    (fun nx g ek hg hs hc hst hm => by
      rw [show cert.prog[153]? = some t_2e12_c153 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c153_spec hs hc hst hm)
    (fun _ mid _ _ _ _ _ _ hc hpost hw hs => ?_)
  obtain ⟨hst, hm, hlo, hhi⟩ := hpost
  refine k mid hs hc hst hm hw ?_
  exact alloc160_fits (ptr := ptr) hlo hhi

/-- Follow the 160-byte allocation while keeping a later segment boundary in scope. -/
theorem outerSwap_afterHookBoundary {F m : Frame.Run.Node} {G : Prop} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {fee w1 amount w3 w4 base limitPtr keyPtr w8 w9 original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_064e_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      fee :: w1 :: amount :: w3 :: w4 :: base :: limitPtr :: keyPtr :: w8 :: w9 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : let ptr := M.wordAt 64
      let spacing := U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)
      let dir := ((M.wordAt original.toNat).eqCheck 0).eqCheck 0
      let limit := mask160W.and (M.wordAt limitPtr.toNat)
      ∀ nx, SFunc.RunSpine cert nx t_0685_c236 endN → nx.start.context = ctx →
      nx.start.state.stack = amount :: spacing :: dir :: limit :: fee :: base :: w3 :: w4 ::
        w1 :: ptr :: keyPtr :: w8 :: w9 :: original :: rest →
      nx.start.state.memory.ByteEq (M.write 64 (ptr + Nat.toU256 160).toBytes) →
      nx.start.state.world = W → ptr.toNat + 160 < 2^64 → BeforeBoundary F m G nx endN) :
    BeforeBoundary F m G nd endN := by
  let ptr := M.wordAt 64
  apply outerSwap_toAllocator (R := BeforeBoundary F m G) hs hc hst hm hw
  dsimp only
  intro nx hs hc st hm hw
  apply BeforeBoundary.callNext (F := F) (m := m) (G := G) (entry := fun _ => false) (g := t_2e12_c153)
    (fun _ _ h _ => by cases h) rfl (by decide +kernel) hs
  intro inner mid d hn pb subrun cont
  have stack := pb.stack_eq
  rw [st, List.singleton_append] at stack
  have ctx := (parentNext_context hn).trans hc
  have mem : inner.start.state.memory.ByteEq M := fun j =>
    (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j)
  obtain ⟨st', mem', hlo, hhi⟩ := (c153_spec (P := fun _ => True) subrun ctx
    (List.cons.inj stack).2.symm mem).2 _ rfl
  have sameWorld := (subrun.world_eq_of_entry entriesNoWorldWrite_ok
    (k := 153) (by decide +kernel) (show cert.prog[153]? = some t_2e12_c153 from rfl)).trans (pb.world_eq.trans hw)
  refine k mid cont (subrun.end_context.1.trans ctx) st' mem' sameWorld ?_
  exact alloc160_fits (ptr := ptr) hlo hhi

/-- From the caller's allocated parameter record to its resumed execution after Pool.swap.
The amount, fee, direction and limit in the model are the values the caller writes. -/
theorem manager_outerSwap_prepared_located {origin F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {amount spacing dir limit fee w6 w7 w8 params keyPtr w11 w12 original : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (inside : origin ∈ Frame.Run.spine F.run)
    (hs : SFunc.RunSpine cert nd t_0685_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = amount :: spacing :: dir :: limit :: fee :: liftBase (V4.Proof.frameKey F) ::
      w6 :: w7 :: w8 :: params :: keyPtr :: w11 :: w12 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (lo : 96 ≤ params.toNat) (fit : params.toNat + 160 < 2^64)
    (free : M.wordAt 64 = params + Nat.toU256 160)
    (sp : wrapI 24 spacing.toNat = (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView W (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let N := outerSwapMemory M params amount spacing dir limit fee
    let tail := w11 :: Bytes.toU256 [255,255,255] :: original :: outerInputCurrency N keyPtr original ::
      w6 :: w7 :: w8 :: Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] ::
      w12 :: Bytes.toU256 [32] :: rest
    BeforeBoundary origin m (∃ (mid : Frame.Run.Node) (N' : Memory), SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = ctx ∧
      m ∈ Frame.Run.spine mid.run ∧ mid ∈ Frame.Run.spine origin.run ∧ N'.ByteEq N ∧
      swapEntryParams N' params = ⟨amount.toInt, decide (dir ≠ 0), limit.toNat % 2^160, fee.toNat % 2^24⟩ ∧
      SwapCallResult (S ++ V4.Proof.segPreN F m) W N' (V4.Proof.frameKey F) params
        (params + Nat.toU256 160) tail mid) nd endN := by
  intro N tail
  refine outerSwap_prepareStep hs hc hst hm hw ?_
  dsimp only
  intro nx run ctxEq stack mem world loc ahead boundary
  obtain ⟨paramsEq, spacingEq, lower⟩ := outerSwapMemory_reads
    (M := M) (amount := amount) (spacing := spacing) (dir := dir) (limit := limit) (fee := fee) fit
  have readEq := Memory.wordAt_eq_of_byteEq mem
  have freeEq := (readEq 64).trans ((lower 64 (by omega)).trans free)
  have spaceEq := (readEq (params.toNat + 32)).trans spacingEq
  have fits : params.toNat + 160 ≤ (params + Nat.toU256 160).toNat := by
    rw [U256.toNat_add_toU256_of_lt (by omega : params.toNat + 160 < 2^256)]
  obtain ⟨mid, cont, sameCtx, later, afterCall, result⟩ := manager_poolSwap_call_located hF hfin hsel
    (mem_spine_trans inside (loc.subset (spine_self_mem nx))) ahead boundary run (by simpa only [ctxEq] using ha)
    stack freeEq lo fits (by rw [spaceEq]; exact sp) (by rw [world]; exact sane) apart
  refine ⟨mid, _, cont, sameCtx.trans ctxEq, later, loc.subset afterCall, mem, ?_, by simpa only [world] using result⟩
  unfold swapEntryParams at paramsEq ⊢
  simpa only [readEq] using paramsEq

/-- The prepared return with its original public-frame boundary. -/
theorem manager_outerSwap_prepared {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {amount spacing dir limit fee w6 w7 w8 params keyPtr w11 w12 original : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hs : SFunc.RunSpine cert nd t_0685_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = amount :: spacing :: dir :: limit :: fee :: liftBase (V4.Proof.frameKey F) ::
      w6 :: w7 :: w8 :: params :: keyPtr :: w11 :: w12 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (lo : 96 ≤ params.toNat) (fit : params.toNat + 160 < 2^64)
    (free : M.wordAt 64 = params + Nat.toU256 160)
    (sp : wrapI 24 spacing.toNat = (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView W (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let N := outerSwapMemory M params amount spacing dir limit fee
    let tail := w11 :: Bytes.toU256 [255,255,255] :: original :: outerInputCurrency N keyPtr original ::
      w6 :: w7 :: w8 :: Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] ::
      w12 :: Bytes.toU256 [32] :: rest
    BeforeBoundary F m (∃ (mid : Frame.Run.Node) (N' : Memory), SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = ctx ∧
      m ∈ Frame.Run.spine mid.run ∧ N'.ByteEq N ∧
      swapEntryParams N' params = ⟨amount.toInt, decide (dir ≠ 0), limit.toNat % 2^160, fee.toNat % 2^24⟩ ∧
      SwapCallResult (S ++ V4.Proof.segPreN F m) W N' (V4.Proof.frameKey F) params
        (params + Nat.toU256 160) tail mid) nd endN := by
  intro N tail loc ahead bound
  obtain ⟨mid, mem, cont, cx, later, _, same, paramsEq, result⟩ :=
    manager_outerSwap_prepared_located hF hfin hsel (spine_self_mem F) hs hc hst hm hw ha lo fit free sp sane apart loc ahead bound
  exact ⟨mid, mem, cont, cx, later, same, paramsEq, result⟩



/-- The normalized ABI flag and masked price denote the same public swap parameters. -/
theorem beforeSwapWords (a d l fee : U256) :
    (⟨a.toInt, decide ((d.eqCheck 0).eqCheck 0 ≠ 0), (mask160W.and l).toNat % 2^160,
      fee.toNat % 2^24⟩ : SwapParams) =
    ⟨a.toInt, decide (d ≠ 0), l.toNat % 2^160, fee.toNat % 2^24⟩ := by
  simp only [U256.eqCheck_ne_zero_iff, U256.eqCheck_eq_zero_iff, U256.toNat_and,
    show mask160W.toNat = 2^160 - 1 by decide, Nat.and_comm (2^160 - 1),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- From the return of beforeSwap through the resumed Pool.swap caller, with the effective
amount and fee read off that return and the price, direction and spacing read from memory. -/
theorem manager_swap_after_beforeHook {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {fee w1 amount w3 w4 limitPtr keyPtr w8 w9 original : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hs : SFunc.RunSpine cert nd t_064e_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: w1 :: amount :: w3 :: w4 :: liftBase (V4.Proof.frameKey F) ::
      limitPtr :: keyPtr :: w8 :: w9 :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView W (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let key := V4.Proof.frameKey F
    let allPre := S ++ V4.Proof.segPreN F m
    let q : SwapParams := ⟨amount.toInt, decide (M.wordAt original.toNat ≠ 0),
      (M.wordAt limitPtr.toNat).toNat % 2^160, fee.toNat % 2^24⟩
    BeforeBoundary F m (∃ (mid : Frame.Run.Node) (res : SwapResult),
      SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = ctx ∧ m ∈ Frame.Run.spine mid.run ∧
      Blanc.CL.swap (V4.poolView W key) q = .ok res ∧
      V4.Proof.ViewAgreesOn allPre key (V4.poolView mid.start.state.world key) res.view ∧
      (∀ t, res.view.ticks t ≠ (V4.poolView W key).ticks t → V4.tickPre key t ∈ allPre) ∧
      SwapCoreFrame allPre key q W mid.start.state.world) nd endN := by
  intro key allPre q start mAhead isBoundary
  refine outerSwap_afterHookBoundary (F := F) (m := m) hs hc hst hm hw ?_ start mAhead isBoundary
  dsimp only
  intro entry run ctxEq stack mem world fit loc ahead boundary
  have free := Memory.wordAt_write_self M 64 (M.wordAt 64 + Nat.toU256 160)
  obtain ⟨mid, N, cont, cm, later, _, paramsEq, result⟩ :=
    manager_outerSwap_prepared hF hfin hsel run ctxEq stack mem world ha lo fit free sp sane apart loc ahead boundary
  obtain ⟨res, _, _, model, _, _, _, view, changed, frame, _⟩ := result
  have qEq : swapEntryParams N (M.wordAt 64) = q :=
    paramsEq.trans (beforeSwapWords amount (M.wordAt original.toNat) (M.wordAt limitPtr.toNat) fee)
  rw [qEq] at model frame
  exact ⟨mid, res, cont, cm, later, model, view, changed, frame⟩


end Blanc.Lift.UniswapV4.PoolManager

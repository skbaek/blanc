import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureTest

/-! # The permit handler's call to the signature library

The dynamic copy and its possible padding preserve the first argument
and the free pointer. A return from this handler passed the library test. -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress)

variable {F x y : Frame.Run.Node} {fork : Fork} {act : Action} {a : Address} {m : Memory}
  {b c d h j sel pad stop ptr src dst len : U256} {rest : List U256}

structure Arguments (ptr : U256) (a : Address) (m : Memory) : Prop where
  above : 128 ≤ ptr.toNat
  free : m.wordAt 64 = ptr
  owner : (m.wordAt (ptr.toNat + 4)).toAddress = a

theorem Arguments.keep {i : Nat} (ok : Arguments ptr a m) (v : U256) (past : ptr.toNat + 36 ≤ i) :
    Arguments ptr a (m.write i v.toBytes) := by
  have low := ok.above
  refine ⟨low, ?_, ?_⟩
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), ok.free]
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), ok.owner]

open SolcPush

def Resume.callSite (k : Resume) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain .gas)
    (.next (.message .delegatecall) (afterDelegate k)))))

def Resume.send (k : Resume) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain (.swap 4)) (.next (.plain .pop)
    (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop)
    (.next (byte 32) (.next (byte 64) (.next (.plain .mload) (.next (.plain (.dup 0))
    (.next (.plain (.dup 3)) (.next (.plain .sub) (.next (.plain (.dup 1))
    (.next (.plain (.dup 6)) (.next (.plain (.dup 0)) (.next (.plain .extcodesize)
    (.next (.plain .iszero) (.next (.plain (.dup 0)) (.next (.plain .iszero)
    (.next (tag (k.pick (0x48,0xac) (0x4f,0x6f))) (.branch t_48a8_c9 k.callSite)))))))))))))))))))))))

variable {k : Resume}

theorem sendCheck (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 act) (hs : SFunc.RunPrefix cert x k.send (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = pad :: stop :: b :: c :: d :: h :: j :: sel ::
      usdcSignatureChecker.toU256 :: k.stack) (hm : x.start.state.memory.ByteEq m)
    (ok : Arguments ptr a m) (full : ptr.toNat + 36 ≤ stop.toNat) :
    LocatedReturn F (k.claim F a) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold Resume.send at hs
  step_spine_all
  refine cpsPre_extcodesize hs hc hst hm hw ?_
  intro nx v hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_48a8_c9 at hs
    step_spine_all
    cases hs.toSpine
  intro nx _ hs hc hst hm hw
  unfold Resume.callSite at hs
  step_spine_all
  refine cpsPre_gas hs hc hst hm hw ?_
  intro n gas run _ stack memory _
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ok.free] at stack
  refine tested scope frame guard run.toSpine stack memory ok.free ok.above ?_ ok.owner
  rw [U256.toNat_sub_eq_of_le _ _ (U256.le_of_toNat_le_toNat (by omega))]
  omega

def Resume.tags (k : Resume) : SolcAbiCopy.Tags :=
  match k with
  | .permit _ => ⟨(0x48,0x48), (0x48,0x60), (0x48,0x8d), 80, 9, k.send⟩
  | .pay .. => ⟨(0x4f,0x0b), (0x4f,0x23), (0x4f,0x50), 117, 11, k.send⟩

private theorem copyEntries (k : Resume) : SolcAbiCopy.Entries cert k.tags := by
  cases k <;> exact ⟨rfl, rfl⟩

private theorem copying (k : Resume) (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 act) (hs : SFunc.RunPrefix cert x (SolcAbiCopy.loop k.tags) (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = 0 :: src :: dst :: len :: len :: src :: dst ::
      b :: c :: d :: h :: j :: sel :: usdcSignatureChecker.toU256 :: k.stack)
    (hm : x.start.state.memory.ByteEq m)
    (ok : Arguments ptr a m) (full : ptr.toNat + 36 ≤ dst.toNat)
    (room : dst.toNat + len.toNat + 32 < 2 ^ 256) :
    LocatedReturn F (k.claim F a) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  refine SolcAbiCopy.copy (copyEntries k) ?_ ok room hs hc hst hm hw ?_
  · intro n i v keep above
    exact keep.keep v (by omega)
  intro z n pad stop run context stack memory _ kept lo _
  have eq : k.tags.tail = k.send := by cases k <;> rfl
  rw [eq] at run
  exact sendCheck (k := k) scope frame guard run context stack memory kept (by omega)

theorem copyCheck (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 act) (hs : SFunc.RunPrefix cert x t_4848_c8 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = 0 :: src :: dst :: len :: len :: src :: dst ::
      b :: c :: d :: h :: j :: sel :: usdcSignatureChecker.toU256 :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (ok : Arguments ptr a m) (full : ptr.toNat + 36 ≤ dst.toNat)
    (room : dst.toNat + len.toNat + 32 < 2 ^ 256) :
    LocatedReturn F (fun _ => Accepted F a) x (some y) :=
  copying (.permit rest) scope frame guard hs hc hst hm ok full room

theorem payCopyCheck {sig hash raw ret : U256} {tail : List U256}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (hs : SFunc.RunPrefix cert x t_4f0b_c111 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = 0 :: src :: dst :: len :: len :: src :: dst ::
      b :: c :: d :: h :: j :: sel :: usdcSignatureChecker.toU256 :: sig :: hash :: raw :: ret :: tail)
    (hm : x.start.state.memory.ByteEq m)
    (ok : Arguments ptr a m) (full : ptr.toNat + 36 ≤ dst.toNat)
    (room : dst.toNat + len.toNat + 32 < 2 ^ 256) :
    LocatedReturn F (fun z => Accepted F a ∧ z.start.state.stack = tail) x (some y) :=
  copying (.pay sig hash raw ret tail) scope frame guard hs hc hst hm ok full room

/-- The handler writes the first argument immediately after the selector
and takes the signature length from the earlier dynamic buffer. -/
theorem encodeCheck {digest scratch sig raw : U256}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 act) (hs : SFunc.RunSpine cert x t_47d3_c8 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = digest :: scratch :: sig :: b :: c :: d :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ptrEq : m.wordAt 64 = ptr)
    (above : 128 ≤ ptr.toNat) (high : ptr.toNat < 2 ^ 255 + 2 ^ 128)
    (before : sig.toNat + 32 ≤ ptr.toNat) (small : (m.wordAt sig.toNat).toNat ≤ 2 ^ 64) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  have hs := hs.toPrefix
  unfold t_47d3_c8 at hs
  iterate 60 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ptrEq,
    show Bytes.toU256 [4] = 4 from rfl, show Bytes.toU256 [32] = 32 from rfl] at hst hm
  have first : (4 + ptr).toNat = ptr.toNat + 4 := by
    rw [U256.toNat_add, show (4 : U256).toNat = 4 from rfl, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have second : (32 + (4 + ptr)).toNat = ptr.toNat + 36 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, first, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have third : (32 + (32 + (4 + ptr))).toNat = ptr.toNat + 68 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, second, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have fourth : (32 + (32 + (32 + (4 + ptr)))).toNat = ptr.toNat + 100 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, third, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have dst : (32 + (32 + (32 + (32 + (4 + ptr))))).toNat = ptr.toNat + 132 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, fourth, Nat.lowBits_eq_of_lt (by omega)]
    omega
  rw [Memory.wordAt_write_disjoint _ sig.toNat _ _ (.inr (by omega)),
    Memory.wordAt_write_disjoint _ sig.toNat _ _ (.inr (by omega)),
    Memory.wordAt_write_disjoint _ sig.toNat _ _ (.inr (by omega)),
    Memory.wordAt_write_disjoint _ sig.toNat _ _ (.inr (by omega)),
    Memory.wordAt_write_disjoint _ sig.toNat _ _ (.inr before)] at hst
  refine copyCheck (ptr := ptr) scope frame guard hs hc hst hm ?_ (by omega) (by omega)
  refine Arguments.keep (Arguments.keep (Arguments.keep ?_ _ (by omega)) _ (by omega)) _ (by omega)
  refine ⟨above, ?_, ?_⟩
  · iterate 2 rw [Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by omega))]
    exact ptrEq
  rw [first, Memory.wordAt_write_self]
  change (mask160 &&& raw).toAddress = _
  rw [WordBits.U256.and_comm, mask160_and_toAddress]

end Blanc.V4.Usdc.Authorization.Signature

import Blanc.Composition.Uniswap.V4.Usdc.V1TransferBody
import Blanc.Uniswap.V4.Usdc.V2Arithmetic
import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame
import Blanc.Lift.LocatedReturn

/-! # USDC V2.2 packed balance helpers

The ordinary balance reader drops the blacklist bit. Successful writes
through the amount setter are bounded by the low 255 bits and use the
same account mapping. Blacklist updates use a different setter. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {a : Address} {d amount : U256}
    {rest : List U256} {w : World}

def lowMask : U256 := Nat.toU256 (2 ^ 255 - 1)

theorem masked (v : U256) : (lowMask &&& v).toNat = v.toNat % 2 ^ 255 := by
  change (U256.and lowMask v).toNat = _
  rw [U256.toNat_and, show lowMask.toNat = 2 ^ 255 - 1 by decide, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem fits {v : U256} (passed : (v.gtCheck lowMask).eqCheck 0 ≠ 0) : v.toNat < 2 ^ 255 := by
  have le := U256.gtCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp passed)
  rw [U256.lt_iff_toNat_lt_toNat, show lowMask.toNat = 2 ^ 255 - 1 by decide] at le
  omega

/-- A full-word write that sets the exact low balance. -/
structure Store (F : Frame.Run.Node) (a : Address) (value : Nat) (before after : World) : Prop where
  written : V1BalanceStore a value before after
  below : value < 2 ^ 255
  seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F
  site : ∃ x, StoreSite F (v1BalanceSlot a) value before after x

/-- The return address distinguishes the two calls to entry 99 even
when both stores write zero to the same key. -/
structure TaggedStore (F : Frame.Run.Node) (a : Address) (value : Nat) (before after : World)
    (tag : U256) : Prop extends Store F a value before after where
  tagged : ∃ x, StoreSite F (v1BalanceSlot a) value before after x ∧
    x.start.state.stack[2]? = some tag

theorem Store.balance {value : Nat} {post : World} (s : Store F a value w post) :
    usdcToken.balance post a = value := by
  change usdcWord post a % 2 ^ 255 = value
  rw [s.written.writes, Nat.mod_eq_of_lt s.below]

/-- Entry 96 reads the headline balance, keeping the world and writing only the mapping preimage
in scratch memory. -/
theorem readWordMemory {g : SFunc} {arg : U256} {m : Memory}
    (found : cert.prog[96]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (asUsdc : x.start.context.recipient = usdc)
    (hst : x.start.state.stack = arg :: d :: rest)
    (hm : x.start.state.memory.ByteEq m) (hw : x.start.state.world = w) :
    ∃ value, y.start.state.stack = value :: rest ∧ y.start.state.world = w ∧
      y.start.state.memory.ByteEq ((m.write 0 arg.toAddress.toU256.toBytes).write 32 (9 : U256).toBytes) ∧
      value.toNat = usdcToken.balance w arg.toAddress := by
  have entry : cert.prog[96]? = some t_41da_c96 := rfl
  cases Option.some.inj (found.symm.trans entry)
  let Q := fun r : Frame.Run.Node =>
    ∃ value, r.start.state.stack = value :: rest ∧ r.start.state.world = w ∧
      r.start.state.memory.ByteEq ((m.write 0 arg.toAddress.toU256.toBytes).write 32 (9 : U256).toBytes) ∧
      value.toNat = usdcToken.balance w arg.toAddress
  suffices h : AtReturn Q x (some y) from h y rfl
  have hc : x.start.context = x.start.context := rfl
  unfold t_41da_c96 at hs
  step_to_hash
  change Memory.ByteEq _ ((m.write 0 (encodedMask &&& arg).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [WordBits.U256.and_comm encodedMask, show arg &&& encodedMask = arg.toAddress.toU256 from
    Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256 arg] at hm
  refine cpsStep_keccak256 hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  change _ = (((m.write 0 arg.toAddress.toU256.toBytes).write 32
    (9 : U256).toBytes).read 0 64).1.keccak :: _ at hst
  rw [v1MappingInput] at hst
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out mem world last same
  cases Option.some.inj (ended.symm.trans same)
  refine ⟨_, out, world, mem, ?_⟩
  rw [asUsdc]
  exact (masked _).trans (congrArg (· % 2 ^ 255) (sload_balance w arg.toAddress))

/-- Entry 96 reads exactly the headline balance and preserves the world. -/
theorem readWord {g : SFunc} {arg : U256}
    (found : cert.prog[96]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (asUsdc : x.start.context.recipient = usdc)
    (hst : x.start.state.stack = arg :: d :: rest)
    (hw : x.start.state.world = w) :
    ∃ value, y.start.state.stack = value :: rest ∧ y.start.state.world = w ∧
      value.toNat = usdcToken.balance w arg.toAddress := by
  obtain ⟨value, stack, world, _, answer⟩ :=
    readWordMemory found hs asUsdc hst (Memory.ByteEq.refl _) hw
  exact ⟨value, stack, world, answer⟩

theorem read {g : SFunc}
    (found : cert.prog[96]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (asUsdc : x.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    ∃ value, y.start.state.stack = value :: rest ∧ y.start.state.world = w ∧
      value.toNat = usdcToken.balance w a := by
  have result := readWord found hs asUsdc hst hw
  rw [toAddress_toU256] at result
  exact result

/-- The blacklist query returns one word without changing any account. -/
theorem query {g : SFunc} {arg : U256}
    (found : cert.prog[83]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = arg :: d :: rest)
    (hw : x.start.state.world = w) :
    (∃ flag, y.start.state.stack = flag :: rest) ∧ y.start.state.world = w := by
  have entry : cert.prog[83]? = some t_3f6a_c83 := rfl
  cases Option.some.inj (found.symm.trans entry)
  let Q := fun r : Frame.Run.Node =>
    (∃ flag, r.start.state.stack = flag :: rest) ∧ r.start.state.world = w
  suffices h : AtReturn Q x (some y) from h y rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_3f6a_c83 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world last same
  cases Option.some.inj (ended.symm.trans same)
  exact ⟨⟨_, out⟩, world⟩

/-- Returning from the amount setter at entry 99 includes an actual
mapping store, with the high bit clear. -/
theorem writeWord {g : SFunc} {arg : U256}
    (found : cert.prog[99]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: arg :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ TaggedStore F arg.toAddress amount.toNat w y.start.state.world d := by
  have entry : cert.prog[99]? = some t_4430_c99 := rfl
  cases Option.some.inj (found.symm.trans entry)
  let Q := fun r : Frame.Run.Node =>
    r.start.state.stack = rest ∧ TaggedStore F arg.toAddress amount.toNat w r.start.state.world d
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_4430_c99 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx passed hs hc hst hm hw
  have bound := fits (v := amount) passed
  unfold t_44a9_c99 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query got run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_44b2_c99 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_4508_c99 at hs
  step_to_hash
  change Memory.ByteEq _ ((resumed.start.state.memory.write 0 (arg &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show arg &&& encodedMask = arg.toAddress.toU256 from
    Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256 arg] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ arg.toAddress) ?_
  intro nx hs hc hst hm hw seen
  have tag : nx.start.state.stack[2]? = some d := by rw [hst]; rfl
  refine LocatedReturn.storeAt hs hc hst hm hw (v1BalanceKey_toNat arg.toAddress) ?_
  intro nx post hs hc hst hm hw written site
  rw [asUsdc] at written
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  exact ⟨out, world.symm ▸ (show TaggedStore F arg.toAddress amount.toNat w post d from
    ⟨⟨⟨written.writes, written.other⟩, bound, frameHashSeen (beq_iff_eq.mpr asUsdc) seen,
      _, site⟩, _, site, tag⟩)⟩

theorem write {g : SFunc}
    (found : cert.prog[99]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ Store F a amount.toNat w y.start.state.world := by
  have result := writeWord found hs hc asUsdc hst hw loc
  rw [toAddress_toU256] at result
  exact ⟨result.1, result.2.toStore⟩

end Blanc.V4.Usdc.Packed

import Blanc.Composition.Uniswap.V4.Usdc.PackedLedger

/-! # The USDC V2.2 blacklist setter

Both branches at entry 109 write the account word. They agree on its
low 255 bits. This property also applies when the setter runs during
initialization. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {flag d : U256} {rest : List U256} {w : World}
    {codes : UsdcCodes} {fork : Fork}

open V1Walk

variable {a : Address} {post : World}

structure FlagStore (F : Frame.Run.Node) (a : Address) (value : Nat)
    (before after : World) : Prop extends V1BalanceStore a value before after where
  site : ∃ n, StoreSite F (v1BalanceSlot a) value before after n

def Flag (F : Frame.Run.Node) (a : Address) (before after : World) : Prop :=
  (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F ∧
    ∃ value, FlagStore F a value before after ∧ value % 2 ^ 255 = usdcToken.balance before a

theorem Flag.ledger (effect : Flag F a w post)
    (apart : ∀ b : Address, UsdcFrameApart F [(mapPre (addrWord b) 9, 0)])
    (covered : BalancesWithin usdcToken w (sload usdc w 11)) :
    BalancesWithin usdcToken post (sload usdc post 11) := by
  obtain ⟨seen, _, written, same⟩ := effect
  obtain ⟨distinct, supply⟩ := v1BalanceSlot_apart seen apart
  rw [written.other 11 (by decide) supply]
  refine covered.of_changed ∅ ?_ (by rw [Finset.sum_empty, Finset.sum_empty])
  intro b _
  by_cases eq : b = a
  · subst b
    exact (congrArg (· % 2 ^ 255) written.writes).trans same
  exact congrArg (· % 2 ^ 255) (written.other _ (Nat.mod_lt _ (by decide)) (distinct b eq))

theorem Flag.allowance {owner spender : Address} (effect : Flag F a w post)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance post owner spender = usdcBook.allowance w owner spender := by
  obtain ⟨seen, _, written, _⟩ := effect
  exact written.keeps_allowance seen apart

theorem highBit (v : U256) :
    (Nat.toU256 (2 ^ 255) ||| v).toNat % 2 ^ 255 = v.toNat % 2 ^ 255 := by
  change (U256.or _ _).toNat % 2 ^ 255 = _
  rw [U256.toNat_or, Nat.or_mod_two_pow, show (Nat.toU256 (2 ^ 255)).toNat % 2 ^ 255 = 0 by decide,
    Nat.zero_or]

/-- The clear branch also resets the high bit, even if it was set. -/
def FlagResult (F : Frame.Run.Node) (a : Address) (flag : U256) (w post : World) : Prop :=
  Flag F a w post ∧ (flag = 0 → usdcWord post a < 2 ^ 255)

private theorem flagStore {value : U256}
    (hs : SFunc.RunSpine cert x t_4d23_c10 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = value :: flag :: a.toU256 :: d :: rest)
    (hw : x.start.state.world = w)
    (unchanged : value.toNat % 2 ^ 255 = usdcToken.balance w a)
    (reset : flag = 0 → value.toNat < 2 ^ 255) :
    LocatedReturn F (fun r => r.start.state.stack = rest ∧ FlagResult F a flag w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_4d23_c10 at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (a.toU256 &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show a.toU256 &&& encodedMask = a.toU256 from Address.toU256_and_mask160 a] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ a) ?_
  intro nx hs hc hst hm hw seen
  step_spine_all
  refine LocatedReturn.storeAt hs hc hst hm hw (v1BalanceKey_toNat a) ?_
  intro nx post hs hc hst hm hw written site
  rw [asUsdc] at written
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  refine ⟨out, ⟨frameHashSeen (beq_iff_eq.mpr asUsdc) seen, _,
    ⟨⟨written.writes, written.other⟩, _, site⟩, unchanged⟩, ?_⟩
  intro zero
  exact lt_of_eq_of_lt written.writes (reset zero)

theorem setFlagResult {g : SFunc}
    (found : cert.prog[109]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = flag :: a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ FlagResult F a flag w y.start.state.world := by
  have entry : cert.prog[109]? = some t_4cc7_c109 := rfl
  cases Option.some.inj (found.symm.trans entry)
  let Q := fun r : Frame.Run.Node => r.start.state.stack = rest ∧ FlagResult F a flag w r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_4cc7_c109 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_4ccd_c109 at hs
    step_spine_all
    refine LocatedReturn.call hs hc hst hw ?_
    intro g inner resumed got run ctx stack world _ hs hc
    obtain ⟨value, hst, hw, loaded⟩ :=
      read got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
    have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
    unfold t_4cd5_c109 at hs
    step_spine_all
    refine cpsStep_jump (f := t_4d23_c10) rfl hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine flagStore hs hc asUsdc hst hw ?_ ?_
    · rw [loaded]
      exact Nat.mod_mod _ _
    · intro _
      rw [loaded]
      exact Nat.mod_lt _ (by decide)
  · intro nx on hs hc hst hm hw
    unfold t_4cda_c109 at hs
    step_to_hash
    change Memory.ByteEq _ ((x.start.state.memory.write 0 (a.toU256 &&& encodedMask).toBytes).write 32
      (9 : U256).toBytes) at hm
    rw [show a.toU256 &&& encodedMask = a.toU256 from Address.toU256_and_mask160 a] at hm
    refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ a) ?_
    intro nx hs hc hst hm hw _
    refine cpsStep_sload hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine cpsStep_push hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine cpsStep_binary (by decide) rfl hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine flagStore hs hc asUsdc hst hw ?_ (fun eq => (on eq).elim)
    rw [asUsdc]
    exact (highBit _).trans (congrArg (· % 2 ^ 255) (sload_balance w a))

theorem setFlag {g : SFunc}
    (found : cert.prog[109]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = flag :: a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ Flag F a w y.start.state.world := by
  obtain ⟨stack, effect, _⟩ := setFlagResult found hs hc asUsdc hst hw loc
  exact ⟨stack, effect⟩

end Blanc.V4.Usdc.Packed

import Blanc.Chain.PlaceCarry
import Blanc.Composition.Uniswap.V4.Usdc.TraceOther
import Blanc.Composition.Uniswap.V4.Usdc.TraceInitialized
import Blanc.Composition.Uniswap.V4.Usdc.TraceVersions

/-! # Fixed USDC proxy slots and initialization after the last upgrade

The only remaining writer of slot 8 changes the address below the flag.
No committed handler can change the version byte in slot 18. The proxy
slot names have lengths different from those of all mapping preimages.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.Lift.Keys Blanc.V4.Headline Blanc.Lift.Usdc.Impl

variable {F x : Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}
    {hist : History} {run : List Item} {r : Address} {w : World}

structure Stable (x : Frame.Run.Node) : Prop where
  impl : (SStoreKey x).toNat ≠ usdcImplSlot
  admin : (SStoreKey x).toNat ≠ usdcAdminSlot
  version : (SStoreKey x).toNat ≠ 18
  init : (SStoreKey x).toNat = 8 →
    (SStoreVal x).toNat / 2 ^ 160 =
      sload x.start.context.recipient x.start.state.world 8 / 2 ^ 160

private def stableKey : SVal → Bool
  | .const k => decide (k.toNat < usdcPlainSlots) && k.toNat != 8 && k.toNat != 18
  | .hash _ _ d => d == 0
  | _ => false

private def regular : List U256 :=
  v22Routes.active.filter fun s =>
    ![0xaa20e1e4, 0x3357162b, 0xb2118a8d, 0xd608ea64, 0x430239b4, 0x2fc81e09].contains s

private theorem regularStores (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ regular) :
    SpineSStoreP F (Accepted F stableKey) := by
  let ids : List Nat :=
    [4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 24, 28, 30, 33, 36, 37, 41, 42, 43,
      51, 52, 53, 54, 56, 58, 59, 65, 67, 68, 69, 71, 76, 77, 78, 79, 80, 81, 83, 84,
      85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 106, 107,
      109, 110, 111, 112, 113, 115, 117, 119, 125, 126, 127, 129, 132, 136, 138, 141,
      144, 145, 149, 150, 151, 158, 159, 160, 161, 163, 165, 166, 172, 174, 175, 176, 178]
  exact v22Routes.search.keys (ann := unknownEntries cert ids) (sels := regular) cert_check
    (frame.code.trans runtime) frame.entered (by decide +kernel) (by decide +kernel) which

private theorem stableMapping (apart : UsdcSlotsApart hist run r) {pre : Bytes}
    (seen : pre ∈ inputs hist run) (length : pre.length = 64)
    (eq : (SStoreKey x).toNat = hashSlot pre 0) : Stable x := by
  have mem : pre ∈ keys hist run r manager := List.mem_append_left _ seen
  have diff {name : Bytes} (other : name ∈ keys hist run r manager) (size : name.length ≠ 64) :
      hashSlot pre 0 ≠ hashSlot name 0 := fun bad => size ((same apart mem other bad) ▸ length)
  constructor
  · rw [eq, ← usdcWiringSlots.1]
    exact diff (List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true]))
      (by decide +kernel)
  · rw [eq, ← usdcWiringSlots.2]
    exact diff (List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true]))
      (by decide +kernel)
  · rw [eq]
    exact outside apart mem (by decide)
  · rw [eq]
    exact fun bad => (outside apart mem (by decide : 8 < usdcPlainSlots) bad).elim

private theorem stableOfKey (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (asUsdc : RunsAs usdc F.start.context = true) (accepted : Accepted F stableKey x) : Stable x := by
  obtain ⟨v, ok, hit⟩ := accepted
  unfold stableKey at ok
  split at ok
  · rename_i k
    change SStoreKey x = k at hit
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ok
    obtain ⟨⟨small, eight⟩, version⟩ := ok
    constructor
    · rw [hit]; exact ne_of_lt (lt_trans small (by decide))
    · rw [hit]; exact ne_of_lt (lt_trans small (by decide))
    · rw [hit]; exact version
    · rw [hit]; exact fun eq => (eight eq).elim
  · cases beq_iff_eq.mp ok
    rw [SVal.Matches] at hit
    obtain ⟨key, slot, _, _, seen, store⟩ := hit
    rw [U256.add_zero] at store
    obtain ⟨_, used, address⟩ := frameMapping asUsdc seen store
    have length : (mapPre key.toBytes slot.toNat).length = 64 := by
      rw [mapPre, List.length_append, U256.length_toBytes, wordOf, U256.length_toBytes]
    exact stableMapping apart (t.seen length used) length address
  · cases ok

theorem stable (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (init : UsdcInitialized F.start.state.world) (exit : exitWorld? F.exit = some w)
    (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F) :
    SpineSStoreP F Stable := by
  by_cases active : word F.start.context.calldata ∈ v22Routes.active
  · by_cases standard : word F.start.context.calldata ∈ regular
    · exact fun x mem st => stableOfKey apart t frame.runsAs
        (regularStores frame.toUsdcRuns runtime standard x mem st)
    have special : word F.start.context.calldata ∈
        [0xaa20e1e4, 0x3357162b, 0xb2118a8d, 0xd608ea64, 0x430239b4, 0x2fc81e09] := by
      by_contra absent
      apply standard
      refine List.mem_filter.mpr ⟨active, ?_⟩
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun h => absent (List.contains_iff_mem.mp h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with master | first | rescue | name | symbol | migration
    · intro x mem st
      obtain ⟨key, hi⟩ := (v22MinterStores frame.toUsdcRuns runtime master).2 x mem st
      exact ⟨by rw [key]; decide, by rw [key]; decide, by rw [key]; decide, fun _ => hi⟩
    · exact fun x mem st => ((v22Initialized_of_flag frame.toUsdcRuns runtime init.1 first).2 x mem st).elim
    · exact fun x mem st => (v22Rescue_noStores frame.toUsdcRuns runtime rescue x mem st).elim
    · have quiet := noStrings frame.toUsdcRuns runtime init (List.mem_cons.mpr (.inl name))
      exact fun x mem st => (quiet.2 x mem st).elim
    · have quiet := noStrings frame.toUsdcRuns runtime init
        (List.mem_cons.mpr (.inr (List.mem_singleton.mpr symbol)))
      exact fun x mem st => (quiet.2 x mem st).elim
    · exact (noMigration frame runtime init exit migration).elim
  · exact fun x mem st => ((v22Routes.passive frame.toUsdcRuns runtime cert_check active).noStore x mem st).elim

theorem Stable.keeps {y : Frame.Run.Node} (store : Stable x) (st : IsSStoreNode x)
    (next : x.parentNext = some y) (who : x.start.context.recipient = usdc)
    (wired : UsdcWired x.start.state.world) (init : UsdcInitialized x.start.state.world) :
    UsdcWired y.start.state.world ∧ UsdcInitialized y.start.state.world := by
  obtain ⟨here, away⟩ := PlaceCarry.sstore_post_world st next who
  have same {k : Nat} (bound : k < 2 ^ 256) (diff : (SStoreKey x).toNat ≠ k) :
      storageWord usdc y.start.state.world.state k = storageWord usdc x.start.state.world.state k := by
    refine congrArg U256.toNat (away _ ?_)
    intro hit
    exact diff (by rw [← hit, U256.toNat_toU256_of_lt bound])
  refine ⟨⟨(same (by decide) store.impl).trans wired.1, (same (by decide) store.admin).trans wired.2⟩, ?_, ?_⟩
  · by_cases key : (SStoreKey x).toNat = 8
    · have atKey : SStoreKey x = (8 : Nat).toU256 := U256.toNat_inj _ _ key
      rw [atKey] at here
      have high := store.init key
      rw [who] at high
      unfold storageWord State.getStorage
      rw [here, high]
      exact init.1
    · rw [same (by decide) key]
      exact init.1
  · rw [same (by decide) store.version]
    exact init.2

end Blanc.V4.Usdc.Trace

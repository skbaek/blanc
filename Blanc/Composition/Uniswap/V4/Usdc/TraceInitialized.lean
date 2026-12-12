import Blanc.Composition.Uniswap.V4.Usdc.PackedMigration
import Blanc.Composition.Uniswap.V4.Usdc.PackedBurn
import Blanc.Composition.Uniswap.V4.Usdc.V2BookKeys
import Blanc.Composition.Uniswap.V4.Usdc.TraceMappings

/-! # The one-address migration is closed in version 3 -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {w : World}

private theorem wrongVersion {v : U256} (version : v.toNat % 2 ^ 8 = 3) :
    U256.eqCheck 1 (0xff &&& v) = 0 := by
  apply U256.eqCheck_eq_zero_iff.mpr
  intro eq
  have bad := congrArg U256.toNat eq
  change (1 : Nat) = (U256.and 0xff v).toNat at bad
  rw [U256.toNat_and, show (0xff : U256).toNat = 2 ^ 8 - 1 by decide, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, version] at bad
  contradiction

theorem noMigration (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (initialized : UsdcInitialized F.start.state.world)
    (exit : exitWorld? F.exit = some w) : word F.start.context.calldata ≠ 0x2fc81e09 := by
  intro selector
  let mask := (List.range cert.prog.length).map fun i => [7, 10, 64, 83, 86, 93, 96, 98, 99, 100, 109].contains i
  refine BoolFrame.addressOnly v22Routes ⟨(0x04, 0x89), (0x05, 0x17), (0x18, 0x53), 64⟩
    (mask := mask) (P := fun _ => False) frame runtime cert_check selector ?_
    (by decide +kernel) (by decide +kernel) ?_ exit
  · rfl
  intro x y g a d rest got hs hc hst hw loc
  have entry : cert.prog[64]? = some t_1853_c64 := rfl
  cases Option.some.inj (got.symm.trans entry)
  suffices h : LocatedReturn F (fun _ => False) x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1853_c64 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx nz _ _ _ _ _
  have recp : F.start.context.recipient = usdc := beq_iff_eq.mp frame.runsAs
  rw [recp] at nz
  exact False.elim (nz (wrongVersion (v := (F.start.state.world.state.get usdc).storage.get 18) initialized.2))

/-- Supply coverage for every V2.2 operation with one level of mapping writes,
and for transferFrom which also updates a nested allowance. -/
theorem ordinary (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (initialized : UsdcInitialized F.start.state.world)
    (exit : exitWorld? F.exit = some w)
    (sel : word F.start.context.calldata ∈ singleSelectors .v22 ∨
      word F.start.context.calldata = 0x23b872dd)
    {hist : History} {run : List CallView.Item} {r : Address}
    (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (h : Covered hist run r F.start.state.world) : Covered hist run r w := by
  rcases sel with single | spend
  · simp only [singleSelectors, List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with enable | migrate | issue | burn | pay | disable
    · obtain ⟨_, changed⟩ := Packed.Blacklist.unBlacklist frame runtime enable exit
      exact flag apart t changed h
    · exact (noMigration frame runtime initialized exit migrate).elim
    · exact mint apart t (Packed.mint frame runtime issue exit) h
    · exact supply apart t (Packed.burn frame runtime burn exit) h
    · obtain ⟨_, _, move⟩ := Packed.direct frame runtime pay exit
      exact transfer apart t move h
    · obtain ⟨_, changed⟩ := Packed.Blacklist.blacklist frame runtime disable exit
      exact flag apart t changed h
  · exact delegated apart t (Packed.delegated frame runtime spend exit) h

end Blanc.V4.Usdc.Trace

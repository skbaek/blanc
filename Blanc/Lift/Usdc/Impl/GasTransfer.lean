import Blanc.Lift.Usdc.Impl.GasEntry
import Blanc.Lift.Usdc.Impl.GasMovement
import Blanc.Lift.Usdc.Impl.GasReturn

/-! # The implementation frame returns true and pays its gas bound -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

/-- The V2.2 `transfer` frame returns a word of one, preserves transient storage, and
credits the destination by the requested amount. The entry budget covers either price
class of the destination write. -/
theorem transfer {ctx : CallContext} {W : World} {y : Address} {x : U256}
    {s : Frame.State} {G : Nat} (R : Request ctx W y x) (h : Sh W s [] Memory.empty G 0)
    (funded : budget ctx W y ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished (U256.toBytes 1) out)))) ∧
      G ≤ out.machine.gasLeft + budget ctx W y ∧
      out.world.transientStorage = W.transientStorage ∧
      (balanceWord ctx out.world y).toNat = (balanceWord ctx W y).toNat + x.toNat := by
  have priced := budget_covers ctx W y
  have room : (returnStack ctx y x).length < 960 := by
    change 7 < 960
    decide
  have path : Reach ⟨0, ctx, s⟩ fun q =>
      ∃ out, Nonempty (Frame.Run q (.exit (.ok (.finished (U256.toBytes 1) out)))) ∧
        G ≤ out.machine.gasLeft + budget ctx W y ∧
        out.world.transientStorage = W.transientStorage ∧
        (balanceWord ctx out.world y).toNat = (balanceWord ctx W y).toNat + x.toNat := by
    refine entryTransfer R h (by omega) fun _ G' _ lo h size free sourceHot targetHot => ?_
    refine move R h size free room sourceHot targetHot (by omega)
      fun _ _ _ G'' lo' size free h transient credited => ?_
    obtain ⟨out, run, world, gas⟩ := returnTransfer R.runtime h size free (by omega)
    exact Reach.here ⟨out, run, by omega, by rw [world]; exact transient,
      by rw [world]; exact credited⟩
  obtain ⟨q, ⟨pre⟩, out, ⟨run⟩, paid, transient, credited⟩ := path
  exact ⟨out, ⟨Frame.Run.append pre.1 run⟩, paid, transient, credited⟩

end Blanc.Lift.Usdc.Impl.Payment

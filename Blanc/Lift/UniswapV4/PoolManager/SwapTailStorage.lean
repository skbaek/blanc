import Blanc.Lift.SpineStorage
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterEvent
import Blanc.Lift.UniswapV4.PoolManager.ManagerOps
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts

/-! # Persistent storage from the swap event to the next segment boundary -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4 Blanc.V4.Proof

private def tailMask : List Bool := maskOfList cert.prog.length
  [7, 8, 44, 52, 58, 59, 60, 61, 62, 129, 138, 139, 156, 157, 160, 169, 173, 174, 193, 195, 197, 199, 203]

private theorem tailNoStore : entriesNoSStore cert.prog tailMask = true := by decide +kernel

/-- The event, the afterSwap helper, and final caller accounting preserve all persistent
words up to the first external call or frame finish of the current segment. -/
theorem swapTail_sload {n event m : Frame.Run.Node} (seg : SegEndN n m)
    (atEvent : event ∈ Frame.Run.spine n.run) (ahead : m ∈ Frame.Run.spine event.run)
    (hs : SFunc.RunSpine cert event t_06e6_c7 none) (a : Address) (k : U256) :
    (m.start.state.world.state.get a).storage.get k = (event.start.state.world.state.get a).storage.get k := by
  have noStore : SpineSStoreP event (fun _ => False) :=
    hs.noSStore_of_tree tailNoStore (by decide +kernel) (fun _ h => by cases h)
  have ops := hs.spineOps_of_tree cert_ops (cert_ops 7 _ rfl) (fun _ h => by cases h)
  apply sload_before_call ahead _ noStore (fun x hx => (ops x hx).1)
  intro x hx hm ne
  rcases seg.2.2.2 x (mem_spine_trans atEvent hx) hm ne with quiet | ⟨eq, _⟩
  · exact (Bool.or_eq_false_iff.mp quiet).1
  · subst x
    obtain ⟨i, hi, atI⟩ := List.getElem_of_mem atEvent
    have idx : (Frame.Run.spine n.run)[i]? = some event := by rw [List.getElem?_eq_getElem hi, atI]
    obtain ⟨j, ij, atJ⟩ := mem_spine_drop n.run idx hx
    have zero := spine_index_unique n.run atJ (spine_zero n.run)
    have iz : i = 0 := by omega
    rw [iz, spine_zero, Option.some.injEq] at idx
    change n = event at idx
    rw [idx]
    apply isCallNode_of_opQuiet
    cases hs with
    | dest hop _ _ _ => rw [hop]; rfl

/-- Every pool reads the same persistent view at the boundary as at the event. -/
theorem swapTail_poolView {n event m : Frame.Run.Node} (seg : SegEndN n m)
    (atEvent : event ∈ Frame.Run.spine n.run) (ahead : m ∈ Frame.Run.spine event.run)
    (hs : SFunc.RunSpine cert event t_06e6_c7 none) (key : V4.PoolKey) :
    poolView m.start.state.world key = poolView event.start.state.world key :=
  poolView_congr (fun k => congrArg U256.toNat (swapTail_sload seg atEvent ahead hs manager (Nat.toU256 k))) key

end Blanc.Lift.UniswapV4.PoolManager

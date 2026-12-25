import Blanc.Lift.StaticReadFrame

/-! # Read-only frames from a certificate

A certificate whose trees name no `SSTORE`, `TSTORE`, `LOG` or `SELFDESTRUCT` and no message
operation but `STATICCALL` bounds every instruction its bytes execute, whatever way the frame
ends. `StaticRead.of_op` turns that into the premise of `reads_of_static_frame`. -/

namespace Blanc.Lift

open Jaune

/-- Excludes the operations that write state, log, destroy the account, create a contract or
call by anything but `STATICCALL`. -/
def staticReadOp : Option Op → Bool
  | some (.next (.message .staticcall)) => true
  | some (.next (.message _)) | some (.next (.plain .sstore)) | some (.next (.plain .tstore))
  | some (.next (.plain (.log _))) | some (.halt .selfdestruct) => false
  | _ => true

/-- **Every instruction a frame of certified bytes executes itself**, from pc `0` and with any
exit (finished, reverted, halted exceptionally, faulted), is admitted by `ok` when the
certificate names only such operations in the entries of `mask`. -/
theorem lift_spine_admitted {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {ok : Option Op → Bool} {mask : List Bool} (checked : entriesOpsOk ok c.prog mask = true)
    (first : mask.getD 0 false = true) {F : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) :
    SpineAll (fun n => ok n.start.getOp = true) F := by
  obtain ⟨f, found, run⟩ := lift_prefix_node hc hcode hpc
  exact run.spineAll_of_tree (inv := fun _ => True) checked (fun _ _ admitted => admitted)
    (fun _ _ _ _ _ => trivial) (entry_opsOk checked first found) trivial fun _ eq => by cases eq

theorem StaticRead.of_op {n : Frame.Run.Node} (ok : staticReadOp n.start.getOp = true) :
    StaticRead n := by
  constructor
  · rintro ⟨store, _⟩
    change n.start.getOp = _ at store
    rw [store] at ok
    cases ok
  · unfold staticReadOp at ok
    split at ok
    · exact .inr (by assumption)
    · cases ok
    · cases ok
    · cases ok
    · cases ok
    · cases ok
    · rename_i message _ _ _ destroy
      left
      unfold localStorageOp
      split
      · exact (message _ (by assumption)).elim
      · exact (destroy (by assumption)).elim
      · rfl

end Blanc.Lift

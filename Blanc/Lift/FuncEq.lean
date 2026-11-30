import Blanc.Lift.Basic

/-! # Structural equality of lifted program trees

Certificate checks can compare a subtree to a particular lifted program with decidable equality.
-/

namespace Blanc.Lift

deriving instance DecidableEq for SFunc

end Blanc.Lift

import Blanc.Lift.LocatedReturn

/-! # The word effect and the instruction that produced it -/

namespace Blanc.Lift

open Jaune

/-- Use the word reads for endpoint accounting and the site to identify
an individual transition when accounting for intermediate changes. -/
structure LocatedWordStore (F : Frame.Run.Node) (a : Address) (index value : Nat)
    (before after : World) : Prop extends WordStore a index value before after where
  site : ∃ n, StoreSite F index value before after n

end Blanc.Lift

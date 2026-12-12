import Blanc.Lift.LocatedReturn

/-! # A cut cannot witness a return -/

namespace Blanc.Lift

open Jaune

instance {F : Frame.Run.Node} {Q : Frame.Run.Node → Prop} : SpineCut (LocatedReturn F Q) where
  cut _ _ _ _ := fun _ _ eq => by cases eq

end Blanc.Lift

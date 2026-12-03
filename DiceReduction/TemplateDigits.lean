import Std

namespace DiceReduction

/-- The thirteen rows of the three-column rigid piece, Figure 5. -/
def rigidDigits : Array Nat := #[
  1,5,6,
  6,4,4,
  5,5,1,
  1,1,5,
  2,4,4,
  4,2,2,
  1,1,3,
  3,3,1,
  6,2,2,
  1,3,6,
  5,5,1,
  6,3,3,
  1,5,6]

/-- The ten rows of the six-column endpoint frame, Figure 5. -/
def frameDigits : Array Nat := #[
  1,1,1,5,1,5,
  4,2,4,4,4,4,
  6,4,2,2,6,2,
  3,1,1,3,3,3,
  1,3,3,1,1,5,
  4,6,2,2,4,4,
  6,2,6,6,6,2,
  3,3,3,5,3,3,
  1,5,6,2,1,5,
  4,4,4,4,4,4]

end DiceReduction

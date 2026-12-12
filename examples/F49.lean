module

import Fp2Cbrt
meta import Fp2Cbrt

/-! Run with `lake env lean examples/F49.lean`. Compare the reference algorithm on
all 49 inputs against the image of cubing, independently of the general proof. -/

namespace Fp2Cbrt.Example49

abbrev E := Fp2 7 1

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (¬ IsSquare (-(1 : ZMod 7))) := ⟨by
  rintro ⟨a, ha⟩
  have h : ∀ a : ZMod 7, a * a ≠ -1 := by decide
  exact h a ha.symm⟩

private def elements : List E := do
  let a ← List.finRange 7
  let b ← List.finRange 7
  return ⟨a, b⟩

private def agreesOnAllInputs : Bool :=
  let cubes := elements.map (· ^ 3)
  elements.all fun x =>
    match cbrtRef x with
    | some z => z ^ 3 == x
    | none => !cubes.contains x

#guard agreesOnAllInputs

end Fp2Cbrt.Example49

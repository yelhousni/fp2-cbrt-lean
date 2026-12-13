module

import Fp2Cbrt
meta import Fp2Cbrt

/-! Exhaustive independent checks against the image of cubing. Include the single-trace
algorithm and the paper's residuosity test in the two Section 6.2 classes. For
`q ≡ 1 (mod 9)`, only the generic algorithm's base-field root is searched. -/

namespace Fp2Cbrt.Examples

private def allBase (p : ℕ) : List (ZMod p) := (List.finRange p).map fun i => (i.val : ZMod p)

private def checkClass (p : ℕ) [Fact p.Prime] (c : ZMod p) (base : ZMod p → Option (ZMod p)) :=
  let a := allBase p
  let inputs : List (Fp2 p c) := a.flatMap fun r => a.map fun i => ⟨r, i⟩
  let cubes := inputs.map (· ^ 3)
  let ok (x : Fp2 p c) (result : Option (Fp2 p c)) := match result with
    | some y => y ^ 3 == x
    | none => !cubes.contains x
  inputs.all fun x => ok x (torusCbrt base x) && ok x (fastCbrt base x) &&
    (if p % 9 = 2 ∨ p % 9 = 5 then
      ok x (singleTraceCbrt x) && (cubes.contains x ==
        (x == 0 || (x / star x) ^ ((p + 1) / 3) == 1))
     else true)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

-- 3: characteristic three; 5, 11: the two `q ≡ 2 (mod 3)` cases;
-- 7, 13: the two unadjusted fused-table cases; 19: separate base-field routine.
#guard checkClass 3 1 powerBaseRoot
#guard checkClass 5 2 powerBaseRoot
#guard checkClass 11 1 powerBaseRoot
#guard checkClass 7 1 powerBaseRoot
#guard checkClass 13 2 powerBaseRoot
#guard checkClass 19 1 (fun n => (allBase 19).find? (fun a => a ^ 3 == n))

end Fp2Cbrt.Examples

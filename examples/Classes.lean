module

import Fp2Cbrt
meta import Fp2Cbrt

/-! Exhaustive independent checks of both the direct and Lucas paths on small fields.
Compare output cubes, not the choice of root. For `q ≡ 1 (mod 9)` only the base field
is searched; the generic torus algorithm still uses no correction. -/

namespace Fp2Cbrt.Examples

private def allBase (p : ℕ) : List (ZMod p) := (List.finRange p).map fun i => (i.val : ZMod p)

private def checkBoth (p : ℕ) [Fact p.Prime] (c : ZMod p) (base : ZMod p → Option (ZMod p)) :=
  let a := allBase p
  let inputs : List (Fp2 p c) := a.flatMap fun r => a.map fun i => ⟨r, i⟩
  let cubes := inputs.map (· ^ 3)
  let ok (x : Fp2 p c) (result : Option (Fp2 p c)) := match result with
    | some y => y ^ 3 == x
    | none => !cubes.contains x
  inputs.all fun x => ok x (torusCbrt base x) && ok x (fastCbrt base x)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

-- 3: characteristic three; 5, 11: the two `q ≡ 2 (mod 3)` cases;
-- 7, 13: the two unadjusted fused-table cases; 19: separate base-field routine.
#guard checkBoth 3 1 powerBaseRoot
#guard checkBoth 5 2 powerBaseRoot
#guard checkBoth 11 1 powerBaseRoot
#guard checkBoth 7 1 powerBaseRoot
#guard checkBoth 13 2 powerBaseRoot
#guard checkBoth 19 1 (fun n => (allBase 19).find? (fun a => a ^ 3 == n))

end Fp2Cbrt.Examples

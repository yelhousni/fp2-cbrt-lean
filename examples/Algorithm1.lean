module

import Fp2Cbrt
meta import Fp2Cbrt

/-! Run with `lake env lean examples/Algorithm1.lean`. Check all inputs of one
quadratic field per recipe, against cubing independently of the extraction algorithm. -/

namespace Fp2Cbrt.Examples.Algorithm1

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem primitive9 {K : Type*} [Field K] {ζ : K} (h3 : ζ ^ 3 ≠ 1) (h9 : ζ ^ 9 = 1) :
    IsPrimitiveRoot ζ 9 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_pow (p := 3) (n := 1) h3 h9)

private def p19 : PaperParams (ZMod 19) := .adjusted (by decide) 4 (primitive9 (by decide) (by decide))
private def p37 : PaperParams (ZMod 37) := .adjusted (by decide) 7 (primitive9 (by decide) (by decide))

private theorem nonsquare {p : ℕ} (c : ZMod p) (h : ∀ a : ZMod p, a * a ≠ -c) : ¬ IsSquare (-c) :=
  fun ⟨a, ha⟩ => h a ha.symm

local instance : Fact (¬ IsSquare (-(1 : ZMod 7))) := ⟨nonsquare _ (by decide)⟩
local instance : Fact (¬ IsSquare (-(2 : ZMod 13))) := ⟨nonsquare _ (by decide)⟩
local instance : Fact (¬ IsSquare (-(1 : ZMod 19))) := ⟨nonsquare _ (by decide)⟩
local instance : Fact (¬ IsSquare (-(2 : ZMod 37))) := ⟨nonsquare _ (by decide)⟩

private def agrees (p : ℕ) [Fact p.Prime] (c : ZMod p) [Fact (¬ IsSquare (-c))]
    (params : PaperParams (ZMod p)) : Bool :=
  let elems : List (Fp2 p c) := (List.finRange p).flatMap fun a =>
    (List.finRange p).map fun b => ⟨a.val, b.val⟩
  let cubes := elems.map (· ^ 3)
  elems.all fun x => match algorithm1 params x with
    | some y => y ^ 3 == x
    | none => !cubes.contains x

#guard agrees 7 1 (.direct (by decide))
#guard agrees 13 2 (.direct (by decide))
#guard agrees 19 1 p19
#guard agrees 37 2 p37

-- Both correction powers occur for genuine off-axis norms in both adjusted profiles.
-- Pin the raw candidate as well as the corrected root to detect a swapped convention.
private def fusedCase {p : ℕ} [Fact p.Prime] (params : PaperParams (ZMod p))
    (u n raw root : ZMod p) : Bool :=
  (fusedTable u n).1 == raw && paperFused params u n == some (root, n⁻¹, u⁻¹)

#guard fusedCase p19 2 11 6 5      -- ×4
#guard fusedCase p19 12 11 7 17    -- ×4²
#guard fusedCase p37 8 27 27 4     -- ×7
#guard fusedCase p37 24 10 9 34    -- ×7²

-- On cubic inputs Algorithm 1 already passes the final check after norm adjustment.
-- Feed a non-base candidate to that stage directly to exercise its two extra returns.
private abbrev E19 := Fp2 19 1
private def z : E19 := ⟨1, 1⟩
#guard paperVerify p19 (z ^ 3) z == some z
#guard paperVerify p19 ((⟨4, 4⟩ : E19) ^ 3) z == some ⟨4, 4⟩
#guard paperVerify p19 ((⟨16, 16⟩ : E19) ^ 3) z == some ⟨16, 16⟩
#guard paperVerify p19 (1 : E19) z == none
#guard paperVerify p19 (0 : E19) 0 == some 0

end Fp2Cbrt.Examples.Algorithm1

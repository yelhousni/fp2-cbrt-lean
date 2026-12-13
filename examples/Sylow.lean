module

import Fp2Cbrt
meta import Fp2Cbrt

/-! Independent checks of the full-coordinate §6.3 route, including invalid input,
identity residual, both correction factors and two successive reductions at valuation three. -/

namespace Fp2Cbrt.Examples.Sylow

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

private theorem nonsquare {p : ℕ} (c : ZMod p) (h : ∀ a : ZMod p, a * a ≠ -c) : ¬ IsSquare (-c) :=
  fun ⟨a, ha⟩ => h a ha.symm

local instance : Fact (¬ IsSquare (-(3 : ZMod 17))) := ⟨nonsquare _ (by decide)⟩
local instance : Fact (¬ IsSquare (-(2 : ZMod 53))) := ⟨nonsquare _ (by decide)⟩

private abbrev E17 := Fp2 17 3
private abbrev E53 := Fp2 53 2
private def p17 : SylowParams (ZMod 17) 3 :=
  ⟨2, 2, by decide, by decide, by decide, ⟨7, 1⟩, by decide,
    orderOf_eq_prime_pow (p := 3) (n := 1) (by decide) (by decide)⟩
private def p53 : SylowParams (ZMod 53) 2 :=
  ⟨3, 2, by decide, by decide, by decide, ⟨11, 24⟩, by decide,
    orderOf_eq_prime_pow (p := 3) (n := 2) (by decide) (by decide)⟩

private def agrees (p : ℕ) [Fact p.Prime] (c : ZMod p) [Fact (¬ IsSquare (-c))]
    (params : SylowParams (ZMod p) c) : Bool := Id.run do
  let all : List (Fp2 p c) := (List.finRange p).flatMap fun a =>
    (List.finRange p).map fun b => ⟨a.val, b.val⟩
  let index (x : Fp2 p c) := p * x.re.val + x.im.val
  let mut cubes := Array.replicate (p * p) false
  for y in all do cubes := cubes.set! (index (y ^ 3)) true
  return all.all fun x => match sylowCbrt params x with
    | some z => z ^ 3 == x
    | none => !cubes[index x]!

#guard agrees 17 3 p17
#guard agrees 53 2 p53

-- Exact outputs of Algorithm 2, independent of the outer cube check. First two
-- cases exercise j=1 and j=2 for order nine. The last two require two iterations.
#guard sylowCorrect 2 p17.g (⟨9, 9⟩ : E17) ⟨8, 9⟩ == some ⟨2, 4⟩
#guard sylowCorrect 2 p17.g (⟨8, 9⟩ : E17) ⟨8, 8⟩ == some ⟨7, 16⟩
#guard sylowCorrect 3 p53.g (⟨44, 38⟩ : E53) ⟨2, 5⟩ == some ⟨17, 11⟩
#guard sylowCorrect 3 p53.g (⟨2, 5⟩ : E53) ⟨7, 20⟩ == some ⟨30, 52⟩
#guard sylowCorrect 3 p53.g p53.g 1 == some p53.g
-- Error of order 27 is outside the required order-9 bound at v = 3.
#guard sylowCorrect 3 p53.g (1 : E53) p53.g == none

end Fp2Cbrt.Examples.Sylow

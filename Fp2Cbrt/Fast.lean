module

public import Fp2Cbrt.Algorithm
public import Fp2Cbrt.BaseField
public import Fp2Cbrt.Lucas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E

/-- In characteristic three cubing is Frobenius. Otherwise use the paper's
fixed exponent, checked rather than adjusted. -/
@[expose] def powerBaseRoot (n : K) : Option K :=
  checkCube n (if q % 3 = 0 then n ^ (q / 3) else baseCandidate n)

theorem powerBaseRoot_spec (hq : ¬ 9 ∣ q - 1) (ht : ¬ 9 ∣ q + 1) :
    RootSpec (powerBaseRoot (K := K)) := by
  constructor
  · intro x z h; exact checkCube_sound h
  · intro n hn
    by_cases h : q % 3 = 0
    · have he : (n ^ (q / 3)) ^ 3 = n := by
        rw [← pow_mul, show q / 3 * 3 = q by omega, FiniteField.pow_card]
      exact ⟨_, by rw [powerBaseRoot, ite_eq_left h, checkCube, ite_eq_left he]⟩
    · have he := baseCandidate_cube (K := K) (by omega) hn
      exact ⟨_, by rw [powerBaseRoot, ite_eq_right h, checkCube, ite_eq_left he]⟩

/-- The checked main path uses the single fused exponent exactly where its unadjusted
output is a norm cube root. In the other classes only the *base-field* root routine
changes; `fastGamma` is the same binary ladder and adjacent-trace recovery. -/
@[expose] def fastCbrt (base : K → Option K) : E → Option E :=
  axisChecked base fun x =>
    let n := x.norm
    let U := adjacentU x n
    let values := if q % 9 = 4 ∨ q % 9 = 7 then some (fusedTable U n)
      else (base n).map fun m => (m, n⁻¹, U⁻¹)
    values.map fun (m, ni, ui) =>
      let γ := fastGamma x (torusExponent q) n ni ui
      x * star γ * ι (m ^ 2 * ni)

/-- Main theorem: for `9 ∤ q+1`, no torus correction or final adjustment is needed. -/
theorem fastCbrt_spec [hns : Fact (¬ IsSquare (-c))] (hq : ¬ 9 ∣ q + 1)
    {base : K → Option K} (hb : RootSpec base) : RootSpec (fastCbrt (c := c) base) := by
  apply axisChecked_spec hb
  intro x hre him hcube
  have hx : x ≠ 0 := fun h => hre (h ▸ rfl)
  have hn : x.norm ≠ 0 := QuadraticAlgebra.norm_eq_zero_iff_eq_zero.not.mpr hx
  have hnc := ((quadratic_cube_iff hx).mp hcube).1
  have ht : (2 : K) ≠ 0 := by
    intro hh
    let _ : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero hh
    exact hns.out (FiniteField.isSquare_of_char_two (ringChar.eq K 2) _)
  have hu := adjacentU_ne_zero x ht hre him
  have lift (m : K) (hm : m ^ 3 = x.norm) :
      (x * star (fastGamma x (torusExponent q) x.norm x.norm⁻¹ (adjacentU x x.norm)⁻¹) *
        ι (m ^ 2 * x.norm⁻¹)) ^ 3 = x := by
    have hm0 : m ≠ 0 := fun h => hn (by simpa [h] using hm.symm)
    have hi : m ^ 2 * x.norm⁻¹ = m⁻¹ := by rw [← hm]; field_simp
    rw [fastGamma_eq_pow x _ ht hre him, hi, map_inv₀, ← div_eq_mul_inv]
    exact recover_quadratic hx hm (uniformTorus_cube hq hx hcube)
  by_cases hf : q % 9 = 4 ∨ q % 9 = 7
  · obtain ⟨hi, hui, hm⟩ := fusedTable_spec hf hu hn hnc
    simp only [ite_eq_left hf, Option.map_some, hi, hui]
    exact ⟨_, rfl, lift _ hm⟩
  · obtain ⟨m, hm⟩ := hb.complete hnc
    simp only [ite_eq_right hf, hm, Option.map_some]
    exact ⟨_, rfl, lift m (hb.sound hm)⟩

/-- Fully instantiated version: neither the base field nor the torus needs correction. -/
@[expose] def correctionFreeCbrt : E → Option E := fastCbrt powerBaseRoot

theorem correctionFreeCbrt_spec [Fact (¬ IsSquare (-c))]
    (hb : ¬ 9 ∣ q - 1) (ht : ¬ 9 ∣ q + 1) : RootSpec (correctionFreeCbrt (c := c)) :=
  fastCbrt_spec ht (powerBaseRoot_spec hb ht)

/-- In particular the `q ≡ 2 (mod 3)` branch is fully correction-free except at `8 mod 9`. -/
theorem correctionFreeCbrt_spec_of_two_mod_three [Fact (¬ IsSquare (-c))]
    (h : q % 3 = 2) (ht : q % 9 ≠ 8) : RootSpec (correctionFreeCbrt (c := c)) :=
  correctionFreeCbrt_spec (by omega) (by omega)

end Fp2Cbrt

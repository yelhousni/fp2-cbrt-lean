module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace Fp2Cbrt

/-- Invert cubing on the subgroup of cubes in the norm-one torus. -/
def torusExponent (q : ℕ) : ℕ :=
  let m := (q + 1) / Nat.gcd 3 (q + 1)
  if m % 3 = 1 then (2 * m + 1) / 3 else (m + 1) / 3

private theorem gcd_three (n : ℕ) : Nat.gcd 3 n = if 3 ∣ n then 3 else 1 := by
  split_ifs with h
  · exact Nat.gcd_eq_left h
  · exact Nat.prime_three.coprime_iff_not_dvd.mpr h

theorem torusExponent_modEq (q : ℕ) (hq : ¬9 ∣ q + 1) :
    3 * torusExponent q ≡ 1 [MOD (q + 1) / Nat.gcd 3 (q + 1)] := by
  let m := (q + 1) / Nat.gcd 3 (q + 1)
  have hm : m % 3 ≠ 0 := by
    dsimp [m]; rw [gcd_three]; split_ifs <;> omega
  change 3 * (if m % 3 = 1 then (2 * m + 1) / 3 else (m + 1) / 3) ≡ 1 [MOD m]
  split_ifs with h
  · rw [show 3 * ((2 * m + 1) / 3) = 1 + 2 * m by omega]; simp [Nat.ModEq]
  · rw [show 3 * ((m + 1) / 3) = 1 + m by omega]; simp [Nat.ModEq]

variable {K : Type*} [Field K] [Fintype K] {c : K} [hns : Fact (¬ IsSquare (-c))]

open QuadraticAlgebra

private theorem omega_pow_card : (ω : QuadraticAlgebra K (-c) 0) ^ Fintype.card K = -ω := by
  have hchar : ringChar K ≠ 2 := fun h ↦ hns.out (FiniteField.isSquare_of_char_two h _)
  have hc : -c ≠ 0 := fun h ↦ hns.out (h ▸ IsSquare.zero)
  have heuler := (FiniteField.pow_dichotomy hchar hc).resolve_left
    (fun h ↦ hns.out ((FiniteField.isSquare_iff hchar hc).2 h))
  have hodd := FiniteField.odd_card_of_char_ne_two hchar
  have hdecomp : 2 * (Fintype.card K / 2) + 1 = Fintype.card K := by omega
  have hs : (ω : QuadraticAlgebra K (-c) 0) ^ 2 = algebraMap K _ (-c) := by
    rw [sq, omega_mul_omega_eq_algebraMap]; simp
  calc
    _ = (ω ^ 2) ^ (Fintype.card K / 2) * ω := by rw [← pow_mul, ← pow_succ, hdecomp]
    _ = -ω := by rw [hs, ← map_pow, heuler]; simp

/-- Quadratic conjugation is the base-cardinality Frobenius. -/
theorem star_eq_pow_card (x : QuadraticAlgebra K (-c) 0) : star x = x ^ Fintype.card K := by
  have h : (starAlgEquiv : QuadraticAlgebra K (-c) 0 ≃ₐ[K] _).toAlgHom =
      FiniteField.frobeniusAlgHom K _ := by
    apply algHom_ext
    change star ω = (ω : QuadraticAlgebra K (-c) 0) ^ Fintype.card K
    rw [omega_pow_card]; ext <;> simp
  exact DFunLike.congr_fun h x

theorem torusProjection_pow_card {x : QuadraticAlgebra K (-c) 0} (hx : x ≠ 0) :
    (x / star x) ^ (Fintype.card K + 1) = 1 := by
  rw [pow_succ, div_pow, ← star_eq_pow_card x, ← star_eq_pow_card (star x), star_star]
  field_simp [hx, star_ne_zero.mpr hx]

theorem uniformTorus_cube (hq : ¬9 ∣ Fintype.card K + 1) {x : QuadraticAlgebra K (-c) 0}
    (hx : x ≠ 0) (hcube : ∃ y, y^3 = x) :
    ((x / star x) ^ torusExponent (Fintype.card K)) ^ 3 = x / star x := by
  let n := Fintype.card K + 1
  have ht : (x / star x) ^ (n / Nat.gcd 3 n) = 1 := by
    rw [gcd_three]; split_ifs with h
    · obtain ⟨y, rfl⟩ := hcube
      have hy : y ≠ 0 := by rintro rfl; simp at hx
      rw [star_pow, ← div_pow, ← pow_mul, Nat.mul_div_cancel' h]
      exact torusProjection_pow_card hy
    · simpa using torusProjection_pow_card hx
  rw [← pow_mul, Nat.mul_comm]
  simpa using pow_eq_pow_of_modEq (torusExponent_modEq _ hq) ht

end Fp2Cbrt

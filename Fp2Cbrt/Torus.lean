module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace Fp2Cbrt

/-- The quadratic algebra with generator `ω` satisfying `ω² = -c`. -/
abbrev Fp2 (p : ℕ) (c : ZMod p) := QuadraticAlgebra (ZMod p) (-c) 0

/-- The distinguished generator `u` really satisfies the paper's relation `u² = -c`. -/
theorem generator_sq {p : ℕ} {c : ZMod p} : (QuadraticAlgebra.omega : Fp2 p c) ^ 2 =
    algebraMap (ZMod p) (Fp2 p c) (-c) := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

variable {p : ℕ} [Fact p.Prime] {c : ZMod p} [hns : Fact (¬ IsSquare (-c))]

open QuadraticAlgebra

/-- Euler's criterion gives the action of Frobenius on the quadratic generator. -/
private theorem omega_pow_prime : (ω : Fp2 p c) ^ p = -ω := by
  have hchar : ringChar (ZMod p) ≠ 2 := fun h ↦
    hns.out (FiniteField.isSquare_of_char_two h _)
  have hc : -c ≠ 0 := fun h ↦ hns.out (h ▸ IsSquare.zero)
  have heuler : (-c) ^ (p / 2) = -1 := by
    simpa only [ZMod.card] using (FiniteField.pow_dichotomy hchar hc).resolve_left
      (fun h ↦ hns.out ((FiniteField.isSquare_iff hchar hc).2 h))
  have hodd := FiniteField.odd_card_of_char_ne_two hchar
  rw [ZMod.card] at hodd
  have hdecomp : 2 * (p / 2) + 1 = p := by omega
  calc
    (ω : Fp2 p c) ^ p = (ω ^ 2) ^ (p / 2) * ω := by rw [← pow_mul, ← pow_succ, hdecomp]
    _ = -ω := by rw [generator_sq, ← map_pow, heuler]; simp

/-- Conjugation on the quadratic field is the `p`-power Frobenius. -/
theorem star_eq_pow_prime (x : Fp2 p c) : star x = x ^ p := by
  have h : (starAlgEquiv : Fp2 p c ≃ₐ[ZMod p] Fp2 p c).toAlgHom =
      FiniteField.frobeniusAlgHom (ZMod p) (Fp2 p c) := by
    apply algHom_ext
    change star ω = (ω : Fp2 p c) ^ Fintype.card (ZMod p)
    rw [ZMod.card, omega_pow_prime]
    ext <;> simp
  calc
    star x = x ^ Fintype.card (ZMod p) := DFunLike.congr_fun h x
    _ = x ^ p := by rw [ZMod.card]

/-- The quotient by the conjugate lies in the torus of order `p + 1`. -/
theorem torusProjection_pow {x : Fp2 p c} (hx : x ≠ 0) : (x / star x) ^ (p + 1) = 1 := by
  rw [pow_succ, div_pow, ← star_eq_pow_prime x, ← star_eq_pow_prime (star x), star_star]
  field_simp [hx, star_ne_zero.mpr hx]

/-- Raising the torus projection to `(p + 2) / 3` extracts its cube root. -/
theorem torusRoot_cube (hp : p % 9 = 7) {x : Fp2 p c} (hx : x ≠ 0) :
    ((x / star x) ^ ((p + 2) / 3)) ^ 3 = x / star x := by
  rw [← pow_mul, show (p + 2) / 3 * 3 = (p + 1) + 1 by omega, pow_succ,
    torusProjection_pow hx, one_mul]

end Fp2Cbrt

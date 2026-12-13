module

public import Fp2Cbrt.Fast

public section

namespace Fp2Cbrt

/-- The executable torus exponent inverts three modulo the prime-to-three cofactor. -/
theorem valuationOne_exponent {q μ : ℕ} (hsize : q + 1 = 3 * μ) (hcop : Nat.Coprime 3 μ) :
    3 * torusExponent q ≡ 1 [MOD μ] := by
  have hnd := Nat.prime_three.coprime_iff_not_dvd.mp hcop
  have hg : Nat.gcd 3 (q + 1) = 3 := Nat.gcd_eq_left ⟨μ, hsize⟩
  have h := torusExponent_modEq q (by omega)
  rwa [hg, show (q + 1) / 3 = μ by omega] at h

variable {K : Type*} [Field K] [Fintype K] {c : K} [Fact (¬ IsSquare (-c))]
local notation "E" => QuadraticAlgebra K (-c) 0

private theorem projection_pow_of_cube {μ : ℕ} (hsize : Fintype.card K + 1 = 3 * μ)
    {x : E} (hx : x ≠ 0) (hc : IsCube x) : (x / star x) ^ μ = 1 := by
  obtain ⟨y, rfl⟩ := hc
  have hy : y ≠ 0 := by rintro rfl; simp at hx
  rw [star_pow, ← div_pow, ← pow_mul, ← hsize]
  exact torusProjection_pow_card hy

omit [Fintype K] [Fact (¬ IsSquare (-c))] in
private theorem projection_root_of_period {μ e : ℕ} (he : 3 * e ≡ 1 [MOD μ])
    {t : E} (ht : t ^ μ = 1) : (t ^ e) ^ 3 = t := by
  rw [← pow_mul, Nat.mul_comm]
  simpa using pow_eq_pow_of_modEq he ht

/-- Every inverse exponent works on the torus projection of a nonzero cube. -/
theorem valuationOne_torus_cube {μ e : ℕ} (hsize : Fintype.card K + 1 = 3 * μ)
    (he : 3 * e ≡ 1 [MOD μ]) {x : E} (hx : x ≠ 0) (hc : IsCube x) :
    ((x / star x) ^ e) ^ 3 = x / star x :=
  projection_root_of_period he (projection_pow_of_cube hsize hx hc)

/-- For valuation one, cube membership is detected entirely by the torus projection. -/
theorem valuationOne_isCube_iff {μ : ℕ} (hsize : Fintype.card K + 1 = 3 * μ)
    (hcop : Nat.Coprime 3 μ) {x : E} (hx : x ≠ 0) : IsCube x ↔ (x / star x) ^ μ = 1 := by
  refine ⟨projection_pow_of_cube hsize hx, fun ht => ?_⟩
  have hm := (baseCandidate_unique (by omega) x.norm (baseCandidate x.norm)).2 rfl
  exact ⟨_, recover_quadratic hx hm (projection_root_of_period (valuationOne_exponent hsize hcop) ht)⟩

end Fp2Cbrt

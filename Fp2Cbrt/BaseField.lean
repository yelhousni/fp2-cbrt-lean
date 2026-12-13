module

public import Mathlib.FieldTheory.Finite.Basic

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K] [Fintype K]

private theorem pow_period (x : K) {e j k : ℕ} (hj : j ≠ 0)
    (he : e = j + (Fintype.card K - 1) * k) : x ^ e = x ^ j := by
  by_cases hx : x = 0
  · subst x
    simp [zero_pow, hj, show e ≠ 0 by omega]
  · rw [he, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one _ hx, one_pow, mul_one]

/-- Correction-free base-field candidate, including the bijective cubing case. -/
def baseCandidate (n : K) : K :=
  let q := Fintype.card K
  n ^ (if q % 3 = 2 then (2 * q - 1) / 3 else if q % 9 = 4 then
    (2 * q + 1) / 9 else (q + 2) / 9)

theorem baseCandidate_of_two_mod_three (hq : Fintype.card K % 3 = 2) (n : K) :
    baseCandidate n = n ^ ((2 * Fintype.card K - 1) / 3) := by simp [baseCandidate, hq]

/-- When cubing is bijective, the candidate is its inverse on all elements, including zero. -/
theorem baseCandidate_unique (hq : Fintype.card K % 3 = 2) (n x : K) :
    x ^ 3 = n ↔ x = baseCandidate n := by
  have h (y : K) : y ^ (3 * ((2 * Fintype.card K - 1) / 3)) = y := by
    simpa using pow_period y (j := 1) (k := 2) (by decide)
      (e := 3 * ((2 * Fintype.card K - 1) / 3)) (by omega)
  simp only [baseCandidate, hq, ↓reduceIte]
  constructor
  · rintro rfl
    rw [← pow_mul, h]
  · rintro rfl
    rw [← pow_mul, Nat.mul_comm, h]

theorem baseCandidate_cube (hq : Fintype.card K % 9 = 2 ∨ Fintype.card K % 9 = 4 ∨
    Fintype.card K % 9 = 5 ∨ Fintype.card K % 9 = 7) {n : K} (hn : ∃ a, a ^ 3 = n) :
    (baseCandidate n) ^ 3 = n := by
  by_cases h : Fintype.card K % 3 = 2
  · exact (baseCandidate_unique h _ _).2 rfl
  obtain ⟨a, rfl⟩ := hn
  simp only [baseCandidate, h, ↓reduceIte, ← pow_mul]
  split
  · apply pow_period a (k := 2) (by decide); omega
  · apply pow_period a (k := 1) (by decide); omega

/-- A single long exponentiation shared between a candidate and two reciprocals.
The components are `(m₀, n⁻¹, U⁻¹)` for the exponents in the helper table. -/
def fusedExp (h s a b : ℕ) (U n : K) : K × K × K :=
  let U₂ := U ^ 2
  let U₃ := U₂ * U
  let w := U₃ * n
  let t := w ^ h
  let χ := w * t ^ s
  let wi := χ ^ a * t ^ b
  let ui := U₂ * n * wi
  (χ * ui, U₃ * wi, ui)

/-- The extraction exponents give the reciprocal regardless of cubic residuosity. -/
theorem fused_reciprocal {w : K} (hw : w ≠ 0) {h s a b : ℕ}
    (he : a + (a * s + b) * h + 2 = Fintype.card K) :
    (w * (w ^ h) ^ s) ^ a * (w ^ h) ^ b = w⁻¹ := by
  rw [← div_one ((w * (w ^ h) ^ s) ^ a * (w ^ h) ^ b), inv_eq_one_div, div_eq_div_iff (by simp) hw, one_mul]
  rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ]
  convert FiniteField.pow_card_sub_one_eq_one w hw using 2
  rw [← he]; simp; ring

/-- Identifies all three components without assuming the candidate is a cube root. -/
theorem fusedExp_eq {h s a b : ℕ} {U n : K} (hU : U ≠ 0) (hn : n ≠ 0)
    (he : a + (a * s + b) * h + 2 = Fintype.card K) :
    fusedExp h s a b U n = ((U ^ 3 * n) ^ (h * s + 1) * U⁻¹, n⁻¹, U⁻¹) := by
  let w := U ^ 3 * n
  have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hU) hn
  dsimp only [fusedExp]
  rw [← pow_succ U 2]
  change ((w * (w ^ h) ^ s) * _, _, _) = _
  rw [fused_reciprocal hw he, ← pow_mul, ← pow_succ']
  have hui : U ^ 2 * n * w⁻¹ = U⁻¹ := by dsimp [w]; field_simp
  have hni : U ^ 3 * w⁻¹ = n⁻¹ := by dsimp [w]; field_simp
  rw [hui, hni]

private structure Recipe where
  h : ℕ
  s : ℕ
  a : ℕ
  b : ℕ

private def recipe (q : ℕ) : Recipe :=
  if q % 9 = 7 then ⟨q / 9, 1, 5, 4⟩ else if q % 9 = 4 then ⟨q / 9, 2, 2, 5⟩
  else if q % 27 = 10 then ⟨q / 27, 2, 8, 11⟩ else ⟨q / 27, 1, 17, 10⟩

/-- Standalone table exponentiation, omitting both reciprocal computations. -/
def tableCandidate (n : K) : K :=
  let r := recipe (Fintype.card K)
  n * (n ^ r.h) ^ r.s

/-- The four helper recipes (the last branch is specified for `q ≡ 19 mod 27`). -/
def fusedTable (U n : K) : K × K × K :=
  let r := recipe (Fintype.card K)
  fusedExp r.h r.s r.a r.b U n

private theorem recipe_exponents {q : ℕ}
    (hq : q % 9 = 4 ∨ q % 9 = 7 ∨ q % 27 = 10 ∨ q % 27 = 19) :
    let r := recipe q
    r.a + (r.a * r.s + r.b) * r.h + 2 = q := by
  unfold recipe
  split <;> (try split) <;> (try split) <;> dsimp <;> omega

private theorem fusedTable_pow {U n : K} (hU : U ≠ 0) (hn : n ≠ 0) (hc : ∃ x, x ^ 3 = n)
    {j k : ℕ} (hj : j ≠ 0)
    (hq : Fintype.card K % 9 = 4 ∨ Fintype.card K % 9 = 7 ∨
      Fintype.card K % 27 = 10 ∨ Fintype.card K % 27 = 19)
    (he : let r := recipe (Fintype.card K)
          3 * (r.h * r.s + 1) * (3 * j) = 3 * j + (Fintype.card K - 1) * k) :
    (fusedTable U n).2.1 = n⁻¹ ∧ (fusedTable U n).2.2 = U⁻¹ ∧
      (fusedTable U n).1 ^ (3 * j) = n ^ j := by
  obtain ⟨x, rfl⟩ := hc
  rw [fusedTable, fusedExp_eq hU hn (recipe_exponents hq)]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [← mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, pow_period _ (by omega : 3 * j ≠ 0) he,
    mul_pow, inv_pow, ← pow_mul]
  field_simp

/-- Correction-free helper cases: both reciprocal outputs and a genuine cube root. -/
theorem fusedTable_spec (hq : Fintype.card K % 9 = 4 ∨ Fintype.card K % 9 = 7)
    {U n : K} (hU : U ≠ 0) (hn : n ≠ 0) (hc : ∃ x, x ^ 3 = n) :
    (fusedTable U n).2.1 = n⁻¹ ∧ (fusedTable U n).2.2 = U⁻¹ ∧
      (fusedTable U n).1 ^ 3 = n := by
  let q := Fintype.card K
  have hq' : q % 9 = 4 ∨ q % 9 = 7 := hq
  have he : let r := recipe q
            3 * (r.h * r.s + 1) * (3 * 1) = 3 * 1 + (q - 1) * (if q % 9 = 7 then 1 else 2) := by
    unfold recipe; split <;> (try split) <;> (try split) <;> simp_all <;> omega
  simpa using fusedTable_pow hU hn hc (by decide : 1 ≠ 0) (by tauto) he

/-- In the two higher-valuation cases the reciprocals are exact, but the cube of
`m₀` is specified only up to a cube root of unity: `(m₀³)³ = n³`. -/
theorem fusedTable_high_spec (hq : Fintype.card K % 27 = 10 ∨ Fintype.card K % 27 = 19)
    {U n : K} (hU : U ≠ 0) (hn : n ≠ 0) (hc : ∃ x, x ^ 3 = n) :
    (fusedTable U n).2.1 = n⁻¹ ∧ (fusedTable U n).2.2 = U⁻¹ ∧
      (fusedTable U n).1 ^ 9 = n ^ 3 := by
  let q := Fintype.card K
  have hq' : q % 27 = 10 ∨ q % 27 = 19 := hq
  have he : let r := recipe q
            3 * (r.h * r.s + 1) * (3 * 3) = 3 * 3 + (q - 1) * (if q % 27 = 10 then 2 else 1) := by
    have h7 : q % 9 ≠ 7 := by omega
    have h4 : q % 9 ≠ 4 := by omega
    by_cases h : q % 27 = 10 <;> simp [recipe, h7, h4, h] <;> omega
  exact fusedTable_pow hU hn hc (by decide : 3 ≠ 0) (by tauto) he

private theorem tableCandidate_eq {n : K} (hn : n ≠ 0)
    (hq : Fintype.card K % 9 = 4 ∨ Fintype.card K % 9 = 7 ∨
      Fintype.card K % 27 = 10 ∨ Fintype.card K % 27 = 19) :
    tableCandidate n = (fusedTable 1 n).1 := by
  rw [fusedTable, fusedExp_eq one_ne_zero hn (recipe_exponents hq)]
  simp [tableCandidate, pow_succ', pow_mul]

theorem tableCandidate_cube (hq : Fintype.card K % 9 = 4 ∨ Fintype.card K % 9 = 7)
    {n : K} (hc : ∃ x, x ^ 3 = n) : tableCandidate n ^ 3 = n := by
  by_cases hn : n = 0
  · simp [hn, tableCandidate]
  · rw [tableCandidate_eq hn (by tauto)]
    exact (fusedTable_spec hq one_ne_zero hn hc).2.2

theorem tableCandidate_ninth (hq : Fintype.card K % 27 = 10 ∨ Fintype.card K % 27 = 19)
    {n : K} (hc : ∃ x, x ^ 3 = n) : tableCandidate n ^ 9 = n ^ 3 := by
  by_cases hn : n = 0
  · simp [hn, tableCandidate]
  · rw [tableCandidate_eq hn (by tauto)]
    exact (fusedTable_high_spec hq one_ne_zero hn hc).2.2

end Fp2Cbrt

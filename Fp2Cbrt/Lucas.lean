module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Fp2Cbrt

open QuadraticAlgebra

/-- Adjacent Lucas values `(Vₑ(τ), Vₑ₊₁(τ))` for parameter `Q = 1`.
Each recursive call drops one binary digit. Both branches use one product and one square. -/
@[expose] def lucasPair {R : Type*} [CommRing R] (τ : R) (e : ℕ) : R × R :=
  if e = 0 then (2, τ)
  else if e = 1 then (τ, τ ^ 2 - 2)
  else
    let (v, w) := lucasPair τ (e / 2)
    let u := v * w - τ
    if e % 2 = 0 then (v ^ 2 - 2, u) else (u, w ^ 2 - 2)
termination_by e
decreasing_by omega

section Ladder

variable {R : Type*} [CommRing R] {a b : R}

private theorem trace_product (z w : QuadraticAlgebra R a b) :
    trace z * trace w = trace (z * w) + trace (star z * w) := by
  calc
    _ = trace (trace z • w) := by rw [map_smul]; rfl
    _ = _ := by rw [Algebra.smul_def, algebraMap_trace_eq_add_star, add_mul, map_add]

private theorem trace_square (z : QuadraticAlgebra R a b) (hz : z.norm = 1) :
    trace z ^ 2 - 2 = trace (z ^ 2) := by
  rw [sq, trace_product, mul_comm (star z), ← algebraMap_norm_eq_mul_star, hz, map_one,
    trace_one, add_sub_cancel_right, sq]

private theorem trace_middle (z α : QuadraticAlgebra R a b) (hz : z.norm = 1) :
    trace z * trace (z * α) - trace α = trace (z ^ 2 * α) := by
  rw [trace_product, ← mul_assoc (star z), mul_comm (star z), ← algebraMap_norm_eq_mul_star,
    hz, map_one, one_mul, add_sub_cancel_right, sq, mul_assoc]

/-- The binary ladder maintains the two consecutive traces of powers of any norm-one
quadratic element, even over a base ring. -/
theorem lucasPair_trace (α : QuadraticAlgebra R a b) (hα : α.norm = 1) (e : ℕ) :
    lucasPair (trace α) e = (trace (α ^ e), trace (α ^ (e + 1))) := by
  have hn (m : ℕ) : (α ^ m).norm = 1 := by simp [map_pow, hα]
  have hd (m : ℕ) : trace (α ^ m) ^ 2 - 2 = trace (α ^ (m * 2)) := by
    rw [pow_mul, trace_square _ (hn m)]
  have hu (m : ℕ) : trace (α ^ m) * trace (α ^ (m + 1)) - trace α =
      trace (α ^ (m * 2 + 1)) := by
    rw [pow_succ, pow_succ, pow_mul, trace_middle _ _ (hn m)]
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [lucasPair]
    split
    · next he => subst e; simp
    · split
      · next he => subst e; simpa using trace_square α hα
      · rw [ih (e / 2) (by omega)]
        dsimp only
        split
        · next hbit => rw [hd, hu, show e / 2 * 2 = e by omega]
        · next hbit => rw [hu, hd, show e / 2 * 2 + 1 = e by omega,
                            show (e / 2 + 1) * 2 = e + 1 by omega]

end Ladder

section Coordinates

variable {K : Type*} [Field K] {c : K}

/-- Coordinates of the torus projection, using the norm and its supplied inverse. -/
@[expose] def projectionCoords (x : QuadraticAlgebra K (-c) 0) (n nInv : K) :
    QuadraticAlgebra K (-c) 0 :=
  ⟨(2 * x.re ^ 2 - n) * nInv, 2 * (x.re * x.im) * nInv⟩

/-- Fused-exponentiation input `U = -16 c n (x₀x₁)²`. -/
@[expose] def adjacentU (x : QuadraticAlgebra K (-c) 0) (n : K) : K :=
  -16 * c * n * (x.re * x.im) ^ 2

/-- Inversion-free recovery factor `k`, using the fused output `U⁻¹`. -/
@[expose] def adjacentScale (b n uInv : K) : K := 2 * b * (n ^ 3 * uInv)

/-- Okeya–Sakurai recovery from the traces of `γ` and `γα`. -/
@[expose] def recoverAdjacent (α : QuadraticAlgebra K (-c) 0) (v w k : K) :
    QuadraticAlgebra K (-c) 0 :=
  let w₀ := w - α.re * v
  let w₁ := α.im * v
  ⟨-c * w₁ * k, w₀ * k⟩

/-- Given the precomputed norm and inverses, the hot path uses only base-field
arithmetic and a binary Lucas ladder, with no extension-field powering or inversion. -/
@[expose] def fastGamma (x : QuadraticAlgebra K (-c) 0) (e : ℕ) (n nInv uInv : K) :
    QuadraticAlgebra K (-c) 0 :=
  let α := projectionCoords x n nInv
  let (v, w) := lucasPair (2 * α.re) e
  recoverAdjacent α v w (adjacentScale α.im n uInv)

/-- `U = -4 c n³ B²` turns the multiplication-only scale into `-1/(2cB)`. -/
theorem adjacentScale_eq_neg_div {b c n u : K} (h₂ : (2 : K) ≠ 0) (hc : c ≠ 0)
    (hb : b ≠ 0) (hn : n ≠ 0) (hu : u = -4 * c * n ^ 3 * b ^ 2) :
    adjacentScale b n u⁻¹ = -1 / (2 * c * b) := by
  rw [adjacentScale, hu, show (4 : K) = 2 * 2 by ring]
  field_simp [h₂, hc, hb, hn]

/-- The adjacent trace gives `-2cBD`, while `B` times the first trace gives `2BC`.
A scale `k` satisfying `2cBk = -1` therefore recovers both coordinates. -/
theorem recoverAdjacent_eq (α γ : QuadraticAlgebra K (-c) 0) {k : K}
    (hk : 2 * c * α.im * k = -1) : recoverAdjacent α (trace γ) (trace (γ * α)) k = γ := by
  ext <;> simp only [recoverAdjacent, trace_def, re_mul, zero_mul, add_zero]
  · calc
      _ = -(2 * c * α.im * k) * γ.re := by ring
      _ = _ := by simp [hk]
  · calc
      _ = -(2 * c * α.im * k) * γ.im := by ring
      _ = _ := by simp [hk]

variable [Fact (¬ IsSquare (-c))]

/-- Coordinate implementation of `x / star x`, including Lean's totalized zero case. -/
theorem projectionCoords_eq_div_star (x : QuadraticAlgebra K (-c) 0) :
    projectionCoords x x.norm x.norm⁻¹ = x / star x := by
  rw [div_eq_mul_inv, QuadraticAlgebra.inv_def, norm_star, star_star, Algebra.mul_smul_comm]
  ext <;> simp [projectionCoords, norm_def] <;> ring

private theorem coeff_ne_zero : c ≠ 0 := fun h ↦
  Fact.out (p := ¬ IsSquare (-c)) (by simp [h])

private theorem norm_ne_zero_of_re {x : QuadraticAlgebra K (-c) 0} (hre : x.re ≠ 0) :
    x.norm ≠ 0 := norm_eq_zero_iff_eq_zero.not.mpr fun h ↦ hre (by simp [h])

/-- Away from the axes the fused `U` denominator cannot vanish. -/
theorem adjacentU_ne_zero (x : QuadraticAlgebra K (-c) 0) (h₂ : (2 : K) ≠ 0)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) : adjacentU x x.norm ≠ 0 := by
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 2 ^ 4 by ring]; exact pow_ne_zero _ h₂
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h16) coeff_ne_zero)
    (norm_ne_zero_of_re hre)) (pow_ne_zero _ (mul_ne_zero hre him))

/-- Refinement of the inversion-free binary computation to direct torus powering. -/
theorem fastGamma_eq_pow (x : QuadraticAlgebra K (-c) 0) (e : ℕ) (h₂ : (2 : K) ≠ 0)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    fastGamma x e x.norm x.norm⁻¹ (adjacentU x x.norm)⁻¹ = (x / star x) ^ e := by
  let α := projectionCoords x x.norm x.norm⁻¹
  have ha : α = x / star x := projectionCoords_eq_div_star x
  have hx : x ≠ 0 := fun h ↦ hre (by simp [h])
  have hn := norm_ne_zero_of_re hre
  have hα : α.norm = 1 := by
    have h := congrArg norm (div_mul_cancel₀ x (star_ne_zero.mpr hx))
    rw [map_mul, norm_star, ← ha] at h
    exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)
  have hb : α.im ≠ 0 := mul_ne_zero (mul_ne_zero h₂ (mul_ne_zero hre him)) (inv_ne_zero hn)
  have hu : adjacentU x x.norm = -4 * c * x.norm ^ 3 * α.im ^ 2 := by
    change -16 * c * x.norm * (x.re * x.im) ^ 2 =
      -4 * c * x.norm ^ 3 * (2 * (x.re * x.im) * x.norm⁻¹) ^ 2
    field_simp [hn]
    ring
  have hk : 2 * c * α.im * adjacentScale α.im x.norm (adjacentU x x.norm)⁻¹ = -1 := by
    rw [adjacentScale_eq_neg_div h₂ coeff_ne_zero hb hn hu]
    field_simp [h₂, coeff_ne_zero (c := c), hb]
  have ht : 2 * α.re = trace α := by simp [trace_def]
  change (let (v, w) := lucasPair (2 * α.re) e; recoverAdjacent α v w
    (adjacentScale α.im x.norm (adjacentU x x.norm)⁻¹)) = _
  rw [ht, lucasPair_trace α hα e]
  simpa only [pow_succ, ← ha] using recoverAdjacent_eq α (α ^ e) hk

end Coordinates

end Fp2Cbrt

module

public import Fp2Cbrt.Lucas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Fp2Cbrt

open QuadraticAlgebra

variable {K : Type*} [Field K] {c : K}
local notation "E" => QuadraticAlgebra K (-c) 0

/-- Recover the two coordinates of a cube root from its norm and projection trace. -/
@[expose] def traceRecover (x : E) (m σ : K) : E :=
  ⟨x.re / (m * (σ - 1)), x.im / (m * (σ + 1))⟩

variable [Fact (¬ IsSquare (-c))]

/-- The two scalar factors multiply the root coordinates into the coordinates of the cube. -/
theorem traceRecover_coords (z : E) :
    (z ^ 3).re = z.re * (z.norm * (trace (z / star z) - 1)) ∧
    (z ^ 3).im = z.im * (z.norm * (trace (z / star z) + 1)) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_eq_zero_iff_eq_zero.not.mpr hz
  have ht : z.norm * trace (z / star z) = 2 * (2 * z.re ^ 2 - z.norm) := by
    rw [← projectionCoords_eq_div_star]
    simp only [trace_def, projectionCoords, zero_mul, add_zero]
    field_simp [hn]
  rw [mul_sub, mul_add, ht, mul_one]
  constructor <;> simp [pow_succ, norm_def] <;> ring

/-- Neither scalar denominator can vanish if both coordinates of the cube are nonzero. -/
theorem traceRecover_denoms_ne_zero {x z : E} (hre : x.re ≠ 0) (him : x.im ≠ 0)
    (hz : z ^ 3 = x) :
    z.norm * (trace (z / star z) - 1) ≠ 0 ∧ z.norm * (trace (z / star z) + 1) ≠ 0 := by
  obtain ⟨hr, hi⟩ := traceRecover_coords z
  rw [hz] at hr hi
  exact ⟨fun h ↦ hre (by simp [hr, h]), fun h ↦ him (by simp [hi, h])⟩

/-- On mixed inputs, scalar-trace recovery returns the root with the given norm and trace. -/
theorem traceRecover_eq {x z : E} (hre : x.re ≠ 0) (him : x.im ≠ 0) (hz : z ^ 3 = x) :
    traceRecover x z.norm (trace (z / star z)) = z := by
  obtain ⟨hr, hi⟩ := traceRecover_coords z
  rw [hz] at hr hi
  obtain ⟨hdr, hdi⟩ := traceRecover_denoms_ne_zero hre him hz
  exact QuadraticAlgebra.ext ((div_eq_iff hdr).mpr hr) ((div_eq_iff hdi).mpr hi)

end Fp2Cbrt

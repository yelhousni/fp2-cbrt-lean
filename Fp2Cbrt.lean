module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Fp2Cbrt

/-- In coordinates with `u² = -c`, the norm of a product is the product of the norms. -/
theorem norm_mul_coords {R : Type*} [CommRing R] (c a b d e : R) :
    (a * d - c * b * e) ^ 2 + c * (a * e + b * d) ^ 2 =
      (a ^ 2 + c * b ^ 2) * (d ^ 2 + c * e ^ 2) := by
  ring

/-- Recovery in Algorithm 1: given a cube root `m` of the norm and a cube root `γ`
of the torus projection, `x * conj γ / m` is a cube root of `x`. The base-field
value `m` is viewed in the extension. No particular choice of cube root is needed. -/
theorem recover_cube {E : Type*} [Field E] (conj : E ≃+* E)
    (hinv : Function.Involutive conj) {x m γ : E} (hx : x ≠ 0)
    (hm : m ^ 3 = x * conj x) (hγ : γ ^ 3 = x / conj x) :
    (x * conj γ / m) ^ 3 = x := by
  have hc : conj γ ^ 3 = conj x / x := by
    simpa only [map_pow, map_div₀, hinv x] using congrArg conj hγ
  have hx' : conj x ≠ 0 := fun h => hx (conj.injective (h.trans (map_zero conj).symm))
  rw [div_pow, mul_pow, hc, hm]
  field_simp [hx, hx']

end Fp2Cbrt

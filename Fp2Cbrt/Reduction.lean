module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.FieldSimp

public section

namespace Fp2Cbrt

/-- A cube may be zero; the witness is not required to be a distinguished root. -/
abbrev IsCube {R : Type*} [Monoid R] (x : R) : Prop := ∃ y : R, y ^ 3 = x

/-- The contract for a partial cube-root routine, including rejection of noncubes. -/
structure RootSpec {R : Type*} [Monoid R] (root : R → Option R) : Prop where
  sound {x z : R} : root x = some z → z ^ 3 = x
  complete {x : R} : IsCube x → ∃ z, root x = some z

theorem RootSpec.none_iff {R : Type*} [Monoid R] {root : R → Option R}
    (h : RootSpec root) (x : R) : root x = none ↔ ¬ IsCube x := by
  constructor
  · intro hnone hcube
    obtain ⟨z, hz⟩ := h.complete hcube
    simp [hnone] at hz
  · intro hn
    cases hz : root x with
    | none => rfl
    | some z => exact (hn ⟨z, h.sound hz⟩).elim

/-- Check a candidate without modifying it. -/
@[expose] def checkCube {R : Type*} [Monoid R] [DecidableEq R] (x z : R) : Option R :=
  if z ^ 3 = x then some z else none

theorem checkCube_sound {R : Type*} [Monoid R] [DecidableEq R] {x y z : R}
    (h : checkCube x y = some z) : z ^ 3 = x := by
  unfold checkCube at h
  split at h
  · next hy => exact Option.some.inj h ▸ hy
  · contradiction

/-- Recovery in Algorithm 1: given a cube root `m` of the norm and a cube
  root `γ`
of the torus projection, `x * conj γ / m` is a cube root of `x`. The
base-field value `m` is viewed in the extension. No particular choice of
cube root is needed. -/
theorem recover_cube {E : Type*} [Field E] (conj : E ≃+* E)
    (hinv : Function.Involutive conj) {x m γ : E} (hx : x ≠ 0)
    (hm : m ^ 3 = x * conj x) (hγ : γ ^ 3 = x / conj x) :
    (x * conj γ / m) ^ 3 = x := by
  have hc : conj γ ^ 3 = conj x / x := by
    simpa only [map_pow, map_div₀, hinv x] using congrArg conj hγ
  have hx' : conj x ≠ 0 := fun h => hx (conj.injective (h.trans (map_zero conj).symm))
  rw [div_pow, mul_pow, hc, hm]
  field_simp [hx, hx']

/-- Algebraic reduction, independent of characteristic, finiteness or a choice of basis.
The sole norm compatibility law says that its image in `L` is `x * conj x`.
The right witness `γ` must be a root **in the norm-one torus**. -/
theorem cube_iff_norm_and_torus {K L : Type*} [Field K] [Field L] [Algebra K L]
    (conj : L ≃+* L) (hinv : Function.Involutive conj) (N : L →* K)
    (hN : ∀ z, algebraMap K L (N z) = z * conj z) {x : L} (hx : x ≠ 0) :
    IsCube x ↔ IsCube (N x) ∧ ∃ γ : L, N γ = 1 ∧ γ ^ 3 = x / conj x := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by rintro rfl; simp at hx
    have hcy : conj y ≠ 0 := (map_ne_zero_iff conj conj.injective).2 hy
    refine ⟨⟨N y, (map_pow N y 3).symm⟩, y / conj y, ?_, ?_⟩
    · apply (algebraMap K L).injective
      rw [hN, map_one, map_div₀, hinv]
      field_simp
    · rw [div_pow, map_pow]
  · rintro ⟨⟨m, hm⟩, γ, _, hγ⟩
    refine ⟨_, recover_cube (m := algebraMap K L m) conj hinv hx ?_ hγ⟩
    rw [← map_pow, hm, hN]

section

variable {K : Type*} [Field K] {c : K} [Fact (¬ IsSquare (-c))]

/-- The cube criterion specialized to the concrete quadratic model used by the algorithm. -/
theorem quadratic_cube_iff {x : QuadraticAlgebra K (-c) 0} (hx : x ≠ 0) :
    IsCube x ↔ IsCube x.norm ∧ ∃ γ, γ.norm = 1 ∧ γ ^ 3 = x / star x :=
  cube_iff_norm_and_torus (K := K) QuadraticAlgebra.starAlgEquiv.toRingEquiv
    (fun y => star_star y) QuadraticAlgebra.norm QuadraticAlgebra.algebraMap_norm_eq_mul_star hx

end

end Fp2Cbrt

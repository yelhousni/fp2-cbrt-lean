module

public import Fp2Cbrt.NormRoot
public import Fp2Cbrt.Torus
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

section QuadraticField

variable {p : ℕ} {c : ZMod p}

/-- Norm in the coordinates used in the paper, with no primality assumption needed. -/
theorem norm_coords (x : Fp2 p c) : x.norm = x.re ^ 2 + c * x.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

variable [Fact p.Prime] [Fact (¬ IsSquare (-c))]

/-- Specialize abstract recovery to the actual conjugation and a *base-field* norm root. -/
theorem recover_fp2 {x γ : Fp2 p c} {m : ZMod p} (hx : x ≠ 0)
    (hm : m ^ 3 = x.norm) (hγ : γ ^ 3 = x / star x) :
    (x * star γ / algebraMap (ZMod p) (Fp2 p c) m) ^ 3 = x := by
  refine recover_cube (E := Fp2 p c) (x := x) (γ := γ)
    (m := algebraMap (ZMod p) (Fp2 p c) m) QuadraticAlgebra.starAlgEquiv.toRingEquiv
    (fun y => star_star y) hx ?_ hγ
  change (algebraMap (ZMod p) (Fp2 p c) m) ^ 3 = x * star x
  rw [← map_pow, hm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

/-- The direct-power reference algorithm for `p ≡ 7 (mod 9)`. Completeness needs that
congruence; checking the candidate before returning it guarantees soundness regardless. -/
@[expose] def cbrtRef (x : Fp2 p c) : Option (Fp2 p c) :=
  if x = 0 then some 0 else
    let m := x.norm ^ ((p + 2) / 9)
    let γ := (x / star x) ^ ((p + 2) / 3)
    let z := x * star γ / algebraMap (ZMod p) (Fp2 p c) m
    if z ^ 3 = x then some z else none

omit [Fact (¬ IsSquare (-c))] in
theorem cbrtRef_sound {x z : Fp2 p c} (h : cbrtRef x = some z) : z ^ 3 = x := by
  by_cases hx : x = 0
  · subst x
    have hz : z = 0 := by simpa [cbrtRef] using h.symm
    simp [hz]
  · simp only [cbrtRef, ite_eq_right hx] at h
    split at h
    · next hroot => exact Option.some.inj h ▸ hroot
    · contradiction

theorem cbrtRef_complete (hp : p % 9 = 7) {x : Fp2 p c} (hcube : ∃ y, y ^ 3 = x) :
    ∃ z, cbrtRef x = some z := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [cbrtRef, hx]⟩
  obtain ⟨y, hy⟩ := hcube
  have hn : ∃ a : ZMod p, a ^ 3 = x.norm := ⟨y.norm, by rw [← hy, map_pow]⟩
  have hz := recover_fp2 hx (normRoot_cube hp hn) (torusRoot_cube hp hx)
  simp only [cbrtRef, ite_eq_right hx, ite_eq_left hz]
  exact ⟨_, rfl⟩

/-- A failed return certifies that no cube root exists, not just that this candidate failed. -/
theorem cbrtRef_eq_none_iff (hp : p % 9 = 7) (x : Fp2 p c) :
    cbrtRef x = none ↔ ¬ ∃ y, y ^ 3 = x := by
  constructor
  · intro hnone hcube
    obtain ⟨z, hz⟩ := cbrtRef_complete hp hcube
    simp [hnone] at hz
  · intro h
    cases hz : cbrtRef x with
    | none => rfl
    | some z => exact (h ⟨z, cbrtRef_sound hz⟩).elim

end QuadraticField

end Fp2Cbrt

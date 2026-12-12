module

public import Fp2Cbrt.Reduction
public import Fp2Cbrt.UniformTorus
import Mathlib.Tactic.Ring

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "ι" => algebraMap K E
local notation "u" => (QuadraticAlgebra.omega : E)

section

variable [Fact (¬ IsSquare (-c))]

/-- Any base-field cube root of the norm can be combined with any torus root. -/
theorem recover_quadratic {x γ : E} {m : K} (hx : x ≠ 0) (hm : m ^ 3 = x.norm)
    (hγ : γ ^ 3 = x / star x) : (x * star γ / ι m) ^ 3 = x := by
  refine recover_cube (x := x) (γ := γ) (m := ι m)
    QuadraticAlgebra.starAlgEquiv.toRingEquiv (fun y => star_star y) hx ?_ hγ
  change (ι m) ^ 3 = x * star x
  rw [← map_pow, hm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

omit [Fact (¬ IsSquare (-c))] in
/-- A quadratic extension introduces no new cubes among the base-field elements. -/
theorem isCube_embed_iff (a : K) : IsCube (ι a) ↔ IsCube a := by
  constructor
  · rintro ⟨y, hy⟩
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    have h : y.norm ^ 3 = a ^ 2 := by
      rw [← map_pow, hy, QuadraticAlgebra.norm_algebraMap]
    refine ⟨a / y.norm, ?_⟩
    rw [div_pow, h]; field_simp
  · rintro ⟨b, rfl⟩
    exact ⟨ι b, (map_pow ι b 3).symm⟩

/-- Extract the base-field inputs used on the two coordinate axes. -/
private theorem imaginary_factor (x : E) (hx : x.re = 0) : x = ι (x.im / (-c)) * u ^ 3 := by
  have hc : -c ≠ 0 := fun h => (Fact.out (p := ¬ IsSquare (-c))) (h ▸ IsSquare.zero)
  have hc' : c ≠ 0 := neg_ne_zero.mp hc
  ext <;> simp [pow_succ, QuadraticAlgebra.omega, hx]
  field_simp [hc']

private theorem imaginary_axis_iff (x : E) (hx : x.re = 0) :
    IsCube x ↔ IsCube (x.im / (-c)) := by
  have hu : u ≠ 0 := by intro h; simpa [QuadraticAlgebra.omega] using congrArg QuadraticAlgebra.im h
  rw [← isCube_embed_iff (c := c)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / u, ?_⟩
    rw [div_pow, hy, div_eq_iff (pow_ne_zero _ hu)]
    exact imaginary_factor x hx
  · rintro ⟨y, hy⟩
    exact ⟨y * u, by rw [mul_pow, hy, ← imaginary_factor x hx]⟩

end

/-- Dispatch the axes before the main path; validate the returned candidate, never adjust it. -/
@[expose] def axisChecked [DecidableEq K] (base : K → Option K) (main : E → Option E)
    (x : E) : Option E :=
  let candidate := if x.im = 0 then (base x.re).map ι
    else if x.re = 0 then (base (x.im / (-c))).map (fun r => ι r * u)
    else main x
  candidate.bind (checkCube x)

variable [DecidableEq K]

theorem axisChecked_spec [Fact (¬ IsSquare (-c))] {base : K → Option K} (hb : RootSpec base)
    {main : E → Option E} (hm : ∀ x : E, x.re ≠ 0 → x.im ≠ 0 → IsCube x →
      ∃ z, main x = some z ∧ z ^ 3 = x) : RootSpec (axisChecked base main) := by
  constructor
  · intro x z h
    unfold axisChecked at h
    obtain ⟨y, _, hy⟩ := Option.bind_eq_some_iff.mp h
    exact checkCube_sound hy
  · intro x hcube
    by_cases hi : x.im = 0
    · have he : ι x.re = x := by ext <;> simp [hi]
      obtain ⟨r, hr⟩ := hb.complete ((isCube_embed_iff (c := c) x.re).mp (he ▸ hcube))
      have hz : (ι r) ^ 3 = x := by rw [← map_pow, hb.sound hr, he]
      exact ⟨ι r, by simp [axisChecked, hi, hr, checkCube, hz]⟩
    by_cases hr : x.re = 0
    · obtain ⟨r, h⟩ := hb.complete ((imaginary_axis_iff x hr).mp hcube)
      have hz : (ι r * u) ^ 3 = x := by
        rw [mul_pow, ← map_pow, hb.sound h, ← imaginary_factor x hr]
      exact ⟨ι r * u, by simp [axisChecked, hi, hr, h, checkCube, hz]⟩
    obtain ⟨z, h, hz⟩ := hm x hr hi hcube
    exact ⟨z, by simp [axisChecked, hi, hr, h, checkCube, hz]⟩

variable [Fintype K]

/-- Generic direct-power algorithm with a supplied base-field cube-root routine. -/
@[expose] def torusCbrt (base : K → Option K) : E → Option E :=
  axisChecked base fun x => (base x.norm).map fun m =>
    x * star ((x / star x) ^ torusExponent (Fintype.card K)) / ι m

theorem torusCbrt_spec [Fact (¬ IsSquare (-c))] (hq : ¬ 9 ∣ Fintype.card K + 1)
    {base : K → Option K} (hb : RootSpec base) : RootSpec (torusCbrt (c := c) base) := by
  apply axisChecked_spec hb
  intro x hr _ hcube
  have hx : x ≠ 0 := fun h => hr (h ▸ rfl)
  obtain ⟨m, hm⟩ := hb.complete ((quadratic_cube_iff hx).mp hcube).1
  refine ⟨_, ?_, recover_quadratic hx (hb.sound hm) (uniformTorus_cube hq hx hcube)⟩
  simp [hm]

end Fp2Cbrt

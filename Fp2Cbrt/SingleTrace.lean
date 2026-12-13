module

public import Fp2Cbrt.TraceRecovery
public import Fp2Cbrt.ValuationOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Fp2Cbrt

open QuadraticAlgebra

variable {K : Type*} [Field K] {c : K}
local notation "E" => QuadraticAlgebra K (-c) 0
local notation "ι" => algebraMap K E

section
variable [Fact (¬ IsSquare (-c))]

private theorem projection_norm_one {x : E} (hx : x ≠ 0) : (x / star x).norm = 1 := by
  have hn : x.norm ≠ 0 := norm_eq_zero_iff_eq_zero.not.mpr hx
  have h := congrArg norm (div_mul_cancel₀ x (star_ne_zero.mpr hx))
  rw [map_mul, norm_star] at h
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)

/-- The recovered root has the *selected* torus projection, independently of which
cube root of `x` was used to establish existence. Cubing on the whole torus need not be injective. -/
private theorem recovered_projection {x γ : E} {m : K} (hx : x ≠ 0) (hm : m ^ 3 = x.norm)
    (hγ : γ ^ 3 = x / star x) (hunit : γ.norm = 1) :
    let z := x * star γ / ι m
    z / star z = γ := by
  have hs := star_ne_zero.mpr hx
  have hn : x.norm ≠ 0 := norm_eq_zero_iff_eq_zero.not.mpr hx
  have hm' : m ≠ 0 := fun h => hn (by simpa [h] using hm.symm)
  have hi : ι m ≠ 0 := (map_ne_zero_iff ι (algebraMap K E).injective).mpr hm'
  have hg : γ ≠ 0 := by rintro rfl; simp at hunit
  have hu : γ * star γ = 1 := by rw [← algebraMap_norm_eq_mul_star, hunit, map_one]
  have he : star (ι m) = ι m := by ext <;> simp
  have hprod : x * star γ = γ * (star x * γ) := by
    calc
      _ = (γ ^ 3 * star x) * star γ := congrArg (· * star γ) ((eq_div_iff hs).mp hγ).symm
      _ = γ * (star x * γ) * (γ * star γ) := by ring
      _ = _ := by rw [hu, mul_one]
  dsimp only
  rw [star_div₀, he, star_mul, star_star, mul_comm γ (star x), hprod, mul_div_assoc]
  exact mul_div_cancel_right₀ _ (div_ne_zero (mul_ne_zero hs hg) hi)

end

variable [Fintype K] [DecidableEq K]
local notation "q" => Fintype.card K

/-- §6.2, using ordinary divisions in the recovery proposition: only the first Lucas
trace is consumed. The axes (including zero) are handled before those divisions. -/
@[expose] def singleTraceCbrt : E → Option E :=
  let root := fun a : K => a ^ ((2 * q - 1) / 3)
  axisChecked (fun a => some (root a)) fun x =>
    let n := x.norm
    let τ := 2 * ((2 * x.re ^ 2 - n) * n⁻¹)
    let σ := (lucasPair τ (torusExponent q)).1
    some (traceRecover x (root n) σ)

/-- Section 6.2: with `q+1 = 3μ` and `gcd(3,μ)=1`, single-trace extraction is
sound and complete on all inputs. No precomputed root of unity or correction routine. -/
theorem singleTraceCbrt_spec [Fact (¬ IsSquare (-c))] {μ : ℕ}
    (hsize : q + 1 = 3 * μ) (hcop : Nat.Coprime 3 μ) : RootSpec (singleTraceCbrt (c := c)) := by
  have hq : q % 3 = 2 := by omega
  let root := fun a : K => a ^ ((2 * q - 1) / 3)
  have hroot (a y : K) : y ^ 3 = a ↔ y = root a := by
    simpa only [baseCandidate_of_two_mod_three hq] using baseCandidate_unique hq a y
  have hb : RootSpec (fun a => some (root a)) := by
    constructor
    · intro a y h
      exact (hroot a y).2 (Option.some.inj h).symm
    · intro a _; exact ⟨root a, rfl⟩
  apply axisChecked_spec hb
  intro x hr hi hc
  have hx : x ≠ 0 := fun h => hr (h ▸ rfl)
  let α := x / star x
  let e := torusExponent q
  let γ := α ^ e
  let m := root x.norm
  have hm : m ^ 3 = x.norm := (hroot _ _).2 rfl
  have hα : α.norm = 1 := projection_norm_one hx
  have hγ : γ ^ 3 = α := valuationOne_torus_cube hsize (valuationOne_exponent hsize hcop) hx hc
  have hu : γ.norm = 1 := by simp [γ, map_pow, hα]
  let z := x * star γ / ι m
  have hz : z ^ 3 = x := recover_quadratic hx hm hγ
  have hn : z.norm = m := (hroot _ _).1 (by rw [← map_pow, hz])
  have hp : z / star z = γ := recovered_projection hx hm hγ hu
  have hτ : 2 * ((2 * x.re ^ 2 - x.norm) * x.norm⁻¹) = trace α := by
    dsimp only [α]; rw [← projectionCoords_eq_div_star x]; simp [trace_def, projectionCoords]
  have hσ := congrArg Prod.fst (lucasPair_trace α hα e)
  have hrec := traceRecover_eq hr hi hz
  rw [hn, hp] at hrec
  refine ⟨z, ?_, hz⟩
  change some (traceRecover x m (lucasPair _ e).1) = some z
  rw [hτ, hσ]; exact congrArg some hrec

end Fp2Cbrt

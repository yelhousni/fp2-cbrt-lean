module

public import Fp2Cbrt.Reduction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K]

/-- Common branch table; `scale b a` multiplies a candidate-field value by a base factor. -/
@[expose, inline] def verifyAndAdjustWith {E : Type*} [Field E] [DecidableEq E]
    (scale : E → K → E) (ζ : K) (x z : E) : Option E :=
  let c := z ^ 3
  if c = x then some z else
    let t := ζ ^ 3
    if scale c t = x then some (scale z ζ) else
      if scale c (t ^ 2) = x then some (scale z (ζ ^ 2)) else none

/-- Verify the candidate cube before trying the two ninth-root corrections. -/
@[expose] def verifyAndAdjust [DecidableEq K] (ζ x z : K) : Option K :=
  verifyAndAdjustWith (· * ·) ζ x z

/-- Extension-field verification with correction factors computed in the base field. -/
@[expose] def verifyAndAdjustScalar {E : Type*} [Field E] [Algebra K E] [DecidableEq E]
    (ζ : K) (x z : E) : Option E :=
  verifyAndAdjustWith (fun b a => a • b) ζ x z

theorem verifyAndAdjustScalar_eq {E : Type*} [Field E] [Algebra K E] [DecidableEq E]
    (ζ : K) (x z : E) :
    verifyAndAdjustScalar ζ x z = verifyAndAdjust (algebraMap K E ζ) x z := by
  simp only [verifyAndAdjustScalar, verifyAndAdjust, verifyAndAdjustWith, Algebra.smul_def,
    map_pow, mul_comm]

variable [DecidableEq K] {ζ x z y : K}

theorem verifyAndAdjust_sound (h : verifyAndAdjust ζ x z = some y) : y ^ 3 = x := by
  have hpow : (ζ ^ 2) ^ 3 = (ζ ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
  dsimp only [verifyAndAdjust, verifyAndAdjustWith] at h
  split at h
  · next hc => exact Option.some.inj h ▸ hc
  · split at h
    · next hc => simpa only [← Option.some.inj h, mul_pow] using hc
    · split at h
      · next hc => simpa only [← Option.some.inj h, mul_pow, hpow] using hc
      · contradiction

theorem verifyAndAdjust_exact (h : z ^ 3 = x) : verifyAndAdjust ζ x z = some z := by
  simp [verifyAndAdjust, verifyAndAdjustWith, h]

/-- The three checks exhaust the cube roots of `x³`, even when `x = 0`. -/
theorem verifyAndAdjust_complete (hζ : IsPrimitiveRoot ζ 9) (h : z ^ 9 = x ^ 3) :
    ∃ y, verifyAndAdjust ζ x z = some y := by
  have ht : IsPrimitiveRoot (ζ ^ 3) 3 := hζ.pow (by decide) rfl
  have hc : (z ^ 3) ^ 3 = x ^ 3 := by rw [← pow_mul]; exact h
  have hx : x ∈ Polynomial.nthRoots 3 (x ^ 3) := (Polynomial.mem_nthRoots (by decide)).2 rfl
  rw [ht.nthRoots_eq hc] at hx
  obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hx
  have hi' := Multiset.mem_range.mp hi
  change (ζ ^ 3) ^ i * z ^ 3 = x at he
  rw [mul_comm] at he
  dsimp only [verifyAndAdjust, verifyAndAdjustWith]
  split_ifs with h₀ h₁ h₂
  all_goals try exact ⟨_, rfl⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact (h₀ (by simpa using he)).elim
  · exact (h₁ (by simpa using he)).elim
  · exact (h₂ he).elim

end Fp2Cbrt

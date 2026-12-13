module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Fp2Cbrt

variable {F : Type*} [Field F]

/-- The two nonidentity cube roots are inverses, so either `w` or `w²` cancels `u`. -/
private theorem cubeRoot_cancel {w u : F} (hw : IsPrimitiveRoot w 3)
    (hu : u ^ 3 = 1) (hu1 : u ≠ 1) : u * w = 1 ∨ u * w ^ 2 = 1 := by
  obtain ⟨j, hj, rfl⟩ := hw.eq_pow_of_pow_eq_one hu
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact (hu1 (pow_zero _)).elim
  · right
    rw [pow_one, ← pow_succ']; exact hw.pow_eq_one
  · left
    rw [← pow_succ]; exact hw.pow_eq_one

/-- Algorithm 2 tests the first correcting factor and otherwise takes the second. -/
def stepFactor [DecidableEq F] (t b : F) (i : ℕ) : F :=
  if (t * b ^ 3) ^ (3 ^ (i - 1)) = 1 then b else b ^ 2

/-- Both correcting factors stay in any submonoid containing `b`. -/
theorem stepFactor_mem [DecidableEq F] (S : Submonoid F) {t b : F} (i : ℕ) (hb : b ∈ S) :
    stepFactor t b i ∈ S := by
  unfold stepFactor
  split <;> first | exact hb | exact S.pow_mem hb 2

/-- One correction lowers the error exponent and supplies a generator of exact order `3^i`. -/
theorem sylowStep_spec [DecidableEq F] {g t : F} {r i : ℕ} (hg : orderOf g = 3 ^ r)
    (hi0 : 0 < i) (hir : i < r) (hti : t ^ (3 ^ i) = 1) (htprev : t ^ (3 ^ (i - 1)) ≠ 1) :
    let b := g ^ (3 ^ (r - i - 1))
    orderOf (b ^ 3) = 3 ^ i ∧ (t * (stepFactor t b i) ^ 3) ^ (3 ^ (i - 1)) = 1 := by
  let b := g ^ (3 ^ (r - i - 1))
  change orderOf (b ^ 3) = 3 ^ i ∧ _
  have hb : IsPrimitiveRoot b (3 ^ (i + 1)) :=
    IsPrimitiveRoot.pow (by positivity) (IsPrimitiveRoot.iff_orderOf.mpr hg) (by
      rw [← pow_add]; congr 1; omega)
  have hc : IsPrimitiveRoot (b ^ 3) (3 ^ i) :=
    IsPrimitiveRoot.pow (by positivity) hb (pow_succ' _ _)
  refine ⟨hc.eq_orderOf.symm, ?_⟩
  have hsplit : 3 ^ i = 3 ^ (i - 1) * 3 := by
    rw [← pow_succ]; congr 1; omega
  have hw := IsPrimitiveRoot.pow (by positivity) hc hsplit
  have hu : (t ^ (3 ^ (i - 1))) ^ 3 = 1 := by rwa [← pow_mul, ← hsplit]
  change (t * stepFactor t b i ^ 3) ^ (3 ^ (i - 1)) = 1
  unfold stepFactor
  split
  · assumption
  · rename_i hfirst
    rw [mul_pow] at hfirst ⊢
    rw [pow_right_comm b 2 3, pow_right_comm (b ^ 3) 2]
    exact (cubeRoot_cancel hw hu htprev).resolve_left hfirst

end Fp2Cbrt

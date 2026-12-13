module

public import Fp2Cbrt.SylowStep

public section

namespace Fp2Cbrt

variable {F : Type*} [Field F] [DecidableEq F]

/-- Starting with `x = t ^ (3 ^ k)`, return the first `j < bound` at which
cubing gives one. The index in Algorithm 2 is `i = j + 1`. -/
@[expose] def firstCubeOne (bound k : ℕ) (x : F) : Option (Fin bound) :=
  if hk : k < bound then
    let x' := x ^ 3
    if x' = 1 then some ⟨k, hk⟩ else firstCubeOne bound (k + 1) x'
  else none
termination_by bound - k
decreasing_by omega

private theorem firstCubeOne_complete {bound k : ℕ} {t : F} (hk : k ≤ bound)
    (hprev : t ^ (3 ^ k) ≠ 1) (hend : t ^ (3 ^ bound) = 1) :
    ∃ j : Fin bound, firstCubeOne bound k (t ^ (3 ^ k)) = some j ∧
      t ^ (3 ^ j.val) ≠ 1 ∧ t ^ (3 ^ (j.val + 1)) = 1 := by
  have hlt : k < bound := lt_of_le_of_ne hk (by rintro rfl; exact hprev hend)
  rw [firstCubeOne, dite_eq_left hlt]
  have hc : (t ^ (3 ^ k)) ^ 3 = t ^ (3 ^ (k + 1)) := by rw [Nat.pow_succ, pow_mul]
  by_cases h : t ^ (3 ^ (k + 1)) = 1
  · exact ⟨⟨k, hlt⟩, by simp only [hc, h, ite_true], hprev, h⟩
  · simpa only [hc, h, ite_false] using firstCubeOne_complete (Nat.succ_le_of_lt hlt) h hend
termination_by bound - k
decreasing_by omega

/-- Algorithm 2: remove the Sylow error `t` from the candidate `γ` using `g`
of order `3 ^ v`. A search with no admissible index fails. Each correction
strictly decreases `v - 1`, so at most `v - 1` corrections are performed. -/
@[expose] def sylowCorrect (v : ℕ) (g γ t : F) : Option F :=
  if t = 1 then some γ else
    match firstCubeOne (v - 1) 0 t with
    | none => none
    | some j =>
      let i := j.val + 1
      let b := g ^ (3 ^ (v - i - 1))
      let c := stepFactor t b i
      sylowCorrect i (b ^ 3) (γ * c) (t * c ^ 3)
termination_by v - 1
decreasing_by simp

/-- Success only occurs when the corrected error is one; no order assumption
on the generator or initial error is needed for soundness. -/
theorem sylowCorrect_sound {α g γ t y : F} {v : ℕ} (hγ : γ ^ 3 = α * t)
    (h : sylowCorrect v g γ t = some y) : y ^ 3 = α := by
  rw [sylowCorrect] at h
  split at h
  · next ht => simpa [← Option.some.inj h, ht] using hγ
  · split at h
    · contradiction
    · next j _ => exact sylowCorrect_sound (by rw [mul_pow, hγ, mul_assoc]) h
termination_by v - 1
decreasing_by simp

/-- Every correction factor is a power of the current generator, so the
corrected candidate stays in any submonoid containing `g` and `γ`. -/
theorem sylowCorrect_mem (S : Submonoid F) {g γ t y : F} {v : ℕ} (hg : g ∈ S)
    (hγ : γ ∈ S) (h : sylowCorrect v g γ t = some y) : y ∈ S := by
  rw [sylowCorrect] at h
  split at h
  · exact Option.some.inj h ▸ hγ
  · split at h
    · contradiction
    · next j _ =>
      exact sylowCorrect_mem S (S.pow_mem (S.pow_mem hg _) _)
        (S.mul_mem hγ (stepFactor_mem S _ (S.pow_mem hg _))) h
termination_by v - 1
decreasing_by simp

/-- Algorithm 2 finds a cube root whenever its initial order and error
invariants hold, including the no-correction case `v = 1`. -/
theorem sylowCorrect_complete {α g γ t : F} {v : ℕ} (hv : 0 < v)
    (hg : orderOf g = 3 ^ v) (ht : t ^ (3 ^ (v - 1)) = 1) (hγ : γ ^ 3 = α * t) :
    ∃ y, sylowCorrect v g γ t = some y ∧ y ^ 3 = α := by
  rw [sylowCorrect]
  split
  · next ht1 => exact ⟨γ, rfl, by simpa [ht1] using hγ⟩
  · next ht1 =>
    obtain ⟨j, hsearch, hprev, hj⟩ := firstCubeOne_complete (Nat.zero_le (v - 1))
      (by simpa using ht1) ht
    simp only [pow_zero, pow_one] at hsearch
    rw [hsearch]
    let i := j.val + 1
    have hi : 0 < i := Nat.zero_lt_succ _
    have hir : i < v := by dsimp [i]; have := j.isLt; omega
    obtain ⟨hg', ht'⟩ := sylowStep_spec hg hi hir hj (by simpa [i] using hprev)
    exact sylowCorrect_complete hi hg' ht' (by rw [mul_pow, hγ, mul_assoc])
termination_by v - 1
decreasing_by simp

end Fp2Cbrt

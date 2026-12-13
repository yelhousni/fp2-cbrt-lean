module

public import Fp2Cbrt.Adjust
public import Fp2Cbrt.BaseField

public section

namespace Fp2Cbrt

/-- Table profile and, when required, a precomputed ninth root of unity. -/
inductive PaperParams (K : Type*) [Field K] [Fintype K] where
  | direct (h : Fintype.card K % 9 = 4 ∨ Fintype.card K % 9 = 7)
  | adjusted (h : Fintype.card K % 27 = 10 ∨ Fintype.card K % 27 = 19)
      (ζ : K) (hζ : IsPrimitiveRoot ζ 9)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Axis extraction uses just the candidate exponent from the table. -/
def paperBaseRoot (params : PaperParams K) (a : K) : Option K :=
  match params with
  | .direct _ => checkCube a (tableCandidate a)
  | .adjusted _ ζ _ => verifyAndAdjust ζ a (tableCandidate a)

theorem paperBaseRoot_spec (params : PaperParams K) : RootSpec (paperBaseRoot params) := by
  cases params with
  | direct h =>
    constructor
    · exact fun hx => checkCube_sound hx
    · intro x hc
      exact ⟨tableCandidate x, by simp [paperBaseRoot, checkCube, tableCandidate_cube h hc]⟩
  | adjusted h ζ hζ =>
    constructor
    · exact fun hx => verifyAndAdjust_sound hx
    · exact fun hc => verifyAndAdjust_complete hζ (tableCandidate_ninth h hc)

/-- The adjusted branch corrects the candidate without recomputing the reciprocals. -/
def paperFused (params : PaperParams K) (U n : K) : Option (K × K × K) :=
  let t := fusedTable U n
  match params with
  | .direct _ => some t
  | .adjusted _ ζ _ => (verifyAndAdjust ζ n t.1).map fun m => (m, t.2)

theorem paperFused_complete (params : PaperParams K) {U n : K} (hU : U ≠ 0) (hn : n ≠ 0)
    (hc : IsCube n) : ∃ m, paperFused params U n = some (m, n⁻¹, U⁻¹) ∧ m ^ 3 = n := by
  cases params with
  | direct h =>
    obtain ⟨hi, hu, hm⟩ := fusedTable_spec h hU hn hc
    exact ⟨_, by simp [paperFused, ← hi, ← hu], hm⟩
  | adjusted h ζ hζ =>
    obtain ⟨hi, hu, hm⟩ := fusedTable_high_spec h hU hn hc
    obtain ⟨m, hadj⟩ := verifyAndAdjust_complete hζ hm
    exact ⟨m, by simp [paperFused, hadj, ← hi, ← hu], verifyAndAdjust_sound hadj⟩

end Fp2Cbrt

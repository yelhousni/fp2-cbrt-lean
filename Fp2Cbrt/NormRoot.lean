module

public import Mathlib.FieldTheory.Finite.Basic

public section

namespace Fp2Cbrt

/-- For `p ≡ 7 (mod 9)`, raising a cube to `(p + 2) / 9` gives a cube root. -/
theorem normRoot_cube {p : ℕ} [Fact p.Prime] (hp : p % 9 = 7) {n : ZMod p}
    (hn : ∃ a : ZMod p, a ^ 3 = n) : (n ^ ((p + 2) / 9)) ^ 3 = n := by
  obtain ⟨a, rfl⟩ := hn
  have hexp : 3 * ((p + 2) / 9) * 3 = p + 2 := by omega
  calc
    ((a ^ 3) ^ ((p + 2) / 9)) ^ 3 = a ^ (3 * ((p + 2) / 9) * 3) := by
      simp only [pow_mul]
    _ = a ^ p * a ^ 2 := by rw [hexp, pow_add]
    _ = a ^ 3 := by rw [ZMod.pow_card, pow_succ' a 2]

end Fp2Cbrt

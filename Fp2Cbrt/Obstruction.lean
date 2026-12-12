module

public import Fp2Cbrt.UniformTorus
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K] [Fintype K] {c : K} [Fact (¬ IsSquare (-c))]

/-- If nine divides `q + 1`, the norm-one torus contains an element of order nine. -/
theorem torus_exists_orderOf_nine (h9 : 9 ∣ Fintype.card K + 1) :
    ∃ t : unitary (QuadraticAlgebra K (-c) 0), orderOf t = 9 := by
  classical
  let E := QuadraticAlgebra K (-c) 0
  let _ : Fintype E := Fintype.ofEquiv (K × K) (QuadraticAlgebra.equivProd (-c) 0).symm
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Eˣ)).mp inferInstance
  have hcard : Fintype.card E = Fintype.card K ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-c) 0), Fintype.card_prod, sq]
  have hd : 9 ∣ orderOf g := by
    rw [hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard,
      show 1 = (1 : ℕ) ^ 2 by decide, Nat.sq_sub_sq]
    exact dvd_mul_of_dvd_left h9 _
  let u := g ^ (orderOf g / 9)
  have hu : orderOf u = 9 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  -- Its norm has order dividing both nine and the base-field unit group order.
  let n := Units.map (QuadraticAlgebra.norm : E →* K) u
  have hn : orderOf n ∣ 9 := hu ▸ orderOf_map_dvd (Units.map QuadraticAlgebra.norm) u
  have hq : orderOf n ∣ Fintype.card K - 1 := by
    rw [← Fintype.card_units]; exact orderOf_dvd_card
  have hgcd : Nat.gcd 9 (Fintype.card K - 1) = 1 := by
    rw [Nat.gcd_rec, show (Fintype.card K - 1) % 9 = 7 by omega]; decide
  have hn1 : n = 1 := orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_one <|
    hgcd ▸ Nat.dvd_gcd hn hq
  let t : unitary E := ⟨u, QuadraticAlgebra.mem_unitary (congrArg Units.val hn1)⟩
  exact ⟨t, (orderOf_submonoid t).symm.trans (orderOf_units.trans hu)⟩

/-- A single cube in the norm-one torus has no cube root expressible as a natural
power of that cube; in particular, no fixed power extracts every torus cube root. -/
theorem torus_cube_obstruction (h9 : 9 ∣ Fintype.card K + 1) :
    ∃ t : unitary (QuadraticAlgebra K (-c) 0), ∀ e : ℕ, ((t ^ 3) ^ e) ^ 3 ≠ t ^ 3 := by
  obtain ⟨t, ht⟩ := torus_exists_orderOf_nine (c := c) h9
  refine ⟨t, fun e h ↦ ?_⟩
  rw [← pow_mul, ← pow_mul, pow_inj_mod, ht] at h
  omega

/-- Exact boundary on the torus itself, not just on the projections used by the algorithm. -/
theorem torus_fixed_exponent_iff :
    (∃ e : ℕ, ∀ t : unitary (QuadraticAlgebra K (-c) 0), ((t ^ 3) ^ e) ^ 3 = t ^ 3) ↔
      ¬ 9 ∣ Fintype.card K + 1 := by
  constructor
  · rintro ⟨e, he⟩ h9
    obtain ⟨t, ht⟩ := torus_cube_obstruction (c := c) h9
    exact ht e (he t)
  · intro h9
    refine ⟨torusExponent (Fintype.card K), fun t => ?_⟩
    let n := Fintype.card K + 1
    have ht : t ^ n = 1 := by
      apply Subtype.ext
      change t.val ^ (Fintype.card K + 1) = 1
      rw [pow_succ, ← star_eq_pow_card, mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
        QuadraticAlgebra.norm_eq_one t.property, map_one]
    have hc : (t ^ 3) ^ (n / Nat.gcd 3 n) = 1 := by
      rw [← pow_mul]
      have hd := Nat.gcd_dvd_left 3 n
      obtain ⟨k, hk⟩ := hd
      have he : 3 * (n / Nat.gcd 3 n) = n * k := by
        calc
          _ = (n / Nat.gcd 3 n * Nat.gcd 3 n) * k := by
            conv_lhs => lhs; rw [hk]
            ac_rfl
          _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right 3 n)]
      rw [he, pow_mul, ht, one_pow]
    rw [← pow_mul, Nat.mul_comm]
    simpa using pow_eq_pow_of_modEq (torusExponent_modEq _ h9) hc

end Fp2Cbrt

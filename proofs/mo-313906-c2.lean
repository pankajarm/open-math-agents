import OMAStatements.S_mo_313906_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313906_c2.main := by
  intro A M _ _ _ _ _ _ _ _ ι p hp hp0 hc hmin
  have hpp : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  have uniq : ∀ c d : ℂ, c • p = d • p → c = d := by
    intro c d h
    by_contra hcd
    apply hp0
    have h1 : (c - d) • p = 0 := by rw [sub_smul, h, sub_self]
    rw [← one_smul ℂ p, ← inv_mul_cancel₀ (sub_ne_zero.2 hcd), mul_smul, h1, smul_zero]
  have hex : ∀ a : A, ∃ c : ℂ, p * ι a = c • p := by
    intro a
    obtain ⟨c, h⟩ := hmin (ι a)
    refine ⟨c, ?_⟩
    rw [← h, mul_assoc, (hc (ι a)).eq.symm, ← mul_assoc, hpp]
  choose χ hχ using hex
  have hval : ∀ a c, p * ι a = c • p → χ a = c := fun a c h => uniq _ _ ((hχ a).symm.trans h)
  have m1 : χ 1 = 1 := hval 1 1 (by rw [map_one, mul_one, one_smul])
  have m2 : ∀ a b, χ (a * b) = χ a * χ b := by
    intro a b
    apply hval
    rw [map_mul, ← mul_assoc, hχ a, smul_mul_assoc, hχ b, smul_smul]
  have m3 : χ 0 = 0 := hval 0 0 (by rw [map_zero, mul_zero, zero_smul])
  have m4 : ∀ a b, χ (a + b) = χ a + χ b := by
    intro a b
    apply hval
    rw [map_add, mul_add, hχ a, hχ b, add_smul]
  have m5 : ∀ r : ℂ, χ (algebraMap ℂ A r) = algebraMap ℂ ℂ r := by
    intro r
    apply hval
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, mul_one]
    rfl
  have m6 : ∀ a, χ (star a) = star (χ a) := by
    intro a
    apply hval
    have h := congrArg star (hχ a)
    rw [star_mul, hps, star_smul, hps, ← map_star, ← (hc _).eq] at h
    exact h
  let f : A →⋆ₐ[ℂ] ℂ :=
    { toFun := χ
      map_one' := m1
      map_mul' := m2
      map_zero' := m3
      map_add' := m4
      commutes' := m5
      map_star' := m6 }
  exact ⟨f, hχ⟩

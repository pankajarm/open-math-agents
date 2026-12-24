import OMAStatements.S_mo_489418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489418.main := by
  intro K _ _ _ χ hadd hne w
  obtain ⟨a, ha⟩ := hne
  by_cases h0 : χ 0 = 0
  · have h3 : ∀ b, χ b = 0 := by
      intro b
      have := hadd b 0
      rwa [add_zero, h0, mul_zero] at this
    simp [h3]
  have key : ∀ u : K, u ≠ 0 → ∑ m : K, χ (m * u) = 0 := by
    intro u hu
    have hs : ∑ m : K, χ (m * u) = ∑ m : K, χ m :=
      Equiv.sum_comp (Equiv.mulRight₀ u hu) χ
    rw [hs]
    have h1 : χ a * ∑ m : K, χ m = ∑ m : K, χ m := by
      rw [Finset.mul_sum]
      simp_rw [← hadd]
      exact Equiv.sum_comp (Equiv.addLeft a) χ
    have h2 : (χ a - 1) * ∑ m : K, χ m = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ha)
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.mul_sum, key _ (Units.ne_zero _), mul_zero]

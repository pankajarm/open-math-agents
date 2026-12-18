import OMAStatements.S_mo_462587
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_462587

theorem cc_x : MvPowerSeries.constantCoeff (R := ℂ) (σ := Bool) x = 0 := by simp [x]
theorem cc_y : MvPowerSeries.constantCoeff (R := ℂ) (σ := Bool) y = 0 := by simp [y]
theorem cc_t : MvPowerSeries.constantCoeff (R := ℂ) (σ := Bool) t = 0 := by
  simp [t, cc_x]

theorem t_ne : t ≠ 0 := by
  intro h
  have : MvPowerSeries.coeff (Finsupp.single false 1 + Finsupp.single true 1) t = (1 : ℂ) := by
    simp only [t, x, y]
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_monomial_same]
    simp
  rw [h] at this
  simp at this

theorem part1 (f : R) : t ^ 2 ∣ t * f ↔ t ∣ f := by
  rw [pow_two]
  exact mul_dvd_mul_iff_left t_ne

theorem part2 (a b : R) (ha : t ∣ a - x) (hb : t ∣ b - y) : ¬ t ^ 2 ∣ a * b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have ea : a = x + t * c := by rw [← hc]; ring
  have eb : b = y + t * d := by rw [← hd]; ring
  intro h
  have hab : a * b = t * (1 + x * d + y * c + t * c * d) := by
    rw [ea, eb]; simp only [t]; ring
  rw [hab, part1] at h
  obtain ⟨g, hg⟩ := h
  have := congrArg (MvPowerSeries.constantCoeff (R := ℂ) (σ := Bool)) hg
  simp [cc_x, cc_y, cc_t] at this

theorem part3 (A : Type) [CommRing A] (e : A) (he : e ^ 2 = 0) (n : ℕ) (hn : 2 ≤ n) :
    e ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, he, zero_mul]

end OMA.S_mo_462587

theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  refine ⟨OMA.S_mo_462587.part1, OMA.S_mo_462587.part2, OMA.S_mo_462587.part3, ?_⟩
  intro A L _ r u hu label special hl n m hn hm
  rw [hl, hl, map_pow, map_pow, hu, zero_pow hn.ne', zero_pow hm.ne']

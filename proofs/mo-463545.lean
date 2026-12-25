import OMAStatements.S_mo_463545

namespace OMA.S_mo_463545.Sol6

theorem orth (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]
    (χ : AddChar G ℂ) :
    (∑ x : H, χ x.val) =
      @ite ℂ (inPerp H χ) (Classical.propDecidable _) (Fintype.card H : ℂ) 0 := by
  classical
  by_cases h : inPerp H χ
  · rw [if_pos h]
    simp [h _ (Subtype.mem _)]
  · rw [if_neg h]
    simp only [inPerp, not_forall] at h
    obtain ⟨a, ha, hne⟩ := h
    have key : (∑ x : H, χ x.val) = χ a * ∑ x : H, χ x.val := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft (⟨a, ha⟩ : H)) _ _ (fun x => by
        simp [AddChar.map_add_eq_mul])).symm
    have : (1 - χ a) * (∑ x : H, χ x.val) = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm hne
    · exact h1

theorem subsum (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]
    (F : G → ℂ) :
    (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) (F x) 0) = ∑ x : H, F x.val := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) F

end OMA.S_mo_463545.Sol6

open OMA.S_mo_463545.Sol6

theorem OMA.solution : type_of% @OMA.S_mo_463545.main := by
  refine ⟨orth, ?_, ?_, ?_, ?_⟩
  · intro G _ _ f t χ
    unfold OMA.S_mo_463545.dft
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.subRight t) _ _ (fun x => by
      have : χ x = χ (x - t) * χ t := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
      simp only [Equiv.subRight_apply, this]
      ring)
  · intro G _ _ H _ ψ χ
    simp only [OMA.S_mo_463545.dft]
    rw [← orth G H (ψ * χ), ← subsum G H (fun x => (ψ * χ) x)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ H
    · rw [if_pos hx, if_pos hx, AddChar.mul_apply]
    · rw [if_neg hx, if_neg hx, zero_mul]
  · intro q n g h0 h1 degE hq heq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
    rw [← zpow_sub₀ (by positivity), ← zpow_add₀ (by positivity)] at heq
    exact zpow_right_injective₀ (by positivity) hq1.ne' heq
  · intro G _ _ H _ t
    have h2 : (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) 1 0) = (Fintype.card H : ℂ) := by
      rw [subsum G H (fun _ => 1)]
      simp
    refine ⟨?_, h2⟩
    rw [← h2]
    exact Fintype.sum_equiv (Equiv.subRight t) _ _ (fun x => rfl)

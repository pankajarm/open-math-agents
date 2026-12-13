import OMAStatements.S_mo_251389
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_251389

theorem gibbs_term (a b : ℝ) :
    a * Real.log (a / b) = (b - a - a * Real.log (b / a)) + (a - b) := by
  have : Real.log (a / b) = - Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  rw [this]; ring

theorem gibbs_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ b - a - a * Real.log (b / a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h2 : a * Real.log (b / a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (b / a - 1) = b - a := by field_simp
  linarith

theorem gibbs_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b - a - a * Real.log (b / a) = 0) :
    a = b := by
  by_contra hne
  have hx : b / a ≠ 1 := by
    intro h1; rw [div_eq_one_iff_eq ha.ne'] at h1; exact hne h1.symm
  have hl := Real.log_lt_sub_one_of_pos (div_pos hb ha) hx
  have h2 : a * Real.log (b / a) < a * (b / a - 1) := mul_lt_mul_of_pos_left hl ha
  have h3 : a * (b / a - 1) = b - a := by field_simp
  linarith

theorem gibbs_aux (n : ℕ) (p q : Fin n → ℝ) (hp : ∀ i : Fin n, 0 < p i)
    (hq : ∀ i : Fin n, 0 < q i) (sp : ∑ i : Fin n, p i = 1) (sq : ∑ i : Fin n, q i = 1) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  have hk : klDiv p q = ∑ i, (q i - p i - p i * Real.log (q i / p i)) := by
    unfold klDiv
    rw [Finset.sum_congr rfl (fun i _ => gibbs_term (p i) (q i)), Finset.sum_add_distrib]
    have : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, sp, sq]; ring
    rw [this, add_zero]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ q i - p i - p i * Real.log (q i / p i) :=
    fun i _ => gibbs_nonneg (hp i) (hq i)
  refine ⟨hk ▸ Finset.sum_nonneg hnn, ?_, ?_⟩
  · intro h0
    rw [hk, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    funext i
    exact gibbs_eq (hp i) (hq i) (h0 i (Finset.mem_univ _))
  · rintro rfl
    unfold klDiv
    simp [div_self (hp _).ne']

end OMA.S_mo_251389

theorem OMA.solution : type_of% @OMA.S_mo_251389.main := OMA.S_mo_251389.gibbs_aux

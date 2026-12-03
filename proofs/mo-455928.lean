import OMAStatements.S_mo_455928
import Mathlib

theorem OMA.aux455928_sum {α : Type*} [Fintype α] (d : α → ℕ) (r : ℕ)
    (h : ∀ i, d i = 0 ∨ d i = r) :
    ∑ i, d i = r * (Finset.univ.filter (fun i => 0 < d i)).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h0 | h1
  · simp [h0]
  · rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [h1, hr]
    · simp [h1, hr]

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · intro s hl hrt
    have hL : s.card = ∑ i, OMA.S_mo_455928.leftDeg s i := by
      simp only [OMA.S_mo_455928.leftDeg, Finset.card_filter]
      rw [← Finset.sum_product', Finset.univ_product_univ]
      rw [← Finset.card_filter]
      simp
    have hR : s.card = ∑ j, OMA.S_mo_455928.rightDeg s j := by
      simp only [OMA.S_mo_455928.rightDeg, Finset.card_filter]
      rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
      rw [← Finset.card_filter]
      simp
    rw [OMA.aux455928_sum _ r hl] at hL
    rw [OMA.aux455928_sum _ r hrt] at hR
    have heq := hL.symm.trans hR
    have heq' := Nat.eq_of_mul_eq_mul_left hr heq
    have hle : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card ≤ m := by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    omega

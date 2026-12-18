import OMAStatements.S_mo_238147
import Mathlib.Tactic

open OMA.S_mo_238147 in
theorem W40_coeff_neg (g : ℕ) (x : ℤ) : coeff g x < 0 ↔ x = -1 := by
  unfold coeff
  have hp : (0:ℤ) < 2^(2*g-3) := by positivity
  constructor
  · intro h
    have h2 : x * (x+2) < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonneg hp.le hc
      linarith
    have h3 : -2 < x := by nlinarith
    have h4 : x < 0 := by nlinarith
    omega
  · rintro rfl
    have : ((-1:ℤ) * (-1 + 2)) = -1 := by norm_num
    rw [this]
    linarith

open OMA.S_mo_238147 in
theorem OMA.solution : type_of% @OMA.S_mo_238147.main := by
  intro g n hg s hs
  constructor
  · rintro ⟨d, hsum, -, -, -, hd⟩
    by_contra hall
    push_neg at hall
    have h1 : ∀ i, d i = -1 := fun i => (W40_coeff_neg g (d i)).1 ((hd i).2 (hall i))
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
    simp at hsum
    omega
  · rintro ⟨j, hj⟩
    obtain ⟨i0, hi0⟩ := hs
    set d : Fin n → ℤ := fun i => (if i ∈ s then -1 else 0) +
      (if i = j then 2*(g:ℤ) - 2 + s.card else 0) with hd
    have hsum : ∑ i, d i = 2*(g:ℤ) - 2 := by
      simp only [d, Finset.sum_add_distrib]
      simp
    have hdi : ∀ i, i ∈ s → d i = -1 := by
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [d, hi, this]
    refine ⟨d, hsum, by rw [hsum]; ring, ⟨i0, hdi i0 hi0⟩, ?_, ?_⟩
    · intro h
      have := h i0
      rw [hdi i0 hi0] at this
      omega
    · intro i
      rw [W40_coeff_neg]
      by_cases hi : i ∈ s
      · simp [hdi i hi, hi]
      · by_cases hij : i = j
        · subst hij
          simp only [d, hi, if_false, if_true, zero_add, iff_false]
          omega
        · simp [d, hi, hij]

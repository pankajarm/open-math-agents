import OMAStatements.S_arxiv_2608_28484_c2
import Mathlib

namespace L3KD28484
open OMA.S_arxiv_2608_28484_c2

lemma mem_keys_of_coeff_ne (P : Terms) (α : Fin 4 → ℤ) (h : coeff P α ≠ 0) :
    α ∈ P.map Prod.fst := by
  by_contra hα
  apply h
  unfold coeff
  have : P.filter (fun t => decide (t.1 = α)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    simp only [decide_eq_true_eq]
    intro heq
    exact hα (List.mem_map.mpr ⟨t, ht, heq⟩)
  rw [this]; rfl

/-- Swap of exponents `(a, b, c, d) ↦ (b, a, d, c)`. -/
def sw (α : Fin 4 → ℤ) : Fin 4 → ℤ := ![α 1, α 0, α 3, α 2]

lemma sw_sw (α : Fin 4 → ℤ) : sw (sw α) = α := by
  funext k; fin_cases k <;> rfl

lemma mconvex_of (P : Terms)
    (h : ∀ a ∈ P.map Prod.fst, ∀ b ∈ P.map Prod.fst, ∀ i : Fin 4,
      coeff P a ≠ 0 → coeff P b ≠ 0 → b i < a i →
      ∃ j : Fin 4, a j < b j ∧ coeff P (a - e i + e j) ≠ 0 ∧ coeff P (b - e j + e i) ≠ 0) :
    MConvex (support P) := by
  intro i α β hα hβ hlt
  exact h α (mem_keys_of_coeff_ne P α hα) β (mem_keys_of_coeff_ne P β hβ) i hα hβ hlt

lemma symm_of (P : Terms) (h : ∀ k ∈ P.map Prod.fst, coeff P (sw k) = coeff P k) : Symm P := by
  intro α
  change coeff P (sw α) = coeff P α
  by_cases hα : coeff P α = 0
  · by_cases hs : coeff P (sw α) = 0
    · rw [hs, hα]
    · have := h (sw α) (mem_keys_of_coeff_ne P _ hs)
      rw [sw_sw] at this
      exact this.symm
  · exact h α (mem_keys_of_coeff_ne P α hα)

lemma lc_of (P : Terms) (h : ∀ k ∈ P.map Prod.fst, ∀ i j : Fin 4,
      coeff P k * coeff P (k - e i + e j - e i + e j) ≤ coeff P (k - e i + e j) ^ 2) :
    LogConcave P := by
  intro α i j
  by_cases hk : coeff P (α + e i - e j) = 0
  · rw [hk, zero_mul]; exact sq_nonneg _
  · have := h _ (mem_keys_of_coeff_ne P _ hk) i j
    have e1 : α + e i - e j - e i + e j = α := by abel
    have e2 : α + e i - e j - e i + e j - e i + e j = α - e i + e j := by abel
    rw [e2, e1] at this
    exact this

end L3KD28484

open OMA.S_arxiv_2608_28484_c2 L3KD28484 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484_c2.main := by
  refine ⟨⟨mconvex_of _ ?_, symm_of _ ?_, lc_of _ ?_⟩, ⟨mconvex_of _ ?_, symm_of _ ?_, lc_of _ ?_⟩⟩
  all_goals decide +kernel

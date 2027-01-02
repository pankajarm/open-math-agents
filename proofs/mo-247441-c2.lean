import OMAStatements.S_mo_247441_c2
import Mathlib

namespace MO247441C2

lemma mem_span_iff_minors {K : Type} [Field K] {r : ℕ} (s m : Fin r → K) (hm : m ≠ 0) :
    s ∈ K ∙ m ↔ ∀ i j, s i * m j - s j * m i = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hm (funext hne)
    refine ⟨s k / m k, ?_⟩
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have hkj := h k j
    field_simp
    linear_combination hkj

end MO247441C2

open OMA.S_mo_247441_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_247441_c2.main := by
  intro X K _ r σ μ hμ
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact MO247441C2.mem_span_iff_minors (σ x) (μ x) (hμ x)
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    show σ x ∈ K ∙ μ x
    rw [hx]
    exact Submodule.zero_mem _
  · intro c hc
    ext x
    show σ x ∈ K ∙ (c x • μ x) ↔ σ x ∈ K ∙ μ x
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hc x))]

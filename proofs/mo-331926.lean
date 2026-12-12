import OMAStatements.S_mo_331926
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set
open scoped ENNReal NNReal

theorem OMA.S_mo_331926.aux_main : ∀ (n : ℕ), 0 < n →
    ¬ ∃ V : Set (OMA.S_mo_331926.Space n → ℝ → ℝ≥0∞), ∀ f : OMA.S_mo_331926.Space n → ℝ,
      Measurable f →
      (OMA.S_mo_331926.GlobalBV f ↔ OMA.S_mo_331926.modulus f ∈ V) := by
  intro n hn ⟨V, hV⟩
  have h0 := hV (fun _ => (0 : ℝ)) measurable_const
  have h1 := hV (fun _ => (1 : ℝ)) measurable_const
  have hm : OMA.S_mo_331926.modulus (fun _ : OMA.S_mo_331926.Space n => (0 : ℝ))
      = OMA.S_mo_331926.modulus (fun _ => (1 : ℝ)) := by
    funext x ε
    simp [OMA.S_mo_331926.modulus]
  have hbv0 : OMA.S_mo_331926.GlobalBV (fun _ : OMA.S_mo_331926.Space n => (0 : ℝ)) :=
    ⟨integrable_zero _ _ _, 0, fun φ _ _ _ => by simp⟩
  have hbv1 : ¬ OMA.S_mo_331926.GlobalBV (fun _ : OMA.S_mo_331926.Space n => (1 : ℝ)) := by
    intro h
    have hi := h.1
    rw [integrable_const_iff] at hi
    rcases hi with hi | hi
    · exact one_ne_zero hi
    · have hlt := hi.measure_univ_lt_top
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [measure_univ_of_isAddLeftInvariant] at hlt
      exact lt_irrefl _ hlt
  exact hbv1 (h1.2 (hm ▸ h0.1 hbv0))

theorem OMA.solution : type_of% @OMA.S_mo_331926.main := OMA.S_mo_331926.aux_main

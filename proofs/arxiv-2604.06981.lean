import OMAStatements.S_arxiv_2604_06981
import Mathlib

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06981.main := by
  intro n ε hε
  have hpos : ∀ y : OMA.S_arxiv_2604_06981.Exterior n ε, 0 < ‖y.val‖ :=
    fun y => lt_of_lt_of_le hε y.2
  have hgen : ∀ (i : Fin n) (y : OMA.S_arxiv_2604_06981.Exterior n ε),
      OMA.S_arxiv_2604_06981.generator i y = y.val i / ‖y.val‖ ^ (2 : ℕ) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · have hc : Continuous fun y : OMA.S_arxiv_2604_06981.Exterior n ε =>
          y.val i / ‖y.val‖ ^ (2 : ℕ) := by
        apply Continuous.div
        · exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
        · exact (continuous_norm.comp continuous_subtype_val).pow 2
        · intro y; exact pow_ne_zero _ (hpos y).ne'
      exact hc
    · have hcl : IsClosed {y : OMA.S_arxiv_2604_06981.Space n | ε ≤ ‖y‖} :=
        isClosed_le continuous_const continuous_norm
      have h1 : Tendsto (Subtype.val : OMA.S_arxiv_2604_06981.Exterior n ε → _)
          (cocompact _) (cocompact _) := hcl.isClosedEmbedding_subtypeVal.tendsto_cocompact
      have h2 : Tendsto (fun y : OMA.S_arxiv_2604_06981.Space n => y i / ‖y‖ ^ (2 : ℕ))
          (cocompact _) (𝓝 0) := by
        apply squeeze_zero_norm (a := fun y : OMA.S_arxiv_2604_06981.Space n => ‖y‖⁻¹)
        · intro y
          rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hp
          · rw [← h0]; simp
          · rw [norm_div, norm_pow, norm_norm, div_le_iff₀ (by positivity)]
            have := PiLp.norm_apply_le y i
            calc ‖y i‖ ≤ ‖y‖ := this
              _ = ‖y‖⁻¹ * ‖y‖ ^ 2 := by field_simp
        · exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
      exact h2.comp h1
  · intro x y hxy
    by_contra h
    push Not at h
    apply hxy
    have hx := hpos x
    have hy := hpos y
    have hv : (‖y.val‖ ^ 2) • x.val = (‖x.val‖ ^ 2) • y.val := by
      ext i
      have := h i
      rw [hgen, hgen] at this
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp at this
      linarith
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, norm_pow, norm_pow, norm_norm, norm_norm] at hn
    have heq : ‖x.val‖ = ‖y.val‖ := by
      have : ‖x.val‖ * ‖y.val‖ * (‖y.val‖ - ‖x.val‖) = 0 := by linear_combination hn
      rcases mul_eq_zero.mp this with h0 | h0
      · exfalso; have : 0 < ‖x.val‖ * ‖y.val‖ := mul_pos hx hy; linarith
      · linarith
    rw [heq] at hv
    apply Subtype.ext
    exact smul_right_injective _ (pow_ne_zero 2 hy.ne') hv
  · intro x
    by_contra h
    push Not at h
    have h0 : x.val = 0 := by
      ext i
      have := h i
      rw [hgen] at this
      simp only [PiLp.zero_apply]
      rcases div_eq_zero_iff.mp this with h1 | h1
      · exact h1
      · exact absurd h1 (pow_ne_zero _ (hpos x).ne')
    have := hpos x
    rw [h0, norm_zero] at this
    exact lt_irrefl _ this

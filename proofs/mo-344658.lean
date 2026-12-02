import OMAStatements.S_mo_344658
import Mathlib

namespace OMA.W263B

theorem term_le (ε y p Z : ℝ) (hε : 0 < ε) (hp : 0 ≤ p) (hZ : 0 < Z) :
    p * y - ε * (p * Real.log p) ≤
      ε * (Real.exp (y / ε) / Z - p) + ε * (p * Real.log Z) := by
  have hq : 0 < Real.exp (y / ε) / Z := by positivity
  rcases hp.lt_or_eq with hp | hp
  · have hl := Real.log_le_sub_one_of_pos (show 0 < (Real.exp (y / ε) / Z) / p by positivity)
    rw [Real.log_div hq.ne' hp.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hl
    have h2 : p * (y / ε - Real.log Z - Real.log p) ≤ p * (Real.exp (y / ε) / Z / p - 1) :=
      mul_le_mul_of_nonneg_left hl hp.le
    have h3 : p * (Real.exp (y / ε) / Z / p - 1) = Real.exp (y / ε) / Z - p := by
      field_simp
    rw [h3] at h2
    have h4 : p * y = ε * (p * (y / ε)) := by field_simp
    rw [h4]
    have := mul_le_mul_of_nonneg_left h2 hε.le
    nlinarith [this]
  · subst hp
    simp
    positivity

end OMA.W263B

open OMA.W263B OMA.S_mo_344658 in
theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have formula : ∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
    intro y
    set Z := ∑ i, Real.exp (y i / ε) with hZdef
    have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
    unfold entropyConjugate
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨fun i => Real.exp (y i / ε) / Z, ⟨fun i => by positivity, ?_⟩, ?_⟩
      · rw [← Finset.sum_div, div_self hZ.ne']
      · unfold entropyValue
        have : ∀ i, Real.exp (y i / ε) / Z * y i -
            ε * (Real.exp (y i / ε) / Z * Real.log (Real.exp (y i / ε) / Z)) =
            ε * Real.log Z * (Real.exp (y i / ε) / Z) := by
          intro i
          rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
          field_simp
          ring
        simp_rw [this]
        rw [← Finset.mul_sum, ← Finset.sum_div, div_self hZ.ne', mul_one]
    · rintro v ⟨p, ⟨hp0, hp1⟩, rfl⟩
      unfold entropyValue
      calc ∑ i, (p i * y i - ε * (p i * Real.log (p i)))
          ≤ ∑ i, (ε * (Real.exp (y i / ε) / Z - p i) + ε * (p i * Real.log Z)) :=
            Finset.sum_le_sum (fun i _ => term_le ε (y i) (p i) Z hε (hp0 i) hZ)
        _ = ε * ((∑ i, Real.exp (y i / ε)) / Z - ∑ i, p i) + ε * ((∑ i, p i) * Real.log Z) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_div, Finset.sum_mul]
        _ = ε * Real.log Z := by
            rw [← hZdef, div_self hZ.ne', hp1]; ring
  refine ⟨formula, ?_⟩
  have : entropyConjugate (ι := ι) ε = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext formula
  rw [this]
  apply ContDiff.mul contDiff_const
  apply ContDiff.log
  · apply ContDiff.sum
    intro i _
    exact Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ i).div_const ε)
  · intro y
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'

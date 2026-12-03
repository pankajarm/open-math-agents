import OMAStatements.S_mo_297866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297866.main := by
  intro Ω _ P _ X hX hC T
  obtain ⟨C, hCtop, hCb⟩ := hC
  have hpt : ∀ x : ℝ, ‖x‖ₑ ≤ 1 + ‖x‖ₑ ^ 2 := by
    intro x
    rcases le_total ‖x‖ₑ 1 with h | h
    · exact le_trans h le_self_add
    · calc ‖x‖ₑ = ‖x‖ₑ * 1 := (mul_one _).symm
        _ ≤ ‖x‖ₑ * ‖x‖ₑ := by gcongr
        _ = ‖x‖ₑ ^ 2 := (sq _).symm
        _ ≤ 1 + ‖x‖ₑ ^ 2 := le_add_self
  set μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (-T) T) with hμ
  have hXe : Measurable (fun p : ℝ × Ω => ‖X p‖ₑ) := hX.enorm
  have hgm : Measurable (fun ω => ∫⁻ t, ‖X (t, ω)‖ₑ ∂μ) := hXe.lintegral_prod_left'
  have hmom : ∀ t, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ 1 + C := by
    intro t
    have hm : Measurable (fun ω => ‖X (t, ω)‖ₑ ^ 2) :=
      (hX.comp measurable_prodMk_left).enorm.pow_const 2
    calc ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖X (t, ω)‖ₑ ^ 2) ∂P :=
          MeasureTheory.lintegral_mono (fun ω => hpt _)
      _ = 1 + ∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P := by
          rw [MeasureTheory.lintegral_add_left measurable_const]
          simp
      _ ≤ 1 + C := by gcongr; exact hCb t
  have hswap : ∫⁻ ω, ∫⁻ t, ‖X (t, ω)‖ₑ ∂μ ∂P = ∫⁻ t, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ∂μ := by
    apply MeasureTheory.lintegral_lintegral_swap
    exact ((hXe.comp measurable_swap)).aemeasurable
  have hfin : ∫⁻ ω, ∫⁻ t, ‖X (t, ω)‖ₑ ∂μ ∂P ≠ ⊤ := by
    rw [hswap]
    apply ne_of_lt
    calc ∫⁻ t, ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ∂μ ≤ ∫⁻ t, (1 + C) ∂μ := MeasureTheory.lintegral_mono hmom
      _ = (1 + C) * μ Set.univ := MeasureTheory.lintegral_const _
      _ < ⊤ := by
        rw [hμ, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
        exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCtop⟩)
          ENNReal.ofReal_lt_top
  filter_upwards [MeasureTheory.ae_lt_top hgm hfin] with ω hω
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  refine ⟨(hX.comp measurable_prodMk_right).aestronglyMeasurable, ?_⟩
  exact hω

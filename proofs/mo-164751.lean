import OMAStatements.S_mo_164751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have key : ∀ (ρ : MeasureTheory.Measure (Y × X)) [MeasureTheory.IsFiniteMeasure ρ],
      (ProbabilityTheory.condDistrib (Prod.snd : Y × X → X) Prod.fst ρ =ᵐ[ρ.fst] κ) ↔
        ρ = ρ.fst.compProd κ := by
    intro ρ _
    have h := ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd (μ := ρ)
      (Prod.fst : Y × X → Y) measurable_snd.aemeasurable κ
    have hid : ρ.map (fun x : Y × X => (x.1, x.2)) = ρ := by
      simp only [Prod.mk.eta]; exact MeasureTheory.Measure.map_id
    rw [hid] at h
    exact h
  refine ⟨MeasureTheory.Measure.fst_compProd ν κ, ⟨?_, ?_⟩⟩
  · rintro rfl
    have k := key (ν.compProd κ)
    rw [MeasureTheory.Measure.fst_compProd] at k
    exact ⟨MeasureTheory.Measure.fst_compProd ν κ, k.mpr rfl⟩
  · rintro ⟨rfl, h⟩
    exact ((key μ).mp h).symm

import OMAStatements.S_mo_486561_c2
import Mathlib

open MeasureTheory ProbabilityTheory

namespace W0_486561

lemma graph_eq {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    (ν : Measure W) [IsProbabilityMeasure ν] {F : W → S} (hF : Measurable F) :
    ν.map (fun w => (w, F w)) = ν ⊗ₘ Kernel.deterministic F hF :=
  (Measure.compProd_deterministic hF).symm

lemma graph_fst {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    (ν : Measure W) [IsProbabilityMeasure ν] {F : W → S} (hF : Measurable F) :
    (ν.map (fun w => (w, F w))).fst = ν := by
  rw [graph_eq ν hF, Measure.fst_compProd]

lemma graph_condKernel {W S : Type} [MeasurableSpace W] [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] (ν : Measure W) [IsProbabilityMeasure ν] {F : W → S} (hF : Measurable F) :
    (ν.map (fun w => (w, F w))).condKernel =ᵐ[ν] Kernel.deterministic F hF := by
  have h := eq_condKernel_of_measure_eq_compProd (ρ := ν.map (fun w => (w, F w)))
    (Kernel.deterministic F hF) (by rw [graph_fst ν hF]; exact graph_eq ν hF)
  rw [graph_fst ν hF] at h
  filter_upwards [h] with x hx using hx.symm

lemma formula {W S : Type} [MeasurableSpace W] [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] (ν : Measure W) [IsProbabilityMeasure ν] (F₁ F₂ : W → S)
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) :
    ((ν.map (fun w => (w, F₁ w))).fst ⊗ₘ
        Kernel.prod (ν.map (fun w => (w, F₁ w))).condKernel (ν.map (fun w => (w, F₂ w))).condKernel)
      {p : W × (S × S) | p.2.1 ≠ p.2.2} = ν {w | F₁ w ≠ F₂ w} := by
  rw [graph_fst ν h₁]
  have hk : Kernel.prod (ν.map (fun w => (w, F₁ w))).condKernel
      (ν.map (fun w => (w, F₂ w))).condKernel =ᵐ[ν]
      Kernel.deterministic F₁ h₁ ×ₖ Kernel.deterministic F₂ h₂ := by
    filter_upwards [graph_condKernel ν h₁, graph_condKernel ν h₂] with x hx1 hx2
    rw [Kernel.prod_apply, Kernel.prod_apply, hx1, hx2]
  rw [Measure.compProd_congr hk, Kernel.deterministic_prod_deterministic,
    Measure.compProd_deterministic]
  have hs : MeasurableSet {p : W × (S × S) | p.2.1 ≠ p.2.2} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  rw [Measure.map_apply (by fun_prop) hs]
  rfl

end W0_486561

theorem OMA.solution : type_of% @OMA.S_mo_486561_c2.main := by
  refine ⟨fun ν _ F₁ F₂ h₁ h₂ => W0_486561.formula ν F₁ F₂ h₁ h₂, ?_⟩
  intro W S _ _ _ _ ν _ F hF
  rw [W0_486561.formula ν F F hF hF]
  simp

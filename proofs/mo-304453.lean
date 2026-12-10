import OMAStatements.S_mo_304453
import Mathlib

open MeasureTheory in
theorem OMA.bd_iff_dom_304453 {Y : Type*} [MeasurableSpace Y] (ν ρ : Measure Y)
    [SigmaFinite ν] [SigmaFinite ρ] (hac : ν ≪ ρ) :
    OMA.S_mo_304453.BoundedDerivative ν ρ ↔ OMA.S_mo_304453.Dominated ν ρ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rw [← Measure.withDensity_rnDeriv_eq ν ρ hac, ← withDensity_const]
    exact withDensity_mono hC
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv ρ)
      fun s _ _ => ?_
    rw [setLIntegral_const]
    calc ∫⁻ x in s, ν.rnDeriv ρ x ∂ρ ≤ ν s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ ((C : ENNReal) • ρ) s := hC s
      _ = (C : ENNReal) * ρ s := by rw [Measure.smul_apply, smul_eq_mul]

open MeasureTheory in
theorem OMA.dom_trans_304453 {Y : Type*} [MeasurableSpace Y] {a b c : Measure Y}
    (h1 : OMA.S_mo_304453.Dominated a b) (h2 : OMA.S_mo_304453.Dominated b c) :
    OMA.S_mo_304453.Dominated a c := by
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  refine ⟨C1 * C2, fun s => ?_⟩
  calc a s ≤ ((C1 : ENNReal) • b) s := h1 s
    _ = (C1 : ENNReal) * b s := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ (C1 : ENNReal) * (((C2 : ENNReal) • c) s) := by gcongr
    _ = (((C1 * C2 : NNReal) : ENNReal) • c) s := by
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.coe_mul,
        mul_assoc]

open MeasureTheory in
theorem OMA.dom_map_304453 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) {μ μ' : Measure X} (h : OMA.S_mo_304453.Dominated μ μ') :
    OMA.S_mo_304453.Dominated (μ.map f) (μ'.map f) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  rw [← Measure.map_smul]
  exact Measure.map_mono hC hf

theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hac hac' h1 h2 h3 h4
  have e1 := OMA.bd_iff_dom_304453 ν (μ.map f) hac
  have e2 := OMA.bd_iff_dom_304453 ν' (μ'.map f) hac'
  refine ⟨e1, ?_⟩
  rw [e1, e2]
  constructor
  · intro h
    exact OMA.dom_trans_304453 h4 (OMA.dom_trans_304453 h (OMA.dom_map_304453 hf h1))
  · intro h
    exact OMA.dom_trans_304453 h3 (OMA.dom_trans_304453 h (OMA.dom_map_304453 hf h2))

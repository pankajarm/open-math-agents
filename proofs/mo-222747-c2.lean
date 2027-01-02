import OMAStatements.S_mo_222747_c2
open Filter MeasureTheory Matrix OMA.S_mo_222747_c2
open scoped NNReal Topology

private lemma paths {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {u : ℝ≥0 → X} {v : ℝ≥0 → Y}
    (hu : RCLL u) (hv : RCLL v) (F : X × Y → Z) (h : Continuous F) :
    RCLL (fun t => F (u t, v t)) := by
  constructor
  · intro t
    exact h.continuousAt.comp_continuousWithinAt ((hu.1 t).prodMk (hv.1 t))
  intro t
  obtain ⟨x,hx⟩ := hu.2 t
  obtain ⟨y,hy⟩ := hv.2 t
  exact ⟨F (x,y), (h.tendsto _).comp (hx.prodMk_nhds hy)⟩

theorem OMA.solution : type_of% @OMA.S_mo_222747_c2.main := by
  intro m Ω Θ inst ℱ P _ B γ φ A b hB hγ hφ hb hA hl score
  let Y := fun t ω => A t *ᵥ B t ω - b t
  let g := fun θ t => γ θ t ᵥ* (A t)⁻¹
  let p := fun θ t => g θ t ⬝ᵥ b t + φ θ t
  have hY : Martingale Y ℱ P := by
    constructor
    · intro t
      letI : MeasurableSpace Ω := ℱ t
      exact (show Measurable[ℱ t] (Y t) from measurable_pi_iff.mpr
        (fun i => ((score i).stronglyMeasurable t).measurable)).stronglyMeasurable
    intro s t hst
    have hi : Integrable (Y t) P := integrable_pi_iff.mpr (fun i => (score i).integrable t)
    have hh (i : Fin m) : ∀ᵐ ω ∂P, (P[Y t | ℱ s] ω) i = Y s ω i := by
      let L : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      exact (L.comp_condExp_comm hi (m := ℱ s)).trans ((score i).condExp_ae_eq hst)
    filter_upwards [ae_all_iff.mpr hh] with ω hw
    exact funext hw
  have inv (L : Matrix (Fin m) (Fin m) ℝ) (h : IsUnit L.det) :
      ContinuousAt Inv.inv L :=
    continuousAt_matrix_inv L (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h.ne_zero)
  have hA' : RCLL A := by
    refine ⟨fun t => (hA t).1, fun t => ?_⟩
    obtain ⟨L,h,_⟩ := hl t
    exact ⟨L,h⟩
  have hi : RCLL (fun t => (A t)⁻¹) := by
    refine ⟨fun t => (inv _ (hA t).2).comp_continuousWithinAt (hA t).1, fun t => ?_⟩
    obtain ⟨L,h,e⟩ := hl t
    exact ⟨L⁻¹, (inv L e).tendsto.comp h⟩
  have hg (θ) : RCLL (g θ) :=
    paths (hγ θ) hi (fun z => z.1 ᵥ* z.2) (continuous_fst.matrix_vecMul continuous_snd)
  have recov (t ω) : B t ω = (A t)⁻¹ *ᵥ (Y t ω + b t) := by
    simp [Y, mulVec_mulVec, Matrix.nonsing_inv_mul _ (hA t).2]
  refine ⟨Y,g,p,hY,?_,fun θ => ⟨hg θ, ?_⟩,recov,?_⟩
  · intro ω
    exact paths (paths hA' (hB ω) (fun z => z.1 *ᵥ z.2)
      (continuous_fst.matrix_mulVec continuous_snd)) hb (fun z => z.1-z.2)
        (continuous_fst.sub continuous_snd)
  · exact paths (paths (hg θ) hb (fun z => z.1 ⬝ᵥ z.2)
      (continuous_fst.dotProduct continuous_snd)) (hφ θ) (fun z => z.1+z.2)
        (continuous_fst.add continuous_snd)
  intro θ t ω
  rw [recov t ω, dotProduct_mulVec, dotProduct_add, add_assoc]

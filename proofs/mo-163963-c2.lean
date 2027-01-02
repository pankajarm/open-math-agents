import OMAStatements.S_mo_163963_c2
import Mathlib

namespace P163963
open MeasureTheory OMA.S_mo_163963_c2 Set

variable {n k : ℕ}

noncomputable abbrev Pull (A : E n →L[ℝ] E n) : Form n k →L[ℝ] Form n k := ContinuousAlternatingMap.compContinuousLinearMapCLM A

/-- Evaluation of a form on the coordinate tuples. -/
noncomputable def ev (n k : ℕ) : Form n k →ₗ[ℝ] ((Fin k → Fin n) → ℝ) where
  toFun β I := β fun j => EuclideanSpace.basisFun (Fin n) ℝ (I j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_inj : Function.Injective (ev n k) := by
  intro β γ h
  have h' : (β : Form n k).toAlternatingMap = γ.toAlternatingMap := by
    refine AlternatingMap.ext fun v => ?_
    have := Module.Basis.ext_multilinear (fun _ : Fin k => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (f := β.toAlternatingMap.toMultilinearMap)
      (g := γ.toAlternatingMap.toMultilinearMap) (fun I => by
        have := congrFun h I
        simpa [ev] using this)
    exact congrArg (fun m => m v) this
  exact ContinuousAlternatingMap.toAlternatingMap_injective h'

instance : FiniteDimensional ℝ (Form n k) := Module.Finite.of_injective (ev n k) ev_inj

theorem contDiff_pull : ContDiff ℝ (⊤ : ℕ∞) (fun A : E n →L[ℝ] E n => (Pull A : Form n k →L[ℝ] Form n k)) := by
  obtain ⟨g, hg⟩ := (ev n k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ev_inj)
  rw [contDiff_clm_apply_iff]
  intro β
  have h1 : (fun A : E n →L[ℝ] E n => (Pull A : Form n k →L[ℝ] Form n k) β) =
      fun A => g.toContinuousLinearMap (fun I => β fun j => A (EuclideanSpace.basisFun (Fin n) ℝ (I j))) := by
    funext A
    have := congrArg (fun m => m (Pull A β)) hg
    exact this.symm
  rw [h1]
  refine g.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 fun I => ?_)
  refine (β.toContinuousMultilinearMap.contDiff).comp (contDiff_pi.2 fun j => ?_)
  exact contDiff_id.clm_apply contDiff_const

theorem contDiff_det : ContDiff ℝ (⊤ : ℕ∞) (fun A : E n →L[ℝ] E n => A.det) := by
  have h : (fun A : E n →L[ℝ] E n => A.det) = fun A => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      ∏ i, (A (EuclideanSpace.basisFun (Fin n) ℝ i)) (σ i) := by
    funext A
    have h1 : A.det = LinearMap.det (A : E n →ₗ[ℝ] E n) := rfl
    rw [h1, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    simp
  rw [h]
  refine ContDiff.sum fun σ _ => (contDiff_prod (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun i _ => ?_).const_smul _
  exact (contDiff_euclidean.1 (contDiff_id.clm_apply contDiff_const)) _

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology W]

theorem integ_one {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {τ : E n → V} (hτ : LocallyIntegrable τ μ)
    (B : V →L[ℝ] W →L[ℝ] Z) {H : E n → W} (hH : Continuous H) {L : Set (E n)} (hL : IsCompact L)
    (h0 : ∀ x, x ∉ L → H x = 0) : Integrable (fun x => B (τ x) (H x)) μ := by
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hH.continuousOn
  have hi : Integrable (L.indicator fun x => ‖B‖ * ‖τ x‖ * C) μ :=
    (integrable_indicator_iff hL.measurableSet).2
      (((hτ.integrableOn_isCompact hL).norm.const_mul _).mul_const _)
  refine hi.mono' (B.aestronglyMeasurable_comp₂ hτ.aestronglyMeasurable hH.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx]
    exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hC x hx) (by positivity))
  · rw [indicator_of_notMem hx, h0 x hx]; simp

theorem integ_two {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {τ : E n → V →L[ℝ] ℝ} [SecondCountableTopology V]
    (hτ : LocallyIntegrable τ μ)
    {H : E n × E n → V} (hH : Continuous H) {C L : Set (E n)} (hC : IsCompact C) (hL : IsCompact L)
    (h0 : ∀ p x, H (p, x) ≠ 0 → p ∈ C ∧ x ∈ L) :
    Integrable (Function.uncurry fun p x => τ x (H (p, x))) ((volume : Measure (E n)).prod μ) := by
  obtain ⟨c, hc⟩ := (hC.prod hL).exists_bound_of_continuousOn hH.continuousOn
  have hi : Integrable (fun q : E n × E n => (C.indicator fun _ => c) q.1 * (L.indicator fun x => ‖τ x‖) q.2)
      ((volume : Measure (E n)).prod μ) :=
    Integrable.mul_prod ((integrable_indicator_iff hC.measurableSet).2 (integrableOn_const hC.measure_lt_top.ne))
      ((integrable_indicator_iff hL.measurableSet).2 (hτ.integrableOn_isCompact hL).norm)
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · exact (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hτ.aestronglyMeasurable.comp_snd hH.aestronglyMeasurable
  · obtain ⟨p, x⟩ := q
    change ‖τ x (H (p, x))‖ ≤ (C.indicator fun _ => c) p * (L.indicator fun x => ‖τ x‖) x
    by_cases h : H (p, x) = 0
    · have : 0 ≤ (C.indicator fun _ => c) p * (L.indicator fun x => ‖τ x‖) x := by
        by_cases hp : p ∈ C
        · by_cases hx : x ∈ L
          · rw [indicator_of_mem hp, indicator_of_mem hx]
            exact mul_nonneg ((norm_nonneg _).trans (hc (p, x) ⟨hp, hx⟩)) (norm_nonneg _)
          · rw [indicator_of_notMem hx, mul_zero]
        · rw [indicator_of_notMem hp, zero_mul]
      rw [h]; simpa using this
    · obtain ⟨hp, hx⟩ := h0 p x h
      rw [indicator_of_mem hp, indicator_of_mem hx, mul_comm]
      exact ((τ x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc (p, x) ⟨hp, hx⟩) (norm_nonneg _))

end P163963

open MeasureTheory OMA.S_mo_163963_c2 Set P163963 in
theorem OMA.solution : type_of% @OMA.S_mo_163963_c2.main := by
  intro n k φ ψ ρ μ τ hφ hψ hl hr hρ hρc hprop _ hτ
  let D : E n × E n → (E n →L[ℝ] E n) := fun q => fderiv ℝ (φ (ψ q.1 q.2)) q.2
  let J : E n × E n → (E n →L[ℝ] E n) := fun q => fderiv ℝ (fun y => ψ y q.2) q.1
  let K : E n × E n → (Form n k →L[ℝ] Form n k) := fun q => (ρ (ψ q.1 q.2) * |(J q).det|) • Pull (D q)
  have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
    ContDiff.fderiv (m := (⊤ : ℕ∞)) (f := fun (q : E n × E n) x => φ (ψ q.1 q.2) x) (g := fun q => q.2)
      (hφ.comp ((hψ.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J :=
    ContDiff.fderiv (m := (⊤ : ℕ∞)) (f := fun (q : E n × E n) y => ψ y q.2) (g := fun q => q.1)
      (hψ.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst (by simp)
  have dφ : ∀ p x, DifferentiableAt ℝ (fun p => φ p x) p := fun p x =>
    ((hφ.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun p => (p, x))).differentiable (by simp)) p
  have dψ : ∀ y x, DifferentiableAt ℝ (fun y => ψ y x) y := fun y x =>
    ((hψ.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun p => (p, x))).differentiable (by simp)) y
  have hdet : ∀ q, (J q).det ≠ 0 := by
    intro q h0
    have h1 : (fderiv ℝ (fun p => φ p q.2) (ψ q.1 q.2)).comp (J q) = ContinuousLinearMap.id ℝ (E n) := by
      have := fderiv_comp q.1 (dφ (ψ q.1 q.2) q.2) (dψ q.1 q.2)
      rw [← this, show (fun p => φ p q.2) ∘ (fun y => ψ y q.2) = id from funext fun y => hr q.2 y, fderiv_id]
    have h2 := congrArg (fun A : E n →L[ℝ] E n => LinearMap.det (A : E n →ₗ[ℝ] E n)) h1
    have h3 : LinearMap.det (J q : E n →ₗ[ℝ] E n) = 0 := h0
    simp [LinearMap.det_comp, h3] at h2
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := by
    refine ContDiff.smul (ContDiff.mul (hρ.comp hψ) ?_) (contDiff_pull.comp hD)
    rw [contDiff_iff_contDiffAt]
    intro q
    exact (contDiffAt_abs (hdet q)).comp q (contDiff_det.comp hJ).contDiffAt
  have hKs : ∀ C : Set (E n), ∀ L : Set (E n), (∀ p ∈ tsupport ρ, ∀ x, φ p x ∈ C → x ∈ L) →
      ∀ y ∈ C, ∀ x, x ∉ L → K (y, x) = 0 := by
    intro C L h y hy x hx
    have : ρ (ψ y x) = 0 := by
      by_contra h0
      exact hx (h _ (subset_tsupport _ h0) x (by rw [hr]; exact hy))
    change (ρ (ψ y x) * |(J (y, x)).det|) • Pull (D (y, x)) = 0
    rw [this, zero_mul]
    ext β v
    exact zero_mul _
  let B := ContinuousLinearMap.compL ℝ (Form n k) (Form n k) ℝ
  refine ⟨fun y => ∫ x, B (τ x) (K (y, x)) ∂μ, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y₀
    obtain ⟨L, hL, hL'⟩ := hprop _ (isCompact_closedBall y₀ 1)
    have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := μ) (f := τ) (n := ⊤) B
      (g := fun y z => K (y, -z)) (s := Metric.ball y₀ 1) (k := -L) Metric.isOpen_ball hL.neg
      (fun y z hy hz => hKs _ L hL' y (Metric.ball_subset_closedBall hy) _ (by simpa using hz)) hτ
      (hK.comp (contDiff_fst.prodMk contDiff_snd.neg)).contDiffOn
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∫ x, B (τ x) (K (y, x)) ∂μ) (Metric.ball y₀ 1) := by
      refine (h.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun y : E n => (y, (0 : E n))).contDiffOn
        (fun y hy => ⟨hy, mem_univ _⟩)).congr fun y _ => ?_
      simp [convolution_def]
    exact h2.contDiffAt (Metric.ball_mem_nhds _ one_pos)
  · intro α hα hαc
    obtain ⟨L, hL, hL'⟩ := hprop _ hαc
    let N : E n × E n → Form n k := fun q => ρ q.1 • Pull (fderiv ℝ (φ q.1) q.2) (α (φ q.1 q.2))
    have hN : Continuous N := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) fun q : E n × E n => fderiv ℝ (φ q.1) q.2 :=
        ContDiff.fderiv (m := (⊤ : ℕ∞)) (f := fun (q : E n × E n) x => φ q.1 x) (g := fun q => q.2)
          (hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
      exact (hρ.continuous.comp continuous_fst).smul
        ((contDiff_pull.comp h1).continuous.clm_apply (hα.continuous.comp hφ.continuous))
    have i1 := integ_two (μ := μ) hτ hN (C := tsupport ρ) (L := L) hρc hL (fun p x h => by
      have h1 : ρ p ≠ 0 := fun h0 => h (by simp [N, h0])
      have h2 : α (φ p x) ≠ 0 := fun h0 => h (by simp only [N, h0, map_zero, smul_zero])
      exact ⟨subset_tsupport _ h1, hL' p (subset_tsupport _ h1) x (subset_tsupport _ h2)⟩)
    have i2 := integ_two (μ := μ) hτ (H := fun q => K q (α q.1)) (hK.continuous.clm_apply (hα.continuous.comp continuous_fst))
      (C := tsupport α) (L := L) hαc hL (fun y x h => by
      have h2 : α y ≠ 0 := fun h0 => h (by simp only [h0, map_zero])
      refine ⟨subset_tsupport _ h2, ?_⟩
      by_contra hx
      exact h (by rw [hKs _ L hL' y (subset_tsupport _ h2) x hx]; rfl))
    calc smeared φ ρ μ τ α = ∫ p, (∫ x, τ x (N (p, x)) ∂μ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          change ρ p * ∫ x, τ x (pullback (φ p) α x) ∂μ = _
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          change ρ p * τ x (pullback (φ p) α x) = τ x (ρ p • Pull (fderiv ℝ (φ p) x) (α (φ p x)))
          rw [map_smul]; rfl
      _ = ∫ x, (∫ p, τ x (N (p, x))) ∂μ := integral_integral_swap i1
      _ = ∫ x, (∫ y, τ x (K (y, x) (α y))) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (E n)) (s := univ) MeasurableSet.univ
            (f := fun y => ψ y x) (f' := fun y => J (y, x)) (fun y _ => (dψ y x).hasFDerivAt.hasFDerivWithinAt)
            (fun a _ b _ hab => by
              have := congrArg (fun p => φ p x) hab
              simpa only [hr] using this) (fun p => τ x (N (p, x)))
          rw [image_univ, show range (fun y => ψ y x) = univ from range_eq_univ.2 fun p => ⟨φ p x, hl x p⟩,
            setIntegral_univ, setIntegral_univ] at h
          change ∫ p, τ x (N (p, x)) = _
          rw [h]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          change |(J (y, x)).det| • τ x (ρ (ψ y x) • Pull (fderiv ℝ (φ (ψ y x)) x) (α (φ (ψ y x) x))) =
            τ x ((ρ (ψ y x) * |(J (y, x)).det|) • Pull (D (y, x)) (α y))
          rw [hr, map_smul, map_smul, smul_smul, mul_comm]
      _ = ∫ y, (∫ x, τ x (K (y, x) (α y)) ∂μ) := (integral_integral_swap i2).symm
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          obtain ⟨L₁, hL₁, hL₁'⟩ := hprop {y} isCompact_singleton
          have i3 : Integrable (fun x => B (τ x) (K (y, x))) μ :=
            integ_one hτ B (hK.continuous.comp (Continuous.prodMk_right y)) hL₁ fun x hx => hKs _ L₁ hL₁' y rfl x hx
          exact (ContinuousLinearMap.integral_apply i3 (α y)).symm

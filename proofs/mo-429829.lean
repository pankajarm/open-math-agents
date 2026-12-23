import OMAStatements.S_mo_429829
import Mathlib

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology ENNReal BigOperators Matrix

namespace OMA_H_mo429829

open OMA.S_mo_429829

/-- The n-dimensional Jacobian of `f : E n → E (n + 1)` at `u`. -/
noncomputable def jac {n : ℕ} (f : E n → E (n + 1)) (u : E n) : ℝ :=
  (fderiv ℝ f u).toLinearMap.normDet

lemma jac_nonneg {n : ℕ} (f : E n → E (n + 1)) (u : E n) : 0 ≤ jac f u :=
  LinearMap.normDet_nonneg _

lemma jac_pos {n : ℕ} {f : E n → E (n + 1)} {u : E n}
    (h : Function.Injective (fderiv ℝ f u)) : 0 < jac f u := by
  refine lt_of_le_of_ne (jac_nonneg f u) ?_
  intro h0
  have hker : (fderiv ℝ f u).toLinearMap.ker ≠ ⊥ :=
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0.symm
  exact hker (LinearMap.ker_eq_bot.mpr h)

lemma normDet_eq_sqrt_det_gram {n : ℕ} (L : E n →L[ℝ] E (n + 1)) :
    L.toLinearMap.normDet =
      Real.sqrt (Matrix.gram ℝ (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))).det := by
  have hsq := LinearMap.normDet_sq_eq_det_gram L.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
  rw [← hsq, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

lemma det_gram_pos {n : ℕ} {L : E n →L[ℝ] E (n + 1)} (hL : Function.Injective L) :
    0 < (Matrix.gram ℝ (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))).det := by
  have hsq := LinearMap.normDet_sq_eq_det_gram L.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
  rw [← hsq]
  have hpos : 0 < L.toLinearMap.normDet := by
    refine lt_of_le_of_ne (LinearMap.normDet_nonneg _) ?_
    intro h0
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0.symm) (LinearMap.ker_eq_bot.mpr hL)
  positivity

/-- Continuity of `LinearMap.normDet` on continuous linear maps `E n →L[ℝ] E (n + 1)`. -/
lemma continuous_normDet {n : ℕ} :
    Continuous (fun L : E n →L[ℝ] E (n + 1) => L.toLinearMap.normDet) := by
  have heq : (fun L : E n →L[ℝ] E (n + 1) => L.toLinearMap.normDet) =
      fun L => Real.sqrt
        (Matrix.gram ℝ (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))).det :=
    funext normDet_eq_sqrt_det_gram
  rw [heq]
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  exact (ContinuousLinearMap.apply ℝ (E (n + 1)) (EuclideanSpace.basisFun (Fin n) ℝ i)).continuous.inner
    (ContinuousLinearMap.apply ℝ (E (n + 1)) (EuclideanSpace.basisFun (Fin n) ℝ j)).continuous

lemma continuousOn_jac {n : ℕ} {f : E n → E (n + 1)} {U : Set (E n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (jac f) U :=
  continuous_normDet.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- Lower bound on `‖L x‖` for an injective linear map `L : E n →L[ℝ] E (n + 1)`. -/
lemma exists_pos_norm_le_apply {n : ℕ} {L : E n →L[ℝ] E (n + 1)}
    (hL : Function.Injective L) : ∃ c : ℝ, 0 < c ∧ ∀ x : E n, c * ‖x‖ ≤ ‖L x‖ := by
  let e : E n ≃ₗ[ℝ] LinearMap.range L.toLinearMap :=
    LinearEquiv.ofInjective L.toLinearMap hL
  let ec : E n ≃L[ℝ] LinearMap.range L.toLinearMap := e.toContinuousLinearEquiv
  have hpos : 0 < ‖ec.symm.toContinuousLinearMap‖ + 1 := by positivity
  refine ⟨(‖ec.symm.toContinuousLinearMap‖ + 1)⁻¹, inv_pos.mpr hpos, fun x => ?_⟩
  have h1 : ‖x‖ ≤ (‖ec.symm.toContinuousLinearMap‖ + 1) * ‖L x‖ := by
    calc ‖x‖ = ‖ec.symm (ec x)‖ := by simp
      _ ≤ ‖ec.symm.toContinuousLinearMap‖ * ‖ec x‖ := ec.symm.toContinuousLinearMap.le_opNorm _
      _ = ‖ec.symm.toContinuousLinearMap‖ * ‖L x‖ := rfl
      _ ≤ (‖ec.symm.toContinuousLinearMap‖ + 1) * ‖L x‖ := by
        gcongr; linarith
  calc (‖ec.symm.toContinuousLinearMap‖ + 1)⁻¹ * ‖x‖
      ≤ (‖ec.symm.toContinuousLinearMap‖ + 1)⁻¹ * ((‖ec.symm.toContinuousLinearMap‖ + 1) * ‖L x‖) := by
        gcongr
    _ = ‖L x‖ := by field_simp

/-- Local bilipschitz estimate for `f ∘ L⁻¹` near `u₀` using the mean value inequality. -/
lemma local_hausdorffMeasure_bounds {n : ℕ} {f : E n → E (n + 1)} {U : Set (E n)}
    {u₀ : E n} {ε : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hu₀ : u₀ ∈ U) (hder : Function.Injective (fderiv ℝ f u₀))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball u₀ δ ⊆ U ∧
      ∀ S : Set (E n), S ⊆ Metric.ball u₀ δ →
        ENNReal.ofReal ((1 - ε) ^ n * jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S ≤
          Measure.hausdorffMeasure (n : ℝ) (f '' S) ∧
        Measure.hausdorffMeasure (n : ℝ) (f '' S) ≤
          ENNReal.ofReal ((1 + ε) ^ n * jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S := by
  set L : E n →L[ℝ] E (n + 1) := fderiv ℝ f u₀
  obtain ⟨c, hcpos, hc⟩ := exists_pos_norm_le_apply hder
  have hη : 0 < ε * c := mul_pos hε0 hcpos
  have hcont := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hu₀)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont (ε * c) hη
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂, ?_⟩
  intro S hS
  set B := Metric.ball u₀ (min δ₁ δ₂)
  have hBU : B ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  have hdiff : ∀ x ∈ B, HasFDerivWithinAt (fun y => f y - L y) (fderiv ℝ f x - L) B x := by
    intro x hx
    have hfx : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hf.contDiffAt (hU.mem_nhds (hBU hx))).differentiableAt one_ne_zero).hasFDerivAt
    exact (hfx.sub L.hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ x ∈ B, ‖fderiv ℝ f x - L‖ ≤ ε * c := fun x hx =>
    le_of_lt (by
      simpa [dist_eq_norm] using hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))
  have hmvt : ∀ x ∈ B, ∀ y ∈ B, ‖(f x - f y) - L (x - y)‖ ≤ ε * c * ‖x - y‖ := by
    intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff hbound (convex_ball u₀ (min δ₁ δ₂)) hy hx
    simpa [sub_sub_sub_comm, map_sub] using h
  let e : E n ≃ₗ[ℝ] LinearMap.range L.toLinearMap :=
    LinearEquiv.ofInjective L.toLinearMap hder
  have he_symm : ∀ x : E n, e.symm (L.toLinearMap.rangeRestrict x) = x := fun x =>
    e.symm_apply_apply x
  let g : LinearMap.range L.toLinearMap → E (n + 1) := fun w => f (e.symm w)
  have hg_img : g '' (L.toLinearMap.rangeRestrict '' S) = f '' S := by
    ext z; simp only [Set.mem_image, g]
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [he_symm]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L.toLinearMap.rangeRestrict x, ⟨x, hx, rfl⟩, by rw [he_symm]⟩
  have hL_range : Measure.hausdorffMeasure (n : ℝ) (L.toLinearMap.rangeRestrict '' S) =
      ENNReal.ofReal (jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S := by
    have h := LinearMap.hausdorffMeasure_image (L.toLinearMap.rangeRestrict) S
    rw [finrank_euclideanSpace_fin] at h
    have hnd : L.toLinearMap.rangeRestrict.normDet = jac f u₀ := by
      unfold jac
      exact LinearMap.normDet_codRestrict _
    rwa [hnd] at h
  have hpair : ∀ x ∈ S, ∀ y ∈ S,
      (1 - ε) * ‖L (x - y)‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ (1 + ε) * ‖L (x - y)‖ := by
    intro x hx y hy
    have hm := hmvt x (hS hx) y (hS hy)
    have hcx : ε * c * ‖x - y‖ ≤ ε * ‖L (x - y)‖ := by
      rw [mul_assoc]; gcongr; exact hc (x - y)
    have htri : ‖(f x - f y) - L (x - y)‖ ≤ ε * ‖L (x - y)‖ := hm.trans hcx
    constructor
    · have := norm_sub_norm_le (L (x - y)) (f x - f y)
      have hsym : ‖L (x - y) - (f x - f y)‖ = ‖(f x - f y) - L (x - y)‖ := norm_sub_rev _ _
      linarith
    · have := norm_add_le ((f x - f y) - L (x - y)) (L (x - y))
      simp only [sub_add_cancel] at this
      linarith
  have hlip : LipschitzOnWith (1 + ε).toNNReal g (L.toLinearMap.rangeRestrict '' S) := by
    intro w₁ hw₁ w₂ hw₂
    rcases hw₁ with ⟨x, hx, rfl⟩
    rcases hw₂ with ⟨y, hy, rfl⟩
    simp only [edist_dist, dist_eq_norm, g, he_symm]
    have hle := (hpair x hx y hy).2
    have hcoe : ((1 + ε).toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 + ε) := rfl
    rw [hcoe, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by
      have : ‖f x - f y‖ ≤ (1 + ε) * ‖L x - L y‖ := by simpa [map_sub] using hle
      exact this)
  have hanti : AntilipschitzWith (1 - ε)⁻¹.toNNReal
      (Set.domRestrict (L.toLinearMap.rangeRestrict '' S) g) := by
    intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rcases hw₁ with ⟨x, hx, rfl⟩
    rcases hw₂ with ⟨y, hy, rfl⟩
    simp only [Set.domRestrict_apply, edist_dist, dist_eq_norm, g, he_symm]
    have hle := (hpair x hx y hy).1
    have hpos1 : 0 < 1 - ε := by linarith
    have hcoe : ((1 - ε)⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 - ε)⁻¹ := rfl
    rw [hcoe, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖L x - L y‖ ≤ (1 - ε)⁻¹ * ‖f x - f y‖
    rw [← map_sub]
    calc ‖L (x - y)‖ = (1 - ε)⁻¹ * ((1 - ε) * ‖L (x - y)‖) := by field_simp
      _ ≤ (1 - ε)⁻¹ * ‖f x - f y‖ := by gcongr
  constructor
  · have hlow := hanti.le_hausdorffMeasure_image (show (0 : ℝ) ≤ n by positivity) Set.univ
    have himg2 : Set.domRestrict (L.toLinearMap.rangeRestrict '' S) g '' Set.univ = f '' S := by
      rw [← hg_img]; ext z; simp
    rw [himg2] at hlow
    have hmu : Measure.hausdorffMeasure (n : ℝ) (Set.univ : Set (L.toLinearMap.rangeRestrict '' S)) =
        Measure.hausdorffMeasure (n : ℝ) (L.toLinearMap.rangeRestrict '' S) := by
      rw [← (isometry_subtype_coe).hausdorffMeasure_image (Or.inl (by positivity))]
      congr 1; ext x; simp
    rw [hmu, hL_range] at hlow
    have hpow : ENNReal.ofReal ((1 - ε) ^ n) * ((((1 - ε)⁻¹.toNNReal : ℝ≥0∞) ^ (n : ℝ))) = 1 := by
      have hcoe : ((1 - ε)⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 - ε)⁻¹ := rfl
      rw [ENNReal.rpow_natCast, hcoe,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow, ENNReal.ofReal_one]
    calc ENNReal.ofReal ((1 - ε) ^ n * jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S
        = ENNReal.ofReal ((1 - ε) ^ n) * (ENNReal.ofReal (jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((1 - ε) ^ n) *
            ((((1 - ε)⁻¹.toNNReal : ℝ≥0∞) ^ (n : ℝ)) * Measure.hausdorffMeasure (n : ℝ) (f '' S)) := by
          gcongr
      _ = Measure.hausdorffMeasure (n : ℝ) (f '' S) := by
          rw [← mul_assoc, hpow, one_mul]
  · have hup := hlip.hausdorffMeasure_image_le (show (0 : ℝ) ≤ n by positivity)
    rw [hg_img, hL_range] at hup
    calc Measure.hausdorffMeasure (n : ℝ) (f '' S)
        ≤ ((1 + ε).toNNReal : ℝ≥0∞) ^ (n : ℝ) *
            (ENNReal.ofReal (jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S) := hup
      _ = ENNReal.ofReal ((1 + ε) ^ n * jac f u₀) * Measure.hausdorffMeasure (n : ℝ) S := by
          have hcoe : ((1 + ε).toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 + ε) := rfl
          rw [ENNReal.rpow_natCast, hcoe,
            ← ENNReal.ofReal_pow (by linarith), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]

/-- Local `H^n` area formula for a `C^1` embedding `f : U → E (n + 1)` with injective derivative. -/
lemma hausdorffMeasure_image_eq_lintegral {n : ℕ} {f : E n → E (n + 1)} {U A : Set (E n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hEmb : Topology.IsEmbedding (U.domRestrict f))
    (hRange : MeasurableSet (f '' U))
    (hder : ∀ u ∈ U, Function.Injective (fderiv ℝ f u))
    (hA : MeasurableSet A) (hAU : A ⊆ U) :
    Measure.hausdorffMeasure (n : ℝ) (f '' A) =
      ∫⁻ u in A, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) := by
  have hinj : Set.InjOn f U := by
    intro x hx y hy hxy
    have := hEmb.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
    exact congrArg Subtype.val this
  have hME : MeasurableEmbedding (U.domRestrict f) :=
    hEmb.measurableEmbedding (by simpa [Set.range_domRestrict] using hRange)
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal ((1 - ε) ^ n * (1 + ε)⁻¹) *
        ∫⁻ u in A, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) ≤
        Measure.hausdorffMeasure (n : ℝ) (f '' A) ∧
      Measure.hausdorffMeasure (n : ℝ) (f '' A) ≤
        ENNReal.ofReal ((1 + ε) ^ n * (1 - ε)⁻¹) *
          ∫⁻ u in A, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) := by
    intro ε hε0 hε1
    have hcontJ := continuousOn_jac hU hf
    have hball : ∀ u : A, ∃ δ : ℝ, 0 < δ ∧ Metric.ball u.1 δ ⊆ U ∧
        (∀ S : Set (E n), S ⊆ Metric.ball u.1 δ →
          ENNReal.ofReal ((1 - ε) ^ n * jac f u.1) * Measure.hausdorffMeasure (n : ℝ) S ≤
            Measure.hausdorffMeasure (n : ℝ) (f '' S) ∧
          Measure.hausdorffMeasure (n : ℝ) (f '' S) ≤
            ENNReal.ofReal ((1 + ε) ^ n * jac f u.1) * Measure.hausdorffMeasure (n : ℝ) S) ∧
        (∀ v ∈ Metric.ball u.1 δ,
          (1 - ε) * jac f u.1 ≤ jac f v ∧ jac f v ≤ (1 + ε) * jac f u.1) := by
      intro u
      obtain ⟨δ₁, hδ₁, hsub₁, hloc⟩ :=
        local_hausdorffMeasure_bounds hU hf (hAU u.2) (hder u.1 (hAU u.2)) hε0 hε1
      have hpos : 0 < ε * jac f u.1 := mul_pos hε0 (jac_pos (hder u.1 (hAU u.2)))
      have hcat := hcontJ.continuousAt (hU.mem_nhds (hAU u.2))
      obtain ⟨δ₂, hδ₂, hJ⟩ := Metric.continuousAt_iff.mp hcat (ε * jac f u.1) hpos
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁,
        fun S hS => hloc S (hS.trans (Metric.ball_subset_ball (min_le_left _ _))), ?_⟩
      intro v hv
      have hlt : |jac f v - jac f u.1| < ε * jac f u.1 := by
        simpa [Real.dist_eq] using hJ (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right _ _))
      have habs := abs_lt.mp hlt
      constructor <;> linarith
    choose δ hδpos hδsub hδloc hδJ using hball
    obtain ⟨t, ht_cnt, ht_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun u : A => Metric.ball u.1 (δ u))
        (fun _ => Metric.isOpen_ball)
    have hct : Countable t := ht_cnt.to_subtype
    let e : ℕ → Option t :=
      letI : Encodable t := Encodable.ofCountable t
      fun k => Encodable.decode (α := t) k
    let B : ℕ → Set (E n) := fun k =>
      match e k with | some u => Metric.ball u.1.1 (δ u.1) | none => ∅
    have hcov_nat : A ⊆ ⋃ k : ℕ, B k := by
      intro x hx
      let _ : Encodable t := Encodable.ofCountable t
      have hx' : x ∈ ⋃ u : A, Metric.ball u.1 (δ u) :=
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδpos ⟨x, hx⟩)⟩
      rw [← ht_cov] at hx'
      rcases Set.mem_iUnion₂.mp hx' with ⟨u, hu, hxu⟩
      refine Set.mem_iUnion.mpr ⟨Encodable.encode (⟨u, hu⟩ : t), ?_⟩
      simp [B, e, Encodable.encodek, hxu]
    let S : ℕ → Set (E n) := fun k => A ∩ disjointed B k
    have hBm : ∀ j, MeasurableSet (B j) := fun j => by
      dsimp only [B]
      cases e j with
      | some u => exact Metric.isOpen_ball.measurableSet
      | none => exact MeasurableSet.empty
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      hA.inter (MeasurableSet.disjointed hBm k)
    have hSdisj : Pairwise (Function.onFun Disjoint S) :=
      (disjoint_disjointed B).mono fun i j hij => hij.mono inter_subset_right inter_subset_right
    have hSunion : ⋃ k, S k = A := by
      rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr hcov_nat]
    have hfSdisj : Pairwise (Function.onFun Disjoint fun k => f '' S k) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have heq : x = y := hinj (hAU hx.1) (hAU hy.1) hxy.symm
      exact Set.disjoint_left.mp (hSdisj hij) hx (heq ▸ hy)
    have hfSunion : ⋃ k, f '' S k = f '' A := by rw [← image_iUnion, hSunion]
    have hpiece : ∀ k : ℕ,
        ENNReal.ofReal ((1 - ε) ^ n * (1 + ε)⁻¹) *
          ∫⁻ u in S k, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) ≤
          Measure.hausdorffMeasure (n : ℝ) (f '' S k) ∧
        Measure.hausdorffMeasure (n : ℝ) (f '' S k) ≤
          ENNReal.ofReal ((1 + ε) ^ n * (1 - ε)⁻¹) *
            ∫⁻ u in S k, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) := by
      intro k
      cases hek : e k with
      | none =>
        have hSempty : S k = ∅ := by
          ext x; simp only [S, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro _ hx
          have : x ∈ B k := disjointed_subset B k hx
          simp [B, hek] at this
        simp [hSempty]
      | some u =>
        have hSsub : S k ⊆ Metric.ball u.1.1 (δ u.1) := by
          intro x hx
          have : x ∈ B k := disjointed_subset B k hx.2
          simpa [B, hek] using this
        obtain ⟨hlow, hup⟩ := hδloc u.1 (S k) hSsub
        have hJ_low :
            ∫⁻ v in S k, ENNReal.ofReal ((1 - ε) * jac f u.1.1) ∂Measure.hausdorffMeasure (n : ℝ) ≤
            ∫⁻ v in S k, ENNReal.ofReal (jac f v) ∂Measure.hausdorffMeasure (n : ℝ) :=
          setLIntegral_mono' (hSm k) fun v hv => ENNReal.ofReal_le_ofReal (hδJ u.1 v (hSsub hv)).1
        have hJ_up :
            ∫⁻ v in S k, ENNReal.ofReal (jac f v) ∂Measure.hausdorffMeasure (n : ℝ) ≤
            ∫⁻ v in S k, ENNReal.ofReal ((1 + ε) * jac f u.1.1) ∂Measure.hausdorffMeasure (n : ℝ) :=
          setLIntegral_mono' (hSm k) fun v hv => ENNReal.ofReal_le_ofReal (hδJ u.1 v (hSsub hv)).2
        rw [setLIntegral_const] at hJ_low hJ_up
        constructor
        · calc ENNReal.ofReal ((1 - ε) ^ n * (1 + ε)⁻¹) *
                ∫⁻ v in S k, ENNReal.ofReal (jac f v) ∂Measure.hausdorffMeasure (n : ℝ)
              ≤ ENNReal.ofReal ((1 - ε) ^ n * (1 + ε)⁻¹) *
                  (ENNReal.ofReal ((1 + ε) * jac f u.1.1) * Measure.hausdorffMeasure (n : ℝ) (S k)) := by
                gcongr
            _ = ENNReal.ofReal ((1 - ε) ^ n * jac f u.1.1) * Measure.hausdorffMeasure (n : ℝ) (S k) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                congr 2; field_simp
            _ ≤ Measure.hausdorffMeasure (n : ℝ) (f '' S k) := hlow
        · calc Measure.hausdorffMeasure (n : ℝ) (f '' S k)
              ≤ ENNReal.ofReal ((1 + ε) ^ n * jac f u.1.1) * Measure.hausdorffMeasure (n : ℝ) (S k) := hup
            _ = ENNReal.ofReal ((1 + ε) ^ n * (1 - ε)⁻¹) *
                  (ENNReal.ofReal ((1 - ε) * jac f u.1.1) * Measure.hausdorffMeasure (n : ℝ) (S k)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                congr 2
                have hne : 1 - ε ≠ 0 := by linarith
                field_simp
            _ ≤ ENNReal.ofReal ((1 + ε) ^ n * (1 - ε)⁻¹) *
                  ∫⁻ v in S k, ENNReal.ofReal (jac f v) ∂Measure.hausdorffMeasure (n : ℝ) := by
                gcongr
    have hmeas_fS : ∀ k, MeasurableSet (f '' S k) := by
      intro k
      have hsub : S k ⊆ U := fun x hx => hAU hx.1
      have hpre : MeasurableSet ((Subtype.val : U → E n) ⁻¹' S k) :=
        measurable_subtype_coe (hSm k)
      have heq : f '' S k = (U.domRestrict f) '' ((Subtype.val : U → E n) ⁻¹' S k) := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
        · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [heq]
      exact hME.measurableSet_image.mpr hpre
    have hsum_f : Measure.hausdorffMeasure (n : ℝ) (f '' A) =
        ∑' k, Measure.hausdorffMeasure (n : ℝ) (f '' S k) := by
      rw [← hfSunion, measure_iUnion hfSdisj hmeas_fS]
    have hsum_i : ∫⁻ u in A, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) =
        ∑' k, ∫⁻ u in S k, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ) := by
      rw [← hSunion, lintegral_iUnion hSm hSdisj]
    rw [hsum_f, hsum_i, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun k => (hpiece k).1, ENNReal.tsum_le_tsum fun k => (hpiece k).2⟩
  set I := ∫⁻ u in A, ENNReal.ofReal (jac f u) ∂Measure.hausdorffMeasure (n : ℝ)
  set H := Measure.hausdorffMeasure (n : ℝ) (f '' A)
  have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - (1 / ((m : ℝ) + 2))) ^ n * (1 + (1 / ((m : ℝ) + 2)))⁻¹))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto (fun m : ℕ => (1 - (1 / ((m : ℝ) + 2))) ^ n * (1 + (1 / ((m : ℝ) + 2)))⁻¹)
        atTop (𝓝 ((1 - 0) ^ n * (1 + 0)⁻¹)) :=
      ((tendsto_const_nhds.sub ht).pow n).mul ((tendsto_const_nhds.add ht).inv₀ (by norm_num))
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 + (1 / ((m : ℝ) + 2))) ^ n * (1 - (1 / ((m : ℝ) + 2)))⁻¹))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto (fun m : ℕ => (1 + (1 / ((m : ℝ) + 2))) ^ n * (1 - (1 / ((m : ℝ) + 2)))⁻¹)
        atTop (𝓝 ((1 + 0) ^ n * (1 - 0)⁻¹)) :=
      ((tendsto_const_nhds.add ht).pow n).mul ((tendsto_const_nhds.sub ht).inv₀ (by norm_num))
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hI_le : I ≤ H := by
    by_cases hI0 : I = 0
    · simp [hI0]
    · by_cases hItop : I = ⊤
      · rw [hItop]
        have hpos : ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ n * (1 + (1 / 2 : ℝ))⁻¹) ≠ 0 := by
          simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
        have := (hbound_eps (1 / 2) (by norm_num) (by norm_num)).1
        rwa [show I = ⊤ from hItop, ENNReal.mul_top hpos] at this
      · have := le_of_tendsto (ENNReal.Tendsto.mul_const h1 (Or.inr hItop))
          (Eventually.of_forall fun m => (hbound_eps (1 / ((m : ℝ) + 2)) (by positivity)
            (by rw [div_lt_one (by positivity)]; linarith)).1)
        simpa using this
  have hH_le : H ≤ I := by
    by_cases hI0 : I = 0
    · have := (hbound_eps (1 / 2) (by norm_num) (by norm_num)).2
      simpa [hI0] using this
    · by_cases hItop : I = ⊤
      · simp [hItop]
      · have := ge_of_tendsto (ENNReal.Tendsto.mul_const h2 (Or.inr hItop))
          (Eventually.of_forall fun m => (hbound_eps (1 / ((m : ℝ) + 2)) (by positivity)
            (by rw [div_lt_one (by positivity)]; linarith)).2)
        simpa using this
  exact le_antisymm hH_le hI_le

/-- Pushforward of weighted `H^n` measure along a `C^1` embedding equals `H^n` restricted to its image. -/
lemma map_weighted_eq_restrict_hausdorffMeasure {n : ℕ} {f : E n → E (n + 1)} {U : Set (E n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hEmb : Topology.IsEmbedding (U.domRestrict f))
    (hRange : MeasurableSet (f '' U))
    (hder : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) :
    Measure.map (U.domRestrict f)
      (((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)).withDensity
        (fun u => ENNReal.ofReal (jac f u.1))) =
      (Measure.hausdorffMeasure (n : ℝ)).restrict (f '' U) := by
  have hfm : Measurable (U.domRestrict f) := hf.continuousOn.domRestrict.measurable
  ext s hs
  rw [Measure.map_apply hfm hs, Measure.restrict_apply hs,
    withDensity_apply _ (hfm hs)]
  set A : Set (E n) := U ∩ f ⁻¹' s
  have hA_sub : A ⊆ U := inter_subset_left
  have hA_eq : A = (Subtype.val : U → E n) '' ((U.domRestrict f) ⁻¹' s) := by
    ext x; constructor
    · rintro ⟨hxU, hxs⟩; exact ⟨⟨x, hxU⟩, hxs, rfl⟩
    · rintro ⟨⟨x, hxU⟩, hxs, rfl⟩; exact ⟨hxU, hxs⟩
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr (hfm hs)
  have hfA : f '' A = s ∩ f '' U := by
    ext z; constructor
    · rintro ⟨x, ⟨hxU, hxs⟩, rfl⟩; exact ⟨hxs, x, hxU, rfl⟩
    · rintro ⟨hzs, x, hxU, rfl⟩; exact ⟨x, ⟨hxU, hzs⟩, rfl⟩
  rw [← hfA, hausdorffMeasure_image_eq_lintegral hU hf hEmb hRange hder hA_meas hA_sub]
  have hme_coe : MeasurableEmbedding (Subtype.val : U → E n) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  have hcomap_map : Measure.map (Subtype.val : U → E n)
      ((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)) =
      (Measure.hausdorffMeasure (n : ℝ)).restrict U := by
    ext t ht
    rw [Measure.map_apply hme_coe.measurable ht, Measure.comap_apply _ hme_coe.injective
      (fun _ hs => hme_coe.measurableSet_image.mpr hs) _ (hme_coe.measurable ht),
      Measure.restrict_apply ht]
    congr 1; ext x; simp [and_comm]
  have hLHS : ∫⁻ u : U, ((U.domRestrict f) ⁻¹' s).indicator (fun u => ENNReal.ofReal (jac f u.1)) u
      ∂((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)) =
      ∫⁻ x : E n, A.indicator (fun x => ENNReal.ofReal (jac f x)) x
        ∂((Measure.hausdorffMeasure (n : ℝ)).restrict U) := by
    rw [← hcomap_map, lintegral_map (f := A.indicator (fun x => ENNReal.ofReal (jac f x)))
      (by
        refine Measurable.indicator ?_ hA_meas
        exact Measurable.ennreal_ofReal (continuous_normDet.measurable.comp (measurable_fderiv ℝ f)))
      hme_coe.measurable]
    refine lintegral_congr fun u => ?_
    by_cases hu : f u.1 ∈ s
    · have hA1 : u.1 ∈ A := ⟨u.2, hu⟩
      simp [hu, hA1]
    · have hA0 : u.1 ∉ A := fun h => hu h.2
      simp [hu, hA0]
  rw [show ∫⁻ u in (U.domRestrict f) ⁻¹' s, ENNReal.ofReal (jac f u.1)
      ∂((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)) =
      ∫⁻ u : U, ((U.domRestrict f) ⁻¹' s).indicator (fun u => ENNReal.ofReal (jac f u.1)) u
        ∂((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n))
    from (lintegral_indicator (hfm hs) _).symm, hLHS]
  rw [lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas,
    inter_eq_left.mpr hA_sub]

/-- On `E n`, `H^n` is a positive finite scalar multiple of Lebesgue measure `volume`. -/
lemma exists_pos_hausdorffMeasure_eq_smul_volume (n : ℕ) :
    ∃ c : NNReal, 0 < c ∧
      (Measure.hausdorffMeasure (n : ℝ) : Measure (E n)) = (c : ℝ≥0∞) • (volume : Measure (E n)) := by
  have hfr : (n : ℝ) = (Module.finrank ℝ (E n) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  haveI : (Measure.hausdorffMeasure (n : ℝ) : Measure (E n)).IsAddHaarMeasure := by
    rw [hfr]; exact isAddHaarMeasure_hausdorffMeasure
  refine ⟨Measure.addHaarScalarFactor (Measure.hausdorffMeasure (n : ℝ) : Measure (E n))
      (volume : Measure (E n)),
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul
    (Measure.hausdorffMeasure (n : ℝ) : Measure (E n)) (volume : Measure (E n))

/-- Integral change-of-variables for a `C^1` embedding `f : U → E (n + 1)` and continuous `g`. -/
lemma setIntegral_image_eq_setIntegral_jac {n : ℕ} {f : E n → E (n + 1)} {U : Set (E n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hEmb : Topology.IsEmbedding (U.domRestrict f))
    (hRange : MeasurableSet (f '' U))
    (hder : ∀ u ∈ U, Function.Injective (fderiv ℝ f u))
    {g : E (n + 1) → ℝ} (hg : ContinuousOn g (f '' U)) :
    ∫ x in f '' U, g x ∂Measure.hausdorffMeasure (n : ℝ) =
      ∫ u in U, g (f u) * jac f u ∂Measure.hausdorffMeasure (n : ℝ) := by
  set μU := ((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)).withDensity
    (fun u => ENNReal.ofReal (jac f u.1))
  have hmap := map_weighted_eq_restrict_hausdorffMeasure hU hf hEmb hRange hder
  have hfm : AEMeasurable (U.domRestrict f) μU := hf.continuousOn.domRestrict.measurable.aemeasurable
  have hg' : AEStronglyMeasurable g (Measure.map (U.domRestrict f) μU) :=
    hmap ▸ hg.aestronglyMeasurable hRange
  have hme : MeasurableEmbedding (Subtype.val : U → E n) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  have hmap_coe : Measure.map (Subtype.val : U → E n)
      ((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)) =
      (Measure.hausdorffMeasure (n : ℝ)).restrict U := by
    ext t ht
    rw [Measure.map_apply hme.measurable ht, Measure.comap_apply _ hme.injective
      (fun _ hs => hme.measurableSet_image.mpr hs) _ (hme.measurable ht),
      Measure.restrict_apply ht]
    congr 1; ext x; simp [and_comm]
  calc ∫ x in f '' U, g x ∂Measure.hausdorffMeasure (n : ℝ)
      = ∫ x, g x ∂(Measure.map (U.domRestrict f) μU) := by rw [hmap]
    _ = ∫ u : U, g (f u.1) ∂μU := integral_map hfm hg'
    _ = ∫ u : U, (ENNReal.ofReal (jac f u.1)).toReal • g (f u.1)
          ∂((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)) := by
        exact integral_withDensity_eq_integral_toReal_smul
          ((continuous_normDet.measurable.comp (measurable_fderiv ℝ f)).comp measurable_subtype_coe |>.ennreal_ofReal)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = ∫ u : U, g (f u.1) * jac f u.1
          ∂((Measure.hausdorffMeasure (n : ℝ)).comap (Subtype.val : U → E n)) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (jac_nonneg f u.1), smul_eq_mul, mul_comm]
    _ = ∫ u in U, g (f u) * jac f u ∂Measure.hausdorffMeasure (n : ℝ) := by
        rw [← hmap_coe, integral_map hme.measurable.aemeasurable]
        have h1 : ContinuousOn (fun u : E n => g (f u)) U :=
          hg.comp hf.continuousOn (fun _ hu => ⟨_, hu, rfl⟩)
        have h2 : ContinuousOn (jac f) U := continuousOn_jac hU hf
        have h3 : ContinuousOn (fun u : E n => g (f u) * jac f u) U := h1.mul h2
        rw [hmap_coe]
        exact h3.aestronglyMeasurable hU.measurableSet

-- ===================== PART 3: TANGENT TRACE & JACOBI FORMULA =====================

noncomputable def gramMatrix {n : ℕ} (L : E n →L[ℝ] E (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))

noncomputable def crossGram {n : ℕ} (L B : E n →L[ℝ] E (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪L (EuclideanSpace.basisFun (Fin n) ℝ i), B (EuclideanSpace.basisFun (Fin n) ℝ j)⟫_ℝ

noncomputable def tTrace {n : ℕ} (L B : E n →L[ℝ] E (n + 1)) : ℝ :=
  ((gramMatrix L)⁻¹ * crossGram L B).trace

/-- Tangential divergence of `B : E (n + 1) →L[ℝ] E (n + 1)` on an `n`-plane `V`. -/
noncomputable def tangentDiv {n : ℕ} (V : Submodule ℝ (E (n + 1))) (B : E (n + 1) →L[ℝ] E (n + 1)) : ℝ :=
  LinearMap.trace ℝ V ((V.orthogonalProjectionOnto.toLinearMap.comp B.toLinearMap).comp V.subtype)

lemma tangentDiv_eq_sum_orthonormalBasis {n : ℕ} {V : Submodule ℝ (E (n + 1))}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (B : E (n + 1) →L[ℝ] E (n + 1)) :
    tangentDiv V B = ∑ i : ι, ⟪(b i : E (n + 1)), B (b i : E (n + 1))⟫_ℝ := by
  unfold tangentDiv
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change b.repr _ i = _
  rw [b.repr_apply_apply]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
    OrthonormalBasis.coe_toBasis]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (B (b i : E (n + 1)))

lemma tTrace_eq_tangentDiv {n : ℕ} {L : E n →L[ℝ] E (n + 1)} (hL : Function.Injective L)
    (B : E (n + 1) →L[ℝ] E (n + 1)) :
    tTrace L (B.comp L) = tangentDiv (LinearMap.range L.toLinearMap) B := by
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  let e : E n ≃ₗ[ℝ] LinearMap.range L.toLinearMap := LinearEquiv.ofInjective L.toLinearMap hL
  let bv : Module.Basis (Fin n) ℝ (LinearMap.range L.toLinearMap) := e0.toBasis.map e
  unfold tangentDiv
  rw [LinearMap.trace_eq_matrix_trace ℝ bv]
  -- Both sides are trace of the matrix of P_V ∘ B ∘ V.subtype in basis bv!
  have hG_inv : (gramMatrix L)⁻¹ * gramMatrix L = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_gram_pos hL).ne')
  have hrepr : ∀ (w : LinearMap.range L.toLinearMap) (i : Fin n),
      bv.repr w i = ∑ j : Fin n, (gramMatrix L)⁻¹ i j * ⟪L (e0 j), (w : E (n + 1))⟫_ℝ := by
    intro w i
    have hw : (w : E (n + 1)) = ∑ k : Fin n, bv.repr w k • L (e0 k) := by
      have := (bv.sum_repr w).symm
      rw [this]
      simp [bv, e]
    have hdot : ∀ j : Fin n, ⟪L (e0 j), (w : E (n + 1))⟫_ℝ = ∑ k : Fin n, gramMatrix L j k * bv.repr w k := by
      intro j
      rw [hw, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, mul_comm]
      rfl
    simp_rw [hdot, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin n, ∑ j : Fin n, (gramMatrix L)⁻¹ i j * gramMatrix L j k * bv.repr w k =
        (if i = k then (1 : ℝ) else 0) * bv.repr w k := by
      intro k
      rw [← Finset.sum_mul]
      congr 1
      have := congrFun (congrFun hG_inv i) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hsum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    simp
  unfold tTrace
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply, crossGram, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrepr]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype, bv,
    Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, e, LinearEquiv.ofInjective_apply]
  have hjmem : L (e0 j) ∈ LinearMap.range L.toLinearMap := ⟨e0 j, rfl⟩
  have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    ⟨L (e0 j), hjmem⟩ (B (L (e0 i)))
  exact h.symm

lemma tTrace_add {n : ℕ} (L B₁ B₂ : E n →L[ℝ] E (n + 1)) :
    tTrace L (B₁ + B₂) = tTrace L B₁ + tTrace L B₂ := by
  unfold tTrace
  have h : crossGram L (B₁ + B₂) = crossGram L B₁ + crossGram L B₂ := by
    ext i j; simp [crossGram, inner_add_right]
  rw [h, Matrix.mul_add, Matrix.trace_add]

lemma tTrace_comp_equiv {n : ℕ} (L B : E n →L[ℝ] E (n + 1)) (A : E n ≃L[ℝ] E n) :
    tTrace (L.comp A.toContinuousLinearMap) (B.comp A.toContinuousLinearMap) = tTrace L B := by
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix e0.toBasis e0.toBasis A.toLinearMap
  have hM : ∀ j : Fin n, A (e0 j) = ∑ k : Fin n, M k j • e0 k := fun j => by
    have := (e0.toBasis.sum_repr (A (e0 j))).symm
    simpa [M, LinearMap.toMatrix_apply] using this
  have hG : gramMatrix (L.comp A.toContinuousLinearMap) = Mᵀ * gramMatrix L * M := by
    ext i j
    simp only [gramMatrix, Matrix.gram_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hM i, hM j, map_sum, map_sum, sum_inner]
    trans (∑ k : Fin n, ∑ l : Fin n, M k i * ⟪L (e0 k), L (e0 l)⟫_ℝ * M l j)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_left, inner_sum]
      simp_rw [map_smul, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
  have hC : crossGram (L.comp A.toContinuousLinearMap) (B.comp A.toContinuousLinearMap) =
      Mᵀ * crossGram L B * M := by
    ext i j
    simp only [crossGram, Matrix.of_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hM i, hM j, map_sum, map_sum, sum_inner]
    trans (∑ k : Fin n, ∑ l : Fin n, M k i * ⟪L (e0 k), B (e0 l)⟫_ℝ * M l j)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_left, inner_sum]
      simp_rw [map_smul, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
  have hMu : IsUnit M.det := by
    have hdet : M.det = A.toLinearMap.det := LinearMap.det_toMatrix e0.toBasis A.toLinearMap
    rw [hdet]
    have hmul : A.toLinearMap.det * A.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    exact isUnit_iff_exists_inv.mpr ⟨A.symm.toLinearMap.det, hmul⟩
  have hMTu : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  unfold tTrace
  rw [hG, hC, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc (M⁻¹ * ((gramMatrix L)⁻¹ * Mᵀ⁻¹) * (Mᵀ * crossGram L B * M)).trace
      = (M⁻¹ * ((gramMatrix L)⁻¹ * (Mᵀ⁻¹ * Mᵀ) * crossGram L B) * M).trace := by
        simp only [Matrix.mul_assoc]
    _ = (M⁻¹ * ((gramMatrix L)⁻¹ * crossGram L B) * M).trace := by
        rw [Matrix.nonsing_inv_mul _ hMTu, Matrix.mul_one]
    _ = ((gramMatrix L)⁻¹ * crossGram L B * (M * M⁻¹)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm M⁻¹, Matrix.mul_assoc]
    _ = ((gramMatrix L)⁻¹ * crossGram L B).trace := by
        rw [Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one]

lemma tTrace_of_isometry {n : ℕ} {L : E n →L[ℝ] E (n + 1)} (hL : Isometry L)
    (B : E n →L[ℝ] E (n + 1)) :
    tTrace L B = ∑ i : Fin n, ⟪L (EuclideanSpace.basisFun (Fin n) ℝ i), B (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ := by
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  have hG : gramMatrix L = 1 := by
    ext i j
    simp only [gramMatrix, Matrix.gram_apply, Matrix.one_apply]
    have hli : ∀ u v : E n, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v =>
      (⟨L.toLinearMap, fun x => hL.norm_map_of_map_zero (map_zero L) x⟩ : E n →ₗᵢ[ℝ] E (n + 1)).inner_map_map u v
    rw [hli]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, real_inner_self_eq_norm_sq, e0.orthonormal.1 i, one_pow]
    · rw [if_neg hij, e0.orthonormal.2 hij]
  unfold tTrace
  rw [hG, inv_one, Matrix.one_mul]
  rfl

/-- Derivative of `det (G t)` at `t = 0` when `G 0 = 1`. -/
lemma hasDerivAt_det_at_one {n : ℕ} (G : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G' : Matrix (Fin n) (Fin n) ℝ)
    (h0 : G 0 = 1)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0) :
    HasDerivAt (fun t => (G t).det) G'.trace 0 := by
  have heq : (fun t => (G t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, G t (σ i) i := by
    ext t; rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, G t (σ i) i)
        (if σ = 1 then G'.trace else 0) 0 := by
    intro σ
    have hp := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
      (f := fun i t => G t (σ i) i) (f' := fun i => G' (σ i) i) (fun i _ => hG (σ i) i)
    have hmul := hp.const_mul (Equiv.Perm.sign σ : ℝ)
    have hval : (Equiv.Perm.sign σ : ℝ) *
        (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, G 0 (σ j) j) * G' (σ k) k) =
        if σ = 1 then G'.trace else 0 := by
      by_cases hσ : σ = 1
      · rw [if_pos hσ]; subst hσ
        simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
          Matrix.trace, Matrix.diag]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∏ j ∈ Finset.univ.erase i, G 0 j j = 1 :=
          Finset.prod_eq_one fun j _ => by simp [h0]
        rw [h1, one_mul]
      · rw [if_neg hσ]
        have hmove : ∃ i j : Fin n, i ≠ j ∧ σ i ≠ i ∧ σ j ≠ j := by
          have hex : ∃ i : Fin n, σ i ≠ i := by
            by_contra h; push_neg at h; exact hσ (Equiv.ext h)
          rcases hex with ⟨i, hi⟩
          refine ⟨i, σ i, hi.symm, hi, fun h => hi (σ.injective h)⟩
        rcases hmove with ⟨i₁, i₂, hne, hi₁, hi₂⟩
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        have hex_other : ∃ j ∈ Finset.univ.erase k, σ j ≠ j := by
          by_cases hk : k = i₁
          · subst hk; exact ⟨i₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, hi₂⟩
          · exact ⟨i₁, Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩, hi₁⟩
        rcases hex_other with ⟨j, hj, hσj⟩
        exact mul_eq_zero_of_left
          (Finset.prod_eq_zero hj (by simp [h0, Matrix.one_apply, hσj])) _
    rw [← hval]
    exact hmul
  have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun σ _ => hterm σ)
  simpa using this

/-- Jacobi's formula for `LinearMap.normDet` along a linear perturbation `t ↦ L + t • B`. -/
lemma hasDerivAt_normDet_add_smul {n : ℕ} {L : E n →L[ℝ] E (n + 1)} (hL : Function.Injective L)
    (B : E n →L[ℝ] E (n + 1)) :
    HasDerivAt (fun t : ℝ => (L + t • B).toLinearMap.normDet)
      (L.toLinearMap.normDet * tTrace L B) 0 := by
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  have hfr : Module.finrank ℝ (LinearMap.range L.toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hL, finrank_euclideanSpace_fin]
  let bv : OrthonormalBasis (Fin n) ℝ (LinearMap.range L.toLinearMap) :=
    (stdOrthonormalBasis ℝ (LinearMap.range L.toLinearMap)).reindex (finCongr hfr)
  let Q : E n →ₗᵢ[ℝ] E (n + 1) :=
    (LinearMap.range L.toLinearMap).subtypeₗᵢ.comp (e0.equiv bv (Equiv.refl _)).toLinearIsometry
  let eL : E n ≃ₗ[ℝ] LinearMap.range L.toLinearMap := LinearEquiv.ofInjective L.toLinearMap hL
  let S : E n ≃L[ℝ] E n := (eL.trans (e0.equiv bv (Equiv.refl _)).symm.toLinearEquiv).toContinuousLinearEquiv
  have hQS : ∀ x : E n, Q (S x) = L x := by
    intro x
    change ((e0.equiv bv (Equiv.refl _)) ((e0.equiv bv (Equiv.refl _)).symm (eL x)) : E (n + 1)) = L x
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hcomp_L : L.comp S.symm.toContinuousLinearMap = Q.toContinuousLinearMap := by
    ext x; simp [← hQS]
  have hscale : ∀ t : ℝ, (L + t • B).toLinearMap.normDet =
      ((L + t • B).comp S.symm.toContinuousLinearMap).toLinearMap.normDet * S.toLinearMap.normDet := by
    intro t
    have h1 : (L + t • B).toLinearMap =
        ((L + t • B).comp S.symm.toContinuousLinearMap).toLinearMap.comp S.toLinearMap := by
      ext x; simp
    rw [h1, LinearMap.normDet_comp_of_finrank_eq _ _ rfl]
  have hS_nd : S.toLinearMap.normDet = L.toLinearMap.normDet := by
    have h := hscale 0
    have h0L : (L + (0 : ℝ) • B) = L := by ext x; simp
    rw [h0L, hcomp_L] at h
    have hq1 : Q.toLinearMap.normDet = 1 := Q.normDet_eq_one
    change L.toLinearMap.normDet = Q.toLinearMap.normDet * S.toLinearMap.normDet at h
    rw [hq1, one_mul] at h
    exact h.symm
  let B' : E n →L[ℝ] E (n + 1) := B.comp S.symm.toContinuousLinearMap
  have heq : (fun t : ℝ => (L + t • B).toLinearMap.normDet) =
      fun t => Real.sqrt (gramMatrix (Q.toContinuousLinearMap + t • B')).det * L.toLinearMap.normDet := by
    ext t
    rw [hscale t, hS_nd, normDet_eq_sqrt_det_gram]
    congr 3
    ext i j
    simp only [gramMatrix, Matrix.gram_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearEquiv.coe_coe, B', ← hQS]
    simp
  rw [heq]
  have hG0 : gramMatrix Q.toContinuousLinearMap = 1 := by
    ext i j
    simp only [gramMatrix, Matrix.gram_apply, Matrix.one_apply]
    change ⟪Q (e0 i), Q (e0 j)⟫_ℝ = _
    rw [Q.inner_map_map]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, e0.orthonormal.1 i, one_pow]
    · rw [if_neg hij, e0.orthonormal.2 hij]
  let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => gramMatrix (Q.toContinuousLinearMap + t • B')
  let G' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ⟪Q (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), Q (e0 j)⟫_ℝ
  have hG_deriv : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0 := by
    intro i j
    have hval : (fun t => G t i j) = fun t =>
        ⟪Q (e0 i), Q (e0 j)⟫_ℝ +
          t * (⟪Q (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), Q (e0 j)⟫_ℝ) +
          t ^ 2 * ⟪B' (e0 i), B' (e0 j)⟫_ℝ := by
      ext t
      simp only [G, gramMatrix, Matrix.gram_apply, add_apply, smul_apply,
        LinearIsometry.coe_toContinuousLinearMap,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hval]
    have h1 : HasDerivAt (fun t : ℝ => t * (⟪Q (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), Q (e0 j)⟫_ℝ))
        (⟪Q (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), Q (e0 j)⟫_ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ⟪B' (e0 i), B' (e0 j)⟫_ℝ) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ⟪B' (e0 i), B' (e0 j)⟫_ℝ)
      simpa using this
    have h3 := ((hasDerivAt_const (0 : ℝ) ⟪Q (e0 i), Q (e0 j)⟫_ℝ).add h1).add h2
    have hzero : 0 + (⟪Q (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), Q (e0 j)⟫_ℝ) + 0 = G' i j := by
      simp [G']
    rwa [hzero] at h3
  have hG0' : G 0 = 1 := by
    change gramMatrix (Q.toContinuousLinearMap + (0 : ℝ) • B') = 1
    have h0Q : Q.toContinuousLinearMap + (0 : ℝ) • B' = Q.toContinuousLinearMap := by ext x; simp
    rw [h0Q, hG0]
  have hdet := hasDerivAt_det_at_one G G' hG0' hG_deriv
  have hdet0 : (G 0).det = 1 := by rw [hG0', Matrix.det_one]
  have hsqrt := hdet.sqrt (by rw [hdet0]; norm_num)
  have htrace_eq : G'.trace = 2 * tTrace L B := by
    have htc : tTrace Q.toContinuousLinearMap B' = tTrace L B := by
      have h := tTrace_comp_equiv L B S.symm
      rw [hcomp_L] at h
      exact h
    rw [← htc]
    have hQiso : Isometry Q.toContinuousLinearMap := Q.isometry
    rw [tTrace_of_isometry hQiso B']
    simp only [Matrix.trace, Matrix.diag, G', Matrix.of_apply, Finset.sum_add_distrib, two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have hmul := hsqrt.mul_const L.toLinearMap.normDet
  have hval_eq : G'.trace / (2 * Real.sqrt (G 0).det) * L.toLinearMap.normDet =
      L.toLinearMap.normDet * tTrace L B := by
    rw [hdet0, Real.sqrt_one, htrace_eq]; ring
  exact hmul.congr_deriv hval_eq

-- ===================== PART 3B & 3C: GOOD PATCHES & FIRST VARIATION =====================

/-- A local smooth embedding whose image equals `M ∩ V` for an open ambient set `V`. -/
structure IsGoodPatch {n : ℕ} (M : Set (E (n + 1))) (f : E n → E (n + 1))
    (U : Set (E n)) (V : Set (E (n + 1))) : Prop where
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  contDiffOn : ContDiffOn ℝ ∞ f U
  isEmbedding : Topology.IsEmbedding (U.domRestrict f)
  fderiv_inj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)
  image_eq : f '' U = M ∩ V

/-- Every point of a minimal hypersurface has a good patch neighborhood. -/
lemma exists_goodPatch {n : ℕ} {M : Set (E (n + 1))} (hMin : MinimalHypersurface n M)
    {x : E (n + 1)} (hx : x ∈ M) :
    ∃ (f : E n → E (n + 1)) (U : Set (E n)) (V : Set (E (n + 1))),
      x ∈ V ∧ IsGoodPatch M f U V := by
  obtain ⟨f, ⟨hf0, hIso, U₀, hU₀, h0U₀, hfC, hEmb, hsub, hnhds⟩, _⟩ := hMin x hx
  have hcontD := (hfC.continuousOn_fderiv_of_isOpen hU₀ (by simp)).continuousAt (hU₀.mem_nhds h0U₀)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcontD (1 / 2) (by norm_num)
  set U₁ : Set (E n) := U₀ ∩ Metric.ball 0 δ₁
  have hU₁ : IsOpen U₁ := hU₀.inter Metric.isOpen_ball
  have h0U₁ : (0 : E n) ∈ U₁ := ⟨h0U₀, Metric.mem_ball_self hδ₁⟩
  have hinjD : ∀ u ∈ U₁, Function.Injective (fderiv ℝ f u) := by
    intro u hu
    have hdist : ‖fderiv ℝ f u - fderiv ℝ f 0‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hball₁ (Metric.mem_ball.mp hu.2)
    have hlb : ∀ v : E n, (1 / 2) * ‖v‖ ≤ ‖fderiv ℝ f u v‖ := by
      intro v
      have hv0 : ‖fderiv ℝ f 0 v‖ = ‖v‖ := by
        simpa [dist_eq_norm, map_zero] using hIso.dist_eq v 0
      have h1 : ‖(fderiv ℝ f u - fderiv ℝ f 0) v‖ ≤ ‖fderiv ℝ f u - fderiv ℝ f 0‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 := norm_sub_norm_le (fderiv ℝ f 0 v) (fderiv ℝ f u v)
      have h3 : ‖fderiv ℝ f 0 v - fderiv ℝ f u v‖ = ‖(fderiv ℝ f u - fderiv ℝ f 0) v‖ := by
        rw [norm_sub_rev]; rfl
      have h4 : ‖fderiv ℝ f u - fderiv ℝ f 0‖ * ‖v‖ ≤ (1 / 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hdist.le (norm_nonneg v)
      linarith
    intro v w hvw
    have : ‖v - w‖ = 0 := by
      have h := hlb (v - w)
      rw [map_sub, hvw, sub_self, norm_zero] at h
      linarith [norm_nonneg (v - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  -- Since U₁ is open in U₀ and f is an embedding on U₀, f '' U₁ is open in f '' U₀, hence in 𝓝[M] x
  have hU₁_nhds : f '' U₁ ∈ 𝓝[M] x := by
    have hopen_sub : IsOpen ((Subtype.val : U₀ → E n) ⁻¹' U₁) :=
      hU₁.preimage continuous_subtype_val
    obtain ⟨W, hWopen, hW⟩ := hEmb.isInducing.isOpen_iff.mp hopen_sub
    have hxW : x ∈ W := by
      have h0mem : (⟨0, h0U₀⟩ : U₀) ∈ (Subtype.val : U₀ → E n) ⁻¹' U₁ := h0U₁
      rw [← hW] at h0mem
      simpa [hf0] using h0mem
    have hsubW : f '' U₀ ∩ W ⊆ f '' U₁ := by
      rintro z ⟨⟨u, hu, rfl⟩, hzW⟩
      have : (⟨u, hu⟩ : U₀) ∈ (Subtype.val : U₀ → E n) ⁻¹' U₁ := by
        rw [← hW]; exact hzW
      exact ⟨u, this, rfl⟩
    exact Filter.mem_of_superset (Filter.inter_mem hnhds (mem_nhdsWithin_of_mem_nhds (hWopen.mem_nhds hxW))) hsubW
  rw [mem_nhdsWithin] at hU₁_nhds
  rcases hU₁_nhds with ⟨V, hVopen, hxV, hMV⟩
  set U : Set (E n) := U₁ ∩ f ⁻¹' V
  have hUopen : IsOpen U := (hfC.continuousOn.mono inter_subset_left).isOpen_inter_preimage hU₁ hVopen
  have himg : f '' U = M ∩ V := by
    ext z; constructor
    · rintro ⟨u, ⟨hu₁, huzV⟩, rfl⟩
      exact ⟨hsub ⟨u, hu₁.1, rfl⟩, huzV⟩
    · rintro hz
      obtain ⟨u, hu₁, rfl⟩ := hMV ⟨hz.2, hz.1⟩
      exact ⟨u, ⟨hu₁, hz.2⟩, rfl⟩
  refine ⟨f, U, V, hxV, hUopen, hVopen, hfC.mono (inter_subset_left.trans inter_subset_left), ?_, ?_, himg⟩
  · have hinc : Continuous (fun u : U => (⟨u.1, u.2.1.1⟩ : U₀)) :=
      continuous_subtype_val.subtype_mk _
    have hinc_emb : Topology.IsEmbedding (fun u : U => (⟨u.1, u.2.1.1⟩ : U₀)) :=
      Topology.IsEmbedding.of_comp hinc continuous_subtype_val Topology.IsEmbedding.subtypeVal
    exact hEmb.comp hinc_emb
  · exact fun u hu => hinjD u hu.1

/-- Local finiteness of `H^n` on any compact subset of a closed minimal hypersurface. -/
lemma hausdorffMeasure_inter_compact_lt_top {n : ℕ} {M K : Set (E (n + 1))}
    (hClosed : IsClosed M) (hMin : MinimalHypersurface n M) (hK : IsCompact K) :
    Measure.hausdorffMeasure (n : ℝ) (M ∩ K) < ⊤ := by
  have hMK : IsCompact (M ∩ K) := hK.inter_left hClosed
  have hloc : ∀ x ∈ M ∩ K, ∃ V : Set (E (n + 1)), IsOpen V ∧ x ∈ V ∧
      Measure.hausdorffMeasure (n : ℝ) (M ∩ V) < ⊤ := by
    intro x hx
    obtain ⟨f, U, V, hxV, hP⟩ := exists_goodPatch hMin hx.1
    obtain ⟨u, huU, hfu⟩ := (hP.image_eq ▸ ⟨hx.1, hxV⟩ : x ∈ f '' U)
    obtain ⟨δ, hδ, hcl_sub⟩ := Metric.isOpen_iff.mp hP.isOpen_U u huU
    set B := Metric.closedBall u (δ / 2)
    have hB_sub : B ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hcl_sub
    have hB_comp : IsCompact B := isCompact_closedBall u (δ / 2)
    have hcontD := hP.contDiffOn.continuousOn_fderiv_of_isOpen hP.isOpen_U (by simp)
    obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn (hcontD.mono hB_sub)
    set L : ℝ := max C 0
    have hLnn : 0 ≤ L := le_max_right _ _
    have hdiff : ∀ v ∈ B, HasFDerivWithinAt f (fderiv ℝ f v) B v := fun v hv =>
      ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds (hB_sub hv))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hlip : LipschitzOnWith L.toNNReal f B := by
      refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hdiff (fun v hv => ?_) (convex_closedBall u (δ / 2))
      change ‖fderiv ℝ f v‖ ≤ (L.toNNReal : ℝ)
      rw [Real.coe_toNNReal L hLnn]
      exact (hC v hv).trans (le_max_left _ _)
    have hfin_fB : Measure.hausdorffMeasure (n : ℝ) (f '' B) < ⊤ := by
      refine lt_of_le_of_lt (hlip.hausdorffMeasure_image_le (by positivity)) ?_
      have hB_fin : Measure.hausdorffMeasure (n : ℝ) B < ⊤ := by
        have hfr : (n : ℝ) = (Module.finrank ℝ (E n) : ℝ) := by rw [finrank_euclideanSpace_fin]
        rw [hfr]
        exact hB_comp.measure_lt_top (μ := Measure.hausdorffMeasure (Module.finrank ℝ (E n) : ℝ))
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hB_fin
    -- Open neighborhood of x inside f '' ball u (δ/2)
    have hopen_sub : IsOpen ((Subtype.val : U → E n) ⁻¹' Metric.ball u (δ / 2)) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    obtain ⟨W, hWopen, hW⟩ := hP.isEmbedding.isInducing.isOpen_iff.mp hopen_sub
    have hW_mem : ∀ v : U, f v.1 ∈ W ↔ v.1 ∈ Metric.ball u (δ / 2) := fun v => by
      have := Set.ext_iff.mp hW v
      exact this
    have hxW : x ∈ W := by
      have h0 : u ∈ Metric.ball u (δ / 2) := Metric.mem_ball_self (by linarith)
      have hmem : f u ∈ W := (hW_mem ⟨u, huU⟩).mpr h0
      rwa [hfu] at hmem
    refine ⟨V ∩ W, hP.isOpen_V.inter hWopen, ⟨hxV, hxW⟩, ?_⟩
    refine lt_of_le_of_lt (measure_mono ?_) hfin_fB
    rintro z ⟨hzM, hzV, hzW⟩
    have hz_img : z ∈ f '' U := by rw [hP.image_eq]; exact ⟨hzM, hzV⟩
    rcases hz_img with ⟨v, hvU, rfl⟩
    exact ⟨v, Metric.ball_subset_closedBall ((hW_mem ⟨v, hvU⟩).mp hzW), rfl⟩
  choose V hVopen hxV hVfin using fun x : ↥(M ∩ K) => hloc x.1 x.2
  obtain ⟨t, ht⟩ := hMK.elim_finite_subcover V hVopen (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  refine lt_of_le_of_lt (measure_mono (fun z hz => ?_)) (by
    refine lt_of_le_of_lt (measure_biUnion_finset_le t (fun x => M ∩ V x)) ?_
    exact ENNReal.sum_lt_top.mpr fun x _ => hVfin x)
  rcases Set.mem_iUnion₂.mp (ht hz) with ⟨x, hx, hzx⟩
  exact Set.mem_iUnion₂.mpr ⟨x, hx, hz.1, hzx⟩

/-- Canonical tangent space `T_x M` defined from an orthonormal patch at `x`. -/
noncomputable def tangentSpace {n : ℕ} (M : Set (E (n + 1))) (hMin : MinimalHypersurface n M)
    (x : E (n + 1)) : Submodule ℝ (E (n + 1)) :=
  by
    classical
    exact if hx : x ∈ M then
      LinearMap.range (fderiv ℝ (hMin x hx).choose 0).toLinearMap
    else ⊥

/-- Smooth transition map between two overlapping smooth immersions at `u₀` with `f u₀ = f₂ 0`. -/
lemma exists_smooth_transition {n : ℕ} {M : Set (E (n + 1))}
    {f : E n → E (n + 1)} {U : Set (E n)} {V : Set (E (n + 1))} (hP : IsGoodPatch M f U V)
    {f₂ : E n → E (n + 1)} {U₂ : Set (E n)}
    (hf₂0 : f₂ 0 ∈ M ∩ V) (hU₂ : IsOpen U₂) (h0U₂ : (0 : E n) ∈ U₂)
    (hf₂C : ContDiffOn ℝ ∞ f₂ U₂) (hf₂sub : f₂ '' U₂ ⊆ M)
    {u₀ : E n} (hu₀ : u₀ ∈ U) (hfu₀ : f u₀ = f₂ 0) :
    ∃ τ : E n → E n, τ 0 = u₀ ∧ ContDiffAt ℝ ∞ τ 0 ∧
      (∀ᶠ s in 𝓝 (0 : E n), τ s ∈ U ∧ f (τ s) = f₂ s) := by
  set L : E n →L[ℝ] E (n + 1) := fderiv ℝ f u₀
  have hL : Function.Injective L := hP.fderiv_inj u₀ hu₀
  let eL : E n ≃ₗ[ℝ] LinearMap.range L.toLinearMap := LinearEquiv.ofInjective L.toLinearMap hL
  let π : E (n + 1) →L[ℝ] E n :=
    eL.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (LinearMap.range L.toLinearMap).orthogonalProjectionOnto
  have hπL : π.comp L = ContinuousLinearMap.id ℝ (E n) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hmem : L v ∈ LinearMap.range L.toLinearMap := ⟨v, rfl⟩
    have hp : (LinearMap.range L.toLinearMap).orthogonalProjectionOnto (L v) = ⟨L v, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨L v, hmem⟩
    calc (π.comp L) v
        = eL.symm ((LinearMap.range L.toLinearMap).orthogonalProjectionOnto (L v)) := rfl
      _ = eL.symm ⟨L v, hmem⟩ := by rw [hp]
      _ = v := eL.symm_apply_apply v
  set φ : E n → E n := π ∘ f
  have hφC : ContDiffAt ℝ ∞ φ u₀ :=
    π.contDiff.contDiffAt.comp u₀ (hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds hu₀))
  have hφD : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ (E n)) : E n →L[ℝ] E n) u₀ := by
    have hfD : HasFDerivAt f L u₀ :=
      ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
    simpa [φ, hπL] using π.hasFDerivAt.comp u₀ hfD
  let eφ := hφC.toOpenPartialHomeomorph φ hφD (by simp)
  set τ : E n → E n := eφ.symm ∘ π ∘ f₂
  have hτ0 : τ 0 = u₀ := by
    change eφ.symm (π (f₂ 0)) = u₀
    rw [← hfu₀]
    exact eφ.left_inv (hφC.mem_toOpenPartialHomeomorph_source hφD (by simp))
  have hτC : ContDiffAt ℝ ∞ τ 0 := by
    have hinvC : ContDiffAt ℝ ∞ eφ.symm (φ u₀) :=
      hφC.to_localInverse hφD (by simp)
    have hf₂0C : ContDiffAt ℝ ∞ (π ∘ f₂) 0 :=
      π.contDiff.contDiffAt.comp 0 (hf₂C.contDiffAt (hU₂.mem_nhds h0U₂))
    have heq0 : (π ∘ f₂) 0 = φ u₀ := by simp [φ, hfu₀]
    exact (heq0 ▸ hinvC).comp 0 hf₂0C
  -- For s near 0, f₂ s ∈ M ∩ V = f '' U, and its unique preimage u satisfies u → u₀, hence u ∈ eφ.source
  have hev : ∀ᶠ s in 𝓝 (0 : E n), τ s ∈ U ∧ f (τ s) = f₂ s := by
    have hf₂cont : ContinuousAt f₂ 0 := hf₂C.continuousOn.continuousAt (hU₂.mem_nhds h0U₂)
    have hsU₂ : ∀ᶠ s in 𝓝 (0 : E n), s ∈ U₂ := hU₂.mem_nhds h0U₂
    have hsV : ∀ᶠ s in 𝓝 (0 : E n), f₂ s ∈ V :=
      hf₂cont.preimage_mem_nhds (hP.isOpen_V.mem_nhds hf₂0.2)
    have hsrc : eφ.source ∩ U ∈ 𝓝 u₀ :=
      Filter.inter_mem (eφ.open_source.mem_nhds (hφC.mem_toOpenPartialHomeomorph_source hφD (by simp)))
        (hP.isOpen_U.mem_nhds hu₀)
    have hopen_sub : IsOpen ((Subtype.val : U → E n) ⁻¹' (eφ.source ∩ U)) :=
      (eφ.open_source.inter hP.isOpen_U).preimage continuous_subtype_val
    obtain ⟨W, hWopen, hW⟩ := hP.isEmbedding.isInducing.isOpen_iff.mp hopen_sub
    have hf₂0W : f₂ 0 ∈ W := by
      have : (⟨u₀, hu₀⟩ : U) ∈ (Subtype.val : U → E n) ⁻¹' (eφ.source ∩ U) :=
        ⟨hφC.mem_toOpenPartialHomeomorph_source hφD (by simp), hu₀⟩
      rw [← hW] at this
      simpa [hfu₀] using this
    have hsW : ∀ᶠ s in 𝓝 (0 : E n), f₂ s ∈ W :=
      hf₂cont.preimage_mem_nhds (hWopen.mem_nhds hf₂0W)
    filter_upwards [hsU₂, hsV, hsW] with s hsU₂' hsV' hsW'
    have hmemMV : f₂ s ∈ M ∩ V := ⟨hf₂sub ⟨s, hsU₂', rfl⟩, hsV'⟩
    obtain ⟨u, huU, hfu⟩ := hP.image_eq ▸ hmemMV
    have husrc : u ∈ eφ.source := by
      have : (⟨u, huU⟩ : U) ∈ (Subtype.val : U → E n) ⁻¹' (eφ.source ∩ U) := by
        rw [← hW]; simpa [hfu] using hsW'
      exact this.1
    have hτs : τ s = u := by
      change eφ.symm (π (f₂ s)) = u
      rw [← hfu]
      exact eφ.left_inv husrc
    rw [hτs]
    exact ⟨huU, hfu⟩
  exact ⟨τ, hτ0, hτC, hev⟩

/-- The range of `fderiv ℝ f u` agrees with the canonical tangent space `tangentSpace M hMin (f u)`. -/
lemma range_fderiv_eq_tangentSpace {n : ℕ} {M : Set (E (n + 1))} (hMin : MinimalHypersurface n M)
    {f : E n → E (n + 1)} {U : Set (E n)} {V : Set (E (n + 1))} (hP : IsGoodPatch M f U V)
    {u : E n} (hu : u ∈ U) :
    LinearMap.range (fderiv ℝ f u).toLinearMap = tangentSpace M hMin (f u) := by
  classical
  have hxM : f u ∈ M := (hP.image_eq.subset ⟨u, hu, rfl⟩).1
  have hxV : f u ∈ V := (hP.image_eq.subset ⟨u, hu, rfl⟩).2
  unfold tangentSpace
  rw [dif_pos hxM]
  set f₂ := (hMin (f u) hxM).choose
  obtain ⟨⟨hf₂0, hIso₂, U₂, hU₂, h0U₂, hf₂C, _, hf₂sub, _⟩, _⟩ := (hMin (f u) hxM).choose_spec
  have h0_mem : f₂ 0 ∈ M ∩ V := by
    have : f₂ 0 = f u := hf₂0
    rw [this]; exact ⟨hxM, hxV⟩
  obtain ⟨τ, hτ0, hτC, hev⟩ :=
    exists_smooth_transition hP h0_mem hU₂ h0U₂ hf₂C hf₂sub hu hf₂0.symm
  have hcomp : f₂ =ᶠ[𝓝 (0 : E n)] f ∘ τ := hev.mono fun s hs => hs.2.symm
  have hchain : fderiv ℝ f₂ 0 = (fderiv ℝ f u).comp (fderiv ℝ τ 0) := by
    rw [hcomp.fderiv_eq]
    have hfD : HasFDerivAt f (fderiv ℝ f u) (τ 0) := by
      rw [hτ0]
      exact ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    have hτD : HasFDerivAt τ (fderiv ℝ τ 0) 0 :=
      (hτC.differentiableAt (by simp)).hasFDerivAt
    exact (hfD.comp 0 hτD).fderiv
  have hle : LinearMap.range (fderiv ℝ f₂ 0).toLinearMap ≤ LinearMap.range (fderiv ℝ f u).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨fderiv ℝ τ 0 v, by simpa [hchain]⟩
  have hinj₂ : Function.Injective (fderiv ℝ f₂ 0) := hIso₂.injective
  have hfr_eq : Module.finrank ℝ (LinearMap.range (fderiv ℝ f₂ 0).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f u).toLinearMap) := by
    rw [LinearMap.finrank_range_of_inj hinj₂, LinearMap.finrank_range_of_inj (hP.fderiv_inj u hu)]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr_eq).symm

/-- Pointwise vanishing of normal first variation on any good patch of a minimal hypersurface. -/
lemma tTrace_normal_eq_zero {n : ℕ} {M : Set (E (n + 1))} (hMin : MinimalHypersurface n M)
    {f : E n → E (n + 1)} {U : Set (E n)} {V : Set (E (n + 1))} (hP : IsGoodPatch M f U V)
    {Z_N : E n → E (n + 1)} (hZN : ContDiffOn ℝ ∞ Z_N U)
    (horth : ∀ u ∈ U, ∀ w : E n, ⟪Z_N u, fderiv ℝ f u w⟫_ℝ = 0)
    {u₀ : E n} (hu₀ : u₀ ∈ U) :
    tTrace (fderiv ℝ f u₀) (fderiv ℝ Z_N u₀) = 0 := by
  have hxM : f u₀ ∈ M := (hP.image_eq.subset ⟨u₀, hu₀, rfl⟩).1
  have hxV : f u₀ ∈ V := (hP.image_eq.subset ⟨u₀, hu₀, rfl⟩).2
  obtain ⟨f₂, ⟨hf₂0, hIso₂, U₂, hU₂, h0U₂, hf₂C, _, hf₂sub, _⟩, hmean⟩ := hMin (f u₀) hxM
  have h0_mem : f₂ 0 ∈ M ∩ V := by rw [hf₂0]; exact ⟨hxM, hxV⟩
  obtain ⟨τ, hτ0, hτC, hev⟩ :=
    exists_smooth_transition hP h0_mem hU₂ h0U₂ hf₂C hf₂sub hu₀ hf₂0.symm
  have hcomp : f₂ =ᶠ[𝓝 (0 : E n)] f ∘ τ := hev.mono fun s hs => hs.2.symm
  have hchain_f : fderiv ℝ f₂ 0 = (fderiv ℝ f u₀).comp (fderiv ℝ τ 0) := by
    rw [hcomp.fderiv_eq]
    have hfD : HasFDerivAt f (fderiv ℝ f u₀) (τ 0) := by
      rw [hτ0]
      exact ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
    exact (hfD.comp 0 (hτC.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hτ_inj : Function.Injective (fderiv ℝ τ 0) := by
    intro v w hvw
    apply hIso₂.injective
    rw [hchain_f]; simp [hvw]
  let A : E n ≃L[ℝ] E n := (LinearEquiv.ofBijective (fderiv ℝ τ 0).toLinearMap
    ⟨hτ_inj, LinearMap.injective_iff_surjective.mp hτ_inj⟩).toContinuousLinearEquiv
  have hA_eq : A.toContinuousLinearMap = fderiv ℝ τ 0 := by ext v; rfl
  set h : E n → E (n + 1) := Z_N ∘ τ
  have hhC : ContDiffAt ℝ ∞ h 0 :=
    (hτ0 ▸ hZN.contDiffAt (hP.isOpen_U.mem_nhds hu₀)).comp 0 hτC
  have hchain_h : fderiv ℝ h 0 = (fderiv ℝ Z_N u₀).comp A.toContinuousLinearMap := by
    rw [hA_eq]
    have hZND : HasFDerivAt Z_N (fderiv ℝ Z_N u₀) (τ 0) := by
      rw [hτ0]
      exact ((hZN.contDiffAt (hP.isOpen_U.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
    exact (hZND.comp 0 (hτC.differentiableAt (by simp)).hasFDerivAt).fderiv
  have htrace_eq : tTrace (fderiv ℝ f u₀) (fderiv ℝ Z_N u₀) =
      ∑ i : Fin n, ⟪fderiv ℝ f₂ 0 (EuclideanSpace.basisFun (Fin n) ℝ i),
        fderiv ℝ h 0 (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ := by
    rw [← tTrace_comp_equiv (fderiv ℝ f u₀) (fderiv ℝ Z_N u₀) A,
      ← hchain_h, show (fderiv ℝ f u₀).comp A.toContinuousLinearMap = fderiv ℝ f₂ 0 by rw [hA_eq, hchain_f]]
    exact tTrace_of_isometry hIso₂ (fderiv ℝ h 0)
  rw [htrace_eq]
  -- Differentiate ⟪h s, fderiv ℝ f₂ s e_i⟫ = 0 at s = 0 in direction e_i
  have hev_orth : ∀ i : Fin n, ∀ᶠ s in 𝓝 (0 : E n),
      ⟪h s, fderiv ℝ f₂ s (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ = 0 := by
    intro i
    have hτdiff : ∀ᶠ s in 𝓝 (0 : E n), DifferentiableAt ℝ τ s :=
      ((hτC.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).eventually (by simp)).mono
        fun s hs => hs.differentiableAt one_ne_zero
    filter_upwards [hev, hev.eventually_nhds, hτdiff] with s hs hnhds hτd
    have heq_s : fderiv ℝ f₂ s = (fderiv ℝ f (τ s)).comp (fderiv ℝ τ s) := by
      have hloc : f₂ =ᶠ[𝓝 s] f ∘ τ := hnhds.mono fun r hr => hr.2.symm
      rw [hloc.fderiv_eq]
      exact (((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds hs.1)).differentiableAt (by simp)).hasFDerivAt.comp s
        hτd.hasFDerivAt).fderiv
    rw [heq_s]
    exact horth (τ s) hs.1 (fderiv ℝ τ s (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hterm : ∀ i : Fin n,
      ⟪fderiv ℝ f₂ 0 (EuclideanSpace.basisFun (Fin n) ℝ i),
        fderiv ℝ h 0 (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ =
      -⟪h 0, fderiv ℝ (fderiv ℝ f₂) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)⟫_ℝ := by
    intro i
    set ei : E n := EuclideanSpace.basisFun (Fin n) ℝ i
    have hei : ei = EuclideanSpace.single i 1 := by
      ext j; simp [ei, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hD1 : HasFDerivAt h (fderiv ℝ h 0) 0 := (hhC.differentiableAt (by simp)).hasFDerivAt
    have hD2 : HasFDerivAt (fun s => fderiv ℝ f₂ s ei)
        ((ContinuousLinearMap.apply ℝ (E (n + 1)) ei).comp (fderiv ℝ (fderiv ℝ f₂) 0)) 0 := by
      have hf₂_c2 : ContDiffAt ℝ 2 f₂ 0 :=
        (hf₂C.contDiffAt (hU₂.mem_nhds h0U₂)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hf₂D : HasFDerivAt (fderiv ℝ f₂) (fderiv ℝ (fderiv ℝ f₂) 0) 0 :=
        ((hf₂_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ (E (n + 1)) ei).hasFDerivAt.comp 0 hf₂D
    have hinner := hD1.inner ℝ hD2
    have hzero : fderiv ℝ (fun s => ⟪h s, fderiv ℝ f₂ s ei⟫_ℝ) 0 = 0 := by
      have heq0 : (fun s => ⟪h s, fderiv ℝ f₂ s ei⟫_ℝ) =ᶠ[𝓝 (0 : E n)] (fun _ => (0 : ℝ)) := hev_orth i
      rw [heq0.fderiv_eq]; exact fderiv_const_apply 0
    have heval := congrArg (fun L : E n →L[ℝ] ℝ => L ei) hinner.fderiv
    rw [hzero] at heval
    have heval' : ⟪h 0, (fderiv ℝ (fderiv ℝ f₂) 0 ei) ei⟫_ℝ + ⟪fderiv ℝ f₂ 0 ei, fderiv ℝ h 0 ei⟫_ℝ = 0 := by
      have h1 : (0 : ℝ) = ⟪h 0, (fderiv ℝ (fderiv ℝ f₂) 0 ei) ei⟫_ℝ + ⟪fderiv ℝ h 0 ei, fderiv ℝ f₂ 0 ei⟫_ℝ := by
        simpa [ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply] using heval
      have hc : ⟪fderiv ℝ h 0 ei, fderiv ℝ f₂ 0 ei⟫_ℝ = ⟪fderiv ℝ f₂ 0 ei, fderiv ℝ h 0 ei⟫_ℝ :=
        real_inner_comm _ _
      linarith
    rw [hei] at heval' ⊢
    linarith
  simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero]
  apply hmean (h 0)
  intro w
  have hh0 : h 0 = Z_N u₀ := by simp [h, hτ0]
  rw [hh0, hchain_f]
  exact horth u₀ hu₀ (fderiv ℝ τ 0 w)

-- ===================== PART 3B: TANGENTIAL FIRST VARIATION =====================

/-- General Jacobi formula for `t ↦ (A t).toLinearMap.normDet` at `t = 0`. -/
lemma hasDerivAt_normDet {n : ℕ} {A : ℝ → E n →L[ℝ] E (n + 1)} {A' : E n →L[ℝ] E (n + 1)}
    (hA0 : Function.Injective (A 0)) (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun t : ℝ => (A t).toLinearMap.normDet)
      ((A 0).toLinearMap.normDet * tTrace (A 0) A') 0 := by
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  have hfr : Module.finrank ℝ (LinearMap.range (A 0).toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hA0, finrank_euclideanSpace_fin]
  let bv : OrthonormalBasis (Fin n) ℝ (LinearMap.range (A 0).toLinearMap) :=
    (stdOrthonormalBasis ℝ (LinearMap.range (A 0).toLinearMap)).reindex (finCongr hfr)
  let Q : E n →ₗᵢ[ℝ] E (n + 1) :=
    (LinearMap.range (A 0).toLinearMap).subtypeₗᵢ.comp (e0.equiv bv (Equiv.refl _)).toLinearIsometry
  let eL : E n ≃ₗ[ℝ] LinearMap.range (A 0).toLinearMap := LinearEquiv.ofInjective (A 0).toLinearMap hA0
  let S : E n ≃L[ℝ] E n := (eL.trans (e0.equiv bv (Equiv.refl _)).symm.toLinearEquiv).toContinuousLinearEquiv
  have hQS : ∀ x : E n, Q (S x) = A 0 x := by
    intro x
    change ((e0.equiv bv (Equiv.refl _)) ((e0.equiv bv (Equiv.refl _)).symm (eL x)) : E (n + 1)) = A 0 x
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  have hcomp_L : (A 0).comp S.symm.toContinuousLinearMap = Q.toContinuousLinearMap := by
    ext x; simp [← hQS]
  have hscale : ∀ t : ℝ, (A t).toLinearMap.normDet =
      ((A t).comp S.symm.toContinuousLinearMap).toLinearMap.normDet * S.toLinearMap.normDet := by
    intro t
    have h1 : (A t).toLinearMap =
        ((A t).comp S.symm.toContinuousLinearMap).toLinearMap.comp S.toLinearMap := by
      ext x; simp
    rw [h1, LinearMap.normDet_comp_of_finrank_eq _ _ rfl]
  have hS_nd : S.toLinearMap.normDet = (A 0).toLinearMap.normDet := by
    have h := hscale 0
    rw [hcomp_L] at h
    have hq1 : Q.toLinearMap.normDet = 1 := Q.normDet_eq_one
    change (A 0).toLinearMap.normDet = Q.toLinearMap.normDet * S.toLinearMap.normDet at h
    rw [hq1, one_mul] at h; exact h.symm
  let At : ℝ → E n →L[ℝ] E (n + 1) := fun t => (A t).comp S.symm.toContinuousLinearMap
  let B' : E n →L[ℝ] E (n + 1) := A'.comp S.symm.toContinuousLinearMap
  have hAt0 : At 0 = Q.toContinuousLinearMap := hcomp_L
  have hAt_d : ∀ v : E n, HasDerivAt (fun t => At t v) (B' v) 0 := fun v => by
    have h1 : HasDerivAt (fun t => A t (S.symm v)) (A' (S.symm v)) 0 :=
      (ContinuousLinearMap.apply ℝ (E (n + 1)) (S.symm v)).hasFDerivAt.comp_hasDerivAt 0 hA
    exact h1
  let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => gramMatrix (At t)
  let G' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ⟪Q (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), Q (e0 j)⟫_ℝ
  have hG0 : G 0 = 1 := by
    ext i j
    simp only [G, gramMatrix, Matrix.gram_apply, Matrix.one_apply, hAt0]
    change ⟪Q (e0 i), Q (e0 j)⟫_ℝ = _
    rw [Q.inner_map_map]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, e0.orthonormal.1 i, one_pow]
    · rw [if_neg hij, e0.orthonormal.2 hij]
  have hG_deriv : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0 := fun i j => by
    have h := (hAt_d (e0 i)).inner ℝ (hAt_d (e0 j))
    have hval : ⟪At 0 (e0 i), B' (e0 j)⟫_ℝ + ⟪B' (e0 i), At 0 (e0 j)⟫_ℝ = G' i j := by
      simp [G', hAt0]
    rw [hval] at h
    exact h
  have hdet := hasDerivAt_det_at_one G G' hG0 hG_deriv
  have hdet0 : (G 0).det = 1 := by rw [hG0, Matrix.det_one]
  have hsqrt := hdet.sqrt (by rw [hdet0]; norm_num)
  have htrace_eq : G'.trace = 2 * tTrace (A 0) A' := by
    have htc : tTrace Q.toContinuousLinearMap B' = tTrace (A 0) A' := by
      have h := tTrace_comp_equiv (A 0) A' S.symm
      rw [hcomp_L] at h; exact h
    rw [← htc]
    have hQiso : Isometry Q.toContinuousLinearMap := Q.isometry
    have ht0 := tTrace_of_isometry hQiso B'
    rw [ht0]
    simp only [Matrix.trace, Matrix.diag, G', Matrix.of_apply, Finset.sum_add_distrib, two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪B' (e0 i), Q (e0 i)⟫_ℝ = ⟪Q (e0 i), B' (e0 i)⟫_ℝ
    exact real_inner_comm _ _
  have heq : (fun t : ℝ => (A t).toLinearMap.normDet) =
      fun t => Real.sqrt (G t).det * (A 0).toLinearMap.normDet := by
    ext t; rw [hscale t, hS_nd, normDet_eq_sqrt_det_gram]; rfl
  rw [heq]
  have hmul := hsqrt.mul_const (A 0).toLinearMap.normDet
  have hval_eq : G'.trace / (2 * Real.sqrt (G 0).det) * (A 0).toLinearMap.normDet =
      (A 0).toLinearMap.normDet * tTrace (A 0) A' := by
    rw [hdet0, Real.sqrt_one, htrace_eq]; ring
  exact hmul.congr_deriv hval_eq

/-- Finset product of `ContDiffOn` functions is `ContDiffOn`. -/
lemma contDiffOn_finset_prod {ι α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {U : Set α} {s : Finset ι} {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, ContDiffOn ℝ n (g i) U) :
    ContDiffOn ℝ n (fun u => ∏ i ∈ s, g i u) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a t hat ih =>
    have h1 : (fun u => ∏ i ∈ insert a t, g i u) = fun u => g a u * ∏ i ∈ t, g i u := by
      ext u; exact Finset.prod_insert hat
    rw [h1]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Smoothness of `Matrix.inv` on invertible matrices (via Cramer's rule `det⁻¹ • adjugate`). -/
lemma contDiffOn_matrix_inv {n : ℕ} {U : Set (E n)}
    {G : E n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun u => G u i j) U)
    (hdet : ∀ u ∈ U, (G u).det ≠ 0) :
    ∀ i j, ContDiffOn ℝ ∞ (fun u => (G u)⁻¹ i j) U := by
  have hdetC : ContDiffOn ℝ ∞ (fun u => (G u).det) U := by
    have heq : (fun u => (G u).det) =
        fun u => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n, G u (σ k) k := by
      ext u; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_finset_prod fun k _ => hG (σ k) k)
  have hadjC : ∀ i j, ContDiffOn ℝ ∞ (fun u => (G u).adjugate i j) U := fun i j => by
    have heq : (fun u => (G u).adjugate i j) =
        fun u => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin n, ((G u).updateRow j (Pi.single i 1)) (σ k) k := by
      ext u; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_finset_prod fun k _ => ?_)
    by_cases hjk : σ k = j
    · have hupd : (fun u => ((G u).updateRow j (Pi.single i 1)) (σ k) k) =
          fun _ => (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
        ext u; rw [hjk, Matrix.updateRow_self]
      rw [hupd]; exact contDiffOn_const
    · have hupd : (fun u => ((G u).updateRow j (Pi.single i 1)) (σ k) k) = fun u => G u (σ k) k := by
        ext u; rw [Matrix.updateRow_ne hjk]
      rw [hupd]; exact hG (σ k) k
  intro i j
  have heq : (fun u => (G u)⁻¹ i j) = fun u => (G u).det⁻¹ * (G u).adjugate i j := by
    ext u; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
  rw [heq]
  exact (hdetC.inv hdet).mul (hadjC i j)

set_option maxHeartbeats 800000 in
/-- Tangential first variation vanishes on a good patch for any smooth `W` compactly supported in `U`. -/
lemma integral_tangential_first_variation_eq_zero {n : ℕ} {M : Set (E (n + 1))}
    {f : E n → E (n + 1)} {U : Set (E n)} {V : Set (E (n + 1))} (hP : IsGoodPatch M f U V)
    {W : E n → E n} (hW : ContDiff ℝ ∞ W) (hWcomp : HasCompactSupport W) (hWsub : tsupport W ⊆ U) :
    ∫ u in U, jac f u *
      tTrace (fderiv ℝ f u) (fderiv ℝ (fun v => fderiv ℝ f v (W v)) u)
        ∂Measure.hausdorffMeasure (n : ℝ) = 0 := by
  obtain ⟨cH, hcHpos, hcHeq⟩ := exists_pos_hausdorffMeasure_eq_smul_volume n
  suffices hvol : ∫ u in U, jac f u *
      tTrace (fderiv ℝ f u) (fderiv ℝ (fun v => fderiv ℝ f v (W v)) u) ∂volume = 0 by
    rw [hcHeq, Measure.restrict_smul, integral_smul_measure, hvol, smul_zero]
  obtain ⟨Ω, hΩopen, htsΩ, hΩcl_sub, hKcomp⟩ :=
    exists_open_between_and_isCompact_closure hWcomp hP.isOpen_U hWsub
  set K : Set (E n) := closure Ω
  have hKsub : K ⊆ U := hΩcl_sub
  have hKm : MeasurableSet K := isClosed_closure.measurableSet
  -- Outside K, W and fderiv W vanish
  have hWzero : ∀ u ∉ tsupport W, W u = 0 := fun u hu => image_eq_zero_of_notMem_tsupport hu
  have hDWzero : ∀ u ∉ tsupport W, fderiv ℝ W u = 0 := by
    intro u hu
    have hev : W =ᶠ[𝓝 u] 0 := by
      filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hu] with v hv
      exact hWzero v hv
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  have hW_out_K : ∀ u ∉ K, W u = 0 := fun u hu => hWzero u (fun h => hu (subset_closure (htsΩ h)))
  have hDW_out_K : ∀ u ∉ K, fderiv ℝ W u = 0 := fun u hu => hDWzero u (fun h => hu (subset_closure (htsΩ h)))
  -- Uniform bound on ‖fderiv W u‖ globally
  have hDW_cont : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by simp)
  obtain ⟨CW, hCW⟩ := hWcomp.exists_bound_of_continuousOn hDW_cont.continuousOn
  set MW : ℝ := max CW 0 + 1
  have hMW_pos : 0 < MW := by positivity
  have hDW_le : ∀ u : E n, ‖fderiv ℝ W u‖ ≤ MW := by
    intro u
    by_cases hu : u ∈ tsupport W
    · exact (hCW u hu).trans (by linarith [le_max_left CW 0])
    · rw [hDWzero u hu, norm_zero]; exact hMW_pos.le
  set δ : ℝ := (2 * MW)⁻¹
  have hδ_pos : 0 < δ := by positivity
  set ψ : ℝ → E n → E n := fun t u => u + t • W u
  have hψ_diff : ∀ t : ℝ, ContDiff ℝ ∞ (ψ t) := fun t => contDiff_id.add (hW.const_smul t)
  have hψ_fderiv : ∀ (t : ℝ) (u : E n), fderiv ℝ (ψ t) u = ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W u := by
    intro t u
    exact ((hasFDerivAt_id u).add ((hW.differentiable (by simp) u).hasFDerivAt.const_smul t)).fderiv
  have hψ_lip : ∀ t : ℝ, |t| ≤ δ → ∀ u v : E n, ‖t • W u - t • W v‖ ≤ (1 / 2) * ‖u - v‖ := by
    intro t ht u v
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => t • W x) (f' := fun x => t • fderiv ℝ W x) (s := Set.univ) (C := 1 / 2)
      (fun x _ => ((hW.differentiable (by simp) x).hasFDerivAt.const_smul t).hasFDerivWithinAt)
      (fun x _ => by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖fderiv ℝ W x‖ ≤ δ * MW := mul_le_mul ht (hDW_le x) (norm_nonneg _) hδ_pos.le
          _ = 1 / 2 := by simp [δ]; field_simp)
      convex_univ (Set.mem_univ v) (Set.mem_univ u)
    simpa [norm_sub_rev] using hmvt
  have hψ_inj : ∀ t : ℝ, |t| ≤ δ → Function.Injective (ψ t) := by
    intro t ht u v huv
    have h1 : u - v = -(t • W u - t • W v) := by
      change u + t • W u = v + t • W v at huv
      have hsub : (u + t • W u) - (v + t • W v) = 0 := sub_eq_zero.mpr huv
      have hrearr : (u - v) + (t • W u - t • W v) = 0 := by
        calc (u - v) + (t • W u - t • W v) = (u + t • W u) - (v + t • W v) := by abel
          _ = 0 := hsub
      exact eq_neg_of_add_eq_zero_left hrearr
    have h2 : ‖u - v‖ ≤ (1 / 2) * ‖u - v‖ := by
      calc ‖u - v‖ = ‖t • W u - t • W v‖ := by rw [h1, norm_neg]
        _ ≤ (1 / 2) * ‖u - v‖ := hψ_lip t ht u v
    have h0 : ‖u - v‖ = 0 := by linarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hψ_surj : ∀ t : ℝ, |t| ≤ δ → Function.Surjective (ψ t) := by
    intro t ht y
    let T : E n → E n := fun v => y - t • W v
    have hcontr : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, fun u v => ?_⟩
      simp only [edist_dist, dist_eq_norm, T, sub_sub_sub_cancel_left]
      calc ENNReal.ofReal ‖t • W v - t • W u‖
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖v - u‖) := ENNReal.ofReal_le_ofReal (hψ_lip t ht v u)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * ‖u - v‖) := by rw [norm_sub_rev]
        _ = ((1 / 2 : NNReal) : ℝ≥0∞) * ENNReal.ofReal ‖u - v‖ := by
            rw [ENNReal.ofReal_mul (by norm_num)]
            congr 1; exact ENNReal.ofReal_coe_nnreal (p := (1 / 2 : NNReal))
    obtain ⟨v, hv, _, _⟩ := hcontr.exists_fixedPoint 0 (by simp)
    refine ⟨v, ?_⟩
    have hvy : y - t • W v = v := hv
    change v + t • W v = y
    exact (eq_sub_iff_add_eq.mp hvy.symm)
  have hψ_img_K : ∀ t : ℝ, |t| ≤ δ → ψ t '' K = K := by
    intro t ht
    ext y; constructor
    · rintro ⟨u, huK, rfl⟩
      by_contra hyK
      have hfix : ψ t u = u := by
        have hy_fix : ψ t (ψ t u) = ψ t u := by simp [ψ, hW_out_K (ψ t u) hyK]
        exact hψ_inj t ht hy_fix
      exact hyK (by rwa [hfix])
    · intro hyK
      obtain ⟨u, rfl⟩ := hψ_surj t ht y
      refine ⟨u, ?_, rfl⟩
      by_contra huK
      exact huK (by
        have hfix : ψ t u = u := by simp [ψ, hW_out_K u huK]
        exact hfix ▸ hyK)
  have hψ_det_pos : ∀ t : ℝ, |t| ≤ δ → ∀ u : E n, 0 < (fderiv ℝ (ψ t) u).toLinearMap.det := by
    intro t ht u
    have hcont : ContinuousOn (fun s : ℝ => (fderiv ℝ (ψ s) u).toLinearMap.det) (Set.Icc (-δ) δ) := by
      let e0 := EuclideanSpace.basisFun (Fin n) ℝ
      have heq : (fun s : ℝ => (fderiv ℝ (ψ s) u).toLinearMap.det) =
          fun s => (LinearMap.toMatrix e0.toBasis e0.toBasis (fderiv ℝ (ψ s) u).toLinearMap).det :=
        funext fun s => (LinearMap.det_toMatrix e0.toBasis _).symm
      rw [heq]
      refine (Continuous.matrix_det (continuous_matrix fun i j => ?_)).continuousOn
      have hval : (fun s : ℝ => LinearMap.toMatrix e0.toBasis e0.toBasis (fderiv ℝ (ψ s) u).toLinearMap i j) =
          fun s => (1 : Matrix (Fin n) (Fin n) ℝ) i j +
            s * LinearMap.toMatrix e0.toBasis e0.toBasis (fderiv ℝ W u).toLinearMap i j := by
        ext s
        simp only [LinearMap.toMatrix_apply, hψ_fderiv]
        change e0.repr (e0 j + s • fderiv ℝ W u (e0 j)) i =
          (1 : Matrix (Fin n) (Fin n) ℝ) i j + s * e0.repr (fderiv ℝ W u (e0 j)) i
        rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        congr 1
        by_cases hij : i = j
        · subst hij; simp [e0.repr_self, Matrix.one_apply]
        · simp [hij, e0.repr_self, Matrix.one_apply]
      rw [hval]; fun_prop
    have hne : ∀ s ∈ Set.Icc (-δ) δ, (fderiv ℝ (ψ s) u).toLinearMap.det ≠ 0 := by
      intro s hs h0
      have hker : (fderiv ℝ (ψ s) u).toLinearMap.ker ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective (fderiv ℝ (ψ s) u).toLinearMap := LinearMap.ker_eq_bot.mp hbot
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        let eqv := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
        have hmul : eqv.toLinearMap.det * eqv.symm.toLinearMap.det = 1 := by
          rw [← LinearMap.det_comp]
          have : eqv.toLinearMap.comp eqv.symm.toLinearMap = LinearMap.id := by ext x; simp
          rw [this, LinearMap.det_id]
        change (fderiv ℝ (ψ s) u).toLinearMap.det * _ = 1 at hmul
        rw [h0, zero_mul] at hmul; norm_num at hmul
      obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hv0 : v + s • fderiv ℝ W u v = 0 := by
        have := hvker; change fderiv ℝ (ψ s) u v = 0 at this; simpa [hψ_fderiv] using this
      have hnorm : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
        have hveq : ‖v‖ = ‖s • fderiv ℝ W u v‖ :=
          (congrArg norm (eq_neg_of_add_eq_zero_left hv0)).trans (norm_neg _)
        have hsle : |s| ≤ δ := abs_le.mpr hs
        have hmul_le : |s| * ‖fderiv ℝ W u‖ ≤ δ * MW :=
          mul_le_mul hsle (hDW_le u) (norm_nonneg _) hδ_pos.le
        have hhalf : δ * MW = 1 / 2 := by
          dsimp [δ]; field_simp [hMW_pos.ne']
        calc ‖v‖ = ‖s • fderiv ℝ W u v‖ := hveq
          _ = |s| * ‖fderiv ℝ W u v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |s| * (‖fderiv ℝ W u‖ * ‖v‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = (|s| * ‖fderiv ℝ W u‖) * ‖v‖ := by ring
          _ ≤ (δ * MW) * ‖v‖ := mul_le_mul_of_nonneg_right hmul_le (norm_nonneg v)
          _ = (1 / 2) * ‖v‖ := by rw [hhalf]
      have : ‖v‖ = 0 := by linarith [norm_nonneg v]
      exact hvne (norm_eq_zero.mp this)
    by_contra hle; push_neg at hle
    have hlt : (fderiv ℝ (ψ t) u).toLinearMap.det < 0 := lt_of_le_of_ne hle (hne t (abs_le.mp ht))
    have h0pos : 0 < (fderiv ℝ (ψ 0) u).toLinearMap.det := by
      have : (fderiv ℝ (ψ 0) u).toLinearMap = LinearMap.id := by ext x; simp [hψ_fderiv]
      rw [this, LinearMap.det_id]; norm_num
    have hmem0 : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have hmemt : t ∈ Set.Icc (-δ) δ := abs_le.mp ht
    have hivt : (0 : ℝ) ∈ (fun s => (fderiv ℝ (ψ s) u).toLinearMap.det) '' Set.Icc (-δ) δ :=
      (isPreconnected_Icc.intermediate_value hmemt hmem0 hcont) ⟨hlt.le, h0pos.le⟩
    rcases hivt with ⟨s, hs, hs0⟩
    exact hne s hs hs0
  -- Area functional is constant on [-δ, δ]
  set F : ℝ → E n → ℝ := fun t u => jac (f ∘ ψ t) u
  have hF_const : ∀ t : ℝ, |t| ≤ δ → ∫ u in K, F t u ∂volume = ∫ u in K, jac f u ∂volume := by
    intro t ht
    have hfac : ∀ u ∈ K, F t u = |(fderiv ℝ (ψ t) u).toLinearMap.det| * jac f (ψ t u) := by
      intro u huK
      have hfD : HasFDerivAt f (fderiv ℝ f (ψ t u)) (ψ t u) := by
        have hψK : ψ t u ∈ K := (hψ_img_K t ht).subset ⟨u, huK, rfl⟩
        exact ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds (hKsub hψK))).differentiableAt (by simp)).hasFDerivAt
      have hψD : HasFDerivAt (ψ t) (fderiv ℝ (ψ t) u) u :=
        ((hψ_diff t).differentiable (by simp) u).hasFDerivAt
      have hcomp := (hfD.comp u hψD).fderiv
      change (fderiv ℝ (f ∘ ψ t) u).toLinearMap.normDet = _
      rw [hcomp]
      change ((fderiv ℝ f (ψ t u)).toLinearMap.comp (fderiv ℝ (ψ t) u).toLinearMap).normDet = _
      rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_abs_det, mul_comm]
      rfl
    calc ∫ u in K, F t u ∂volume
        = ∫ u in K, |(fderiv ℝ (ψ t) u).toLinearMap.det| • jac f (ψ t u) ∂volume := by
            refine setIntegral_congr_fun hKm fun u hu => by simp [hfac u hu, smul_eq_mul]
      _ = ∫ v in ψ t '' K, jac f v ∂volume := by
            refine (integral_image_eq_integral_abs_det_fderiv_smul volume hKm
              (fun u _ => ((hψ_diff t).differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt)
              (hψ_inj t ht).injOn (jac f)).symm
      _ = ∫ v in K, jac f v ∂volume := by rw [hψ_img_K t ht]
  -- Now restrict integral to K (since outside K, W = 0 and DW = 0)
  have hzero_out : ∫ u in U, jac f u *
      tTrace (fderiv ℝ f u) (fderiv ℝ (fun v => fderiv ℝ f v (W v)) u) ∂volume =
      ∫ u in K, jac f u *
      tTrace (fderiv ℝ f u) (fderiv ℝ (fun v => fderiv ℝ f v (W v)) u) ∂volume := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hP.isOpen_U.measurableSet.nullMeasurableSet hKsub ?_
    refine Eventually.of_forall fun u ⟨huU, huK⟩ => ?_
    have hev0 : (fun v => fderiv ℝ f v (W v)) =ᶠ[𝓝 u] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds huK] with v hv
      simp [hW_out_K v hv]
    have hD0 : fderiv ℝ (fun v => fderiv ℝ f v (W v)) u = 0 := by
      rw [hev0.fderiv_eq]; exact fderiv_const_apply 0
    simp [hD0, tTrace, crossGram, Matrix.trace, Matrix.mul_apply]
  rw [hzero_out]
  -- Differentiate ∫ u in K, F t u ∂volume at t = 0 via dominated convergence!
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  have hF_expr : ∀ t ∈ Set.Icc (-δ) δ, ∀ u ∈ K,
      F t u = (fderiv ℝ (ψ t) u).toLinearMap.det * jac f (ψ t u) := by
    intro t ht u huK
    have hψK : ψ t u ∈ K := (hψ_img_K t (abs_le.mpr ht)).subset ⟨u, huK, rfl⟩
    have hfD : HasFDerivAt f (fderiv ℝ f (ψ t u)) (ψ t u) :=
      ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds (hKsub hψK))).differentiableAt (by simp)).hasFDerivAt
    have hψD : HasFDerivAt (ψ t) (fderiv ℝ (ψ t) u) u :=
      ((hψ_diff t).differentiable (by simp) u).hasFDerivAt
    change (fderiv ℝ (f ∘ ψ t) u).toLinearMap.normDet = _
    rw [(hfD.comp u hψD).fderiv]
    change ((fderiv ℝ f (ψ t u)).toLinearMap.comp (fderiv ℝ (ψ t) u).toLinearMap).normDet = _
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_abs_det,
      abs_of_pos (hψ_det_pos t (abs_le.mpr ht) u), mul_comm]
    rfl
  -- Joint C^0 formula for F and F' on closedBall 0 (δ/2) ×ˢ K (where ψ t u ∈ K ⊆ U)
  have hψ_inj_d : ∀ t : ℝ, |t| ≤ δ → ∀ u : E n, Function.Injective (fderiv ℝ (ψ t) u) := by
    intro t ht u v w hvw
    have h0 : (v - w) + t • fderiv ℝ W u (v - w) = 0 := by
      have : fderiv ℝ (ψ t) u (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      simpa [hψ_fderiv] using this
    have hnorm : ‖v - w‖ ≤ (1 / 2) * ‖v - w‖ := by
      have hveq : ‖v - w‖ = ‖t • fderiv ℝ W u (v - w)‖ :=
        (congrArg norm (eq_neg_of_add_eq_zero_left h0)).trans (norm_neg _)
      have hmul_le : |t| * ‖fderiv ℝ W u‖ ≤ δ * MW :=
        mul_le_mul ht (hDW_le u) (norm_nonneg _) hδ_pos.le
      have hhalf : δ * MW = 1 / 2 := by
        dsimp [δ]; field_simp [hMW_pos.ne']
      calc ‖v - w‖ = ‖t • fderiv ℝ W u (v - w)‖ := hveq
        _ = |t| * ‖fderiv ℝ W u (v - w)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (‖fderiv ℝ W u‖ * ‖v - w‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = (|t| * ‖fderiv ℝ W u‖) * ‖v - w‖ := by ring
        _ ≤ (δ * MW) * ‖v - w‖ := mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
        _ = (1 / 2) * ‖v - w‖ := by rw [hhalf]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v - w)]))
  let A : ℝ → E n → (E n →L[ℝ] E (n + 1)) := fun t u => (fderiv ℝ f (ψ t u)).comp (fderiv ℝ (ψ t) u)
  let A' : ℝ → E n → (E n →L[ℝ] E (n + 1)) := fun t u =>
    (fderiv ℝ (fderiv ℝ f) (ψ t u) (W u)).comp (fderiv ℝ (ψ t) u) +
    (fderiv ℝ f (ψ t u)).comp (fderiv ℝ W u)
  let F' : ℝ → E n → ℝ := fun t u => (A t u).toLinearMap.normDet * tTrace (A t u) (A' t u)
  have hF_eq_A : ∀ t : ℝ, |t| ≤ δ → ∀ u ∈ K, F t u = (A t u).toLinearMap.normDet := by
    intro t ht u huK
    have hψK : ψ t u ∈ K := (hψ_img_K t ht).subset ⟨u, huK, rfl⟩
    have hfD : HasFDerivAt f (fderiv ℝ f (ψ t u)) (ψ t u) :=
      ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds (hKsub hψK))).differentiableAt (by simp)).hasFDerivAt
    have hψD : HasFDerivAt (ψ t) (fderiv ℝ (ψ t) u) u :=
      ((hψ_diff t).differentiable (by simp) u).hasFDerivAt
    change (fderiv ℝ (f ∘ ψ t) u).toLinearMap.normDet = _
    rw [(hfD.comp u hψD).fderiv]
  have hF_deriv : ∀ t ∈ Metric.ball (0 : ℝ) (δ / 2), ∀ u ∈ K,
      HasDerivAt (fun s => F s u) (F' t u) t := by
    intro t ht u huK
    have ht_lt : |t| < δ / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have ht_le : |t| ≤ δ := by linarith
    have hψK : ψ t u ∈ K := (hψ_img_K t ht_le).subset ⟨u, huK, rfl⟩
    have hA_inj : Function.Injective (A t u) :=
      (hP.fderiv_inj (ψ t u) (hKsub hψK)).comp (hψ_inj_d t ht_le u)
    have hf_c2 : ContDiffAt ℝ 2 f (ψ t u) :=
      (hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds (hKsub hψK))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hf2D : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (ψ t u)) (ψ t u) :=
      ((hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (ψ (t + s) u))
        (fderiv ℝ (fderiv ℝ f) (ψ t u) (W u)) 0 := by
      have hψs : HasDerivAt (fun s : ℝ => ψ (t + s) u) (W u) 0 := by
        have heq : (fun s : ℝ => ψ (t + s) u) = fun s => ψ t u + s • W u := by
          ext s; simp [ψ, add_smul, add_assoc]
        rw [heq]
        have hd := (hasDerivAt_const (0 : ℝ) (ψ t u)).add ((hasDerivAt_id (0 : ℝ)).smul_const (W u))
        exact hd.congr_deriv (by simp)
      have hf2D' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (ψ t u)) (ψ (t + 0) u) := by
        simpa using hf2D
      exact hf2D'.comp_hasDerivAt 0 hψs
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ (ψ (t + s)) u) (fderiv ℝ W u) 0 := by
      have heq : (fun s : ℝ => fderiv ℝ (ψ (t + s)) u) =
          fun s => fderiv ℝ (ψ t) u + s • fderiv ℝ W u := by
        ext s v; simp [hψ_fderiv, add_smul, add_assoc]
      rw [heq]
      have hd := (hasDerivAt_const (0 : ℝ) (fderiv ℝ (ψ t) u)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ W u))
      exact hd.congr_deriv (by simp)
    have hA_d : HasDerivAt (fun s : ℝ => A (t + s) u) (A' t u) 0 := by
      have hclm := h1.clm_comp h2
      refine hclm.congr_deriv ?_
      dsimp only [A']
      rw [add_zero]
    have hnd := hasDerivAt_normDet (A := fun s => A (t + s) u) (by simpa using hA_inj) hA_d
    have hshift : HasDerivAt (fun s : ℝ => (A s u).toLinearMap.normDet) (F' t u) t := by
      have hsub : HasDerivAt (fun s : ℝ => s - t) (1 : ℝ) t := (hasDerivAt_id t).sub_const t
      have hcomp := hnd.comp_of_eq t hsub (sub_self t).symm
      have hfun : ((fun s => (A (t + s) u).toLinearMap.normDet) ∘ fun s => s - t) =
          fun s => (A s u).toLinearMap.normDet := by ext s; simp
      rw [hfun] at hcomp
      exact hcomp.congr_deriv (by simp [F'])
    have hF_ev : (fun s => F s u) =ᶠ[𝓝 t] fun s => (A s u).toLinearMap.normDet := by
      have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
      filter_upwards [Metric.isOpen_ball.mem_nhds ht_mem] with s hs
      exact hF_eq_A s (by simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le) u huK
    exact hshift.congr_of_eventuallyEq hF_ev
  -- Uniform bound on ‖F' t u‖ on compact closedBall 0 (δ/2) ×ˢ K
  have hcomp_prod : IsCompact (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
    (isCompact_closedBall 0 (δ / 2)).prod hKcomp
  have hA_cont : ContinuousOn (fun p : ℝ × E n => A p.1 p.2) (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
    have hψ_cont : Continuous (fun p : ℝ × E n => ψ p.1 p.2) :=
      continuous_snd.add (continuous_fst.smul (hW.continuous.comp continuous_snd))
    have hmaps : Set.MapsTo (fun p : ℝ × E n => ψ p.1 p.2) (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) U := by
      rintro ⟨t, u⟩ ⟨ht, huK⟩
      have ht_le : |t| ≤ δ := by
        have := Metric.mem_closedBall.mp ht; simp [Real.dist_eq] at this; linarith
      exact hKsub ((hψ_img_K t ht_le).subset ⟨u, huK, rfl⟩)
    have hf1 : ContinuousOn (fun p : ℝ × E n => fderiv ℝ f (ψ p.1 p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
      (hP.contDiffOn.continuousOn_fderiv_of_isOpen hP.isOpen_U (by simp)).comp hψ_cont.continuousOn hmaps
    have hψ1 : Continuous (fun p : ℝ × E n => fderiv ℝ (ψ p.1) p.2) := by
      have : (fun p : ℝ × E n => fderiv ℝ (ψ p.1) p.2) =
          fun p => ContinuousLinearMap.id ℝ (E n) + p.1 • fderiv ℝ W p.2 := funext fun p => hψ_fderiv p.1 p.2
      rw [this]
      exact continuous_const.add (continuous_fst.smul (hDW_cont.comp continuous_snd))
    exact hf1.clm_comp hψ1.continuousOn
  have hA'_cont : ContinuousOn (fun p : ℝ × E n => A' p.1 p.2) (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
    have hψ_cont : Continuous (fun p : ℝ × E n => ψ p.1 p.2) :=
      continuous_snd.add (continuous_fst.smul (hW.continuous.comp continuous_snd))
    have hmaps : Set.MapsTo (fun p : ℝ × E n => ψ p.1 p.2) (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) U := by
      rintro ⟨t, u⟩ ⟨ht, huK⟩
      have ht_le : |t| ≤ δ := by
        have := Metric.mem_closedBall.mp ht; simp [Real.dist_eq] at this; linarith
      exact hKsub ((hψ_img_K t ht_le).subset ⟨u, huK, rfl⟩)
    have hf1 : ContinuousOn (fun p : ℝ × E n => fderiv ℝ f (ψ p.1 p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
      (hP.contDiffOn.continuousOn_fderiv_of_isOpen hP.isOpen_U (by simp)).comp hψ_cont.continuousOn hmaps
    have hf2 : ContinuousOn (fun p : ℝ × E n => fderiv ℝ (fderiv ℝ f) (ψ p.1 p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
      have hf_c2 : ContDiffOn ℝ 2 f U := hP.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
      have hf1_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
        hf_c2.fderiv_of_isOpen hP.isOpen_U (by norm_num)
      have hf2_on : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
        hf1_c1.continuousOn_fderiv_of_isOpen hP.isOpen_U (by norm_num)
      exact hf2_on.comp hψ_cont.continuousOn hmaps
    have hψ1 : Continuous (fun p : ℝ × E n => fderiv ℝ (ψ p.1) p.2) := by
      have : (fun p : ℝ × E n => fderiv ℝ (ψ p.1) p.2) =
          fun p => ContinuousLinearMap.id ℝ (E n) + p.1 • fderiv ℝ W p.2 := funext fun p => hψ_fderiv p.1 p.2
      rw [this]; exact continuous_const.add (continuous_fst.smul (hDW_cont.comp continuous_snd))
    have h1 : ContinuousOn (fun p : ℝ × E n => fderiv ℝ (fderiv ℝ f) (ψ p.1 p.2) (W p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
      hf2.clm_apply (hW.continuous.comp continuous_snd).continuousOn
    have ht1 : ContinuousOn (fun p : ℝ × E n => (fderiv ℝ (fderiv ℝ f) (ψ p.1 p.2) (W p.2)).comp (fderiv ℝ (ψ p.1) p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
      h1.clm_comp hψ1.continuousOn
    have ht2 : ContinuousOn (fun p : ℝ × E n => (fderiv ℝ f (ψ p.1 p.2)).comp (fderiv ℝ W p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
      hf1.clm_comp (hDW_cont.comp continuous_snd).continuousOn
    exact ht1.add ht2
  have hF'_cont : ContinuousOn (fun p : ℝ × E n => F' p.1 p.2) (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
    have hnd := continuous_normDet.comp_continuousOn hA_cont
    have hG_cont : ∀ i j, ContinuousOn (fun p : ℝ × E n => gramMatrix (A p.1 p.2) i j)
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := fun i j =>
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 i)).continuous.comp_continuousOn hA_cont).inner
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 j)).continuous.comp_continuousOn hA_cont)
    have hC_cont : ∀ i j, ContinuousOn (fun p : ℝ × E n => crossGram (A p.1 p.2) (A' p.1 p.2) i j)
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := fun i j =>
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 i)).continuous.comp_continuousOn hA_cont).inner
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 j)).continuous.comp_continuousOn hA'_cont)
    have hdet_cont : ContinuousOn (fun p : ℝ × E n => (gramMatrix (A p.1 p.2)).det)
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
      have heq : (fun p : ℝ × E n => (gramMatrix (A p.1 p.2)).det) =
          fun p => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin n, gramMatrix (A p.1 p.2) (σ k) k := by
        ext p; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine continuousOn_finset_sum _ fun σ _ => continuousOn_const.mul ?_
      exact continuousOn_finset_prod _ fun k _ => hG_cont (σ k) k
    have hdet_ne : ∀ p ∈ Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K, (gramMatrix (A p.1 p.2)).det ≠ 0 := by
      rintro ⟨t, u⟩ ⟨ht, huK⟩
      have ht_le : |t| ≤ δ := by
        have := Metric.mem_closedBall.mp ht; simp [Real.dist_eq] at this; linarith
      have hψK : ψ t u ∈ K := (hψ_img_K t ht_le).subset ⟨u, huK, rfl⟩
      have hinj : Function.Injective (A t u) :=
        (hP.fderiv_inj (ψ t u) (hKsub hψK)).comp (hψ_inj_d t ht_le u)
      exact (det_gram_pos hinj).ne'
    have hGinv_cont : ∀ i j, ContinuousOn (fun p : ℝ × E n => (gramMatrix (A p.1 p.2))⁻¹ i j)
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := fun i j => by
      have hadj : ContinuousOn (fun p : ℝ × E n => (gramMatrix (A p.1 p.2)).adjugate i j)
          (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
        have heq : (fun p : ℝ × E n => (gramMatrix (A p.1 p.2)).adjugate i j) =
            fun p => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
              ∏ k : Fin n, ((gramMatrix (A p.1 p.2)).updateRow j (Pi.single i 1)) (σ k) k := by
          ext p; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        refine continuousOn_finset_sum _ fun σ _ => continuousOn_const.mul ?_
        refine continuousOn_finset_prod _ fun k _ => ?_
        by_cases hjk : σ k = j
        · have hupd : (fun p : ℝ × E n => ((gramMatrix (A p.1 p.2)).updateRow j (Pi.single i 1)) (σ k) k) =
              fun _ => (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
            ext p; rw [hjk, Matrix.updateRow_self]
          rw [hupd]; exact continuousOn_const
        · have hupd : (fun p : ℝ × E n => ((gramMatrix (A p.1 p.2)).updateRow j (Pi.single i 1)) (σ k) k) =
              fun p => gramMatrix (A p.1 p.2) (σ k) k := by
            ext p; rw [Matrix.updateRow_ne hjk]
          rw [hupd]; exact hG_cont (σ k) k
      have heq : (fun p : ℝ × E n => (gramMatrix (A p.1 p.2))⁻¹ i j) =
          fun p => (gramMatrix (A p.1 p.2)).det⁻¹ * (gramMatrix (A p.1 p.2)).adjugate i j := by
        ext p; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
      rw [heq]
      exact (hdet_cont.inv₀ hdet_ne).mul hadj
    have htr_cont : ContinuousOn (fun p : ℝ × E n => tTrace (A p.1 p.2) (A' p.1 p.2))
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) := by
      have heq : (fun p : ℝ × E n => tTrace (A p.1 p.2) (A' p.1 p.2)) =
          fun p => ∑ i : Fin n, ∑ j : Fin n,
            (gramMatrix (A p.1 p.2))⁻¹ i j * crossGram (A p.1 p.2) (A' p.1 p.2) j i := by
        ext p; simp [tTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [heq]
      exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
        (hGinv_cont i j).mul (hC_cont j i)
    exact hnd.mul htr_cont
  obtain ⟨B₀, hB₀⟩ := hcomp_prod.exists_bound_of_continuousOn hF'_cont
  have hK_fin : volume K < ⊤ := hKcomp.measure_lt_top
  have hI_deriv : HasDerivAt (fun t : ℝ => ∫ u in K, F t u ∂volume) (∫ u in K, F' 0 u ∂volume) 0 := by
    have hmem_ball : Metric.ball (0 : ℝ) (δ / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by positivity)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
      (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) (δ / 2)) (bound := fun _ => B₀)
      hmem_ball ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hmem_ball] with t ht
      have ht_le : |t| ≤ δ := by
        have := Metric.mem_ball.mp ht; simp [Real.dist_eq] at this; linarith
      have hcont : ContinuousOn (fun u => F t u) K := by
        have h1 : ContinuousOn (fun u => (A t u).toLinearMap.normDet) K := by
          have hA_t : ContinuousOn (fun u => A t u) K :=
            hA_cont.comp (f := fun u : E n => (t, u)) (continuous_const.prodMk continuous_id).continuousOn
              fun u hu => ⟨by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le, hu⟩
          exact continuous_normDet.comp_continuousOn hA_t
        exact h1.congr fun u hu => hF_eq_A t ht_le u hu
      exact hcont.aestronglyMeasurable hKm
    · have hcont0 : ContinuousOn (jac f) K :=
        (continuousOn_jac hP.isOpen_U (hP.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))).mono hKsub
      have hF0 : F 0 = jac f := by
        ext u
        change jac (f ∘ fun v => v + (0 : ℝ) • W v) u = jac f u
        rw [show (fun v => v + (0 : ℝ) • W v) = id by ext v; simp]; rfl
      show IntegrableOn (F 0) K volume
      rw [hF0]; exact hcont0.integrableOn_compact hKcomp
    · have hcont' : ContinuousOn (F' 0) K := by
        have hmap : Set.MapsTo (fun u : E n => ((0 : ℝ), u)) K (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K) :=
          fun u hu => ⟨Metric.mem_closedBall_self (by positivity), hu⟩
        have h0 : ContinuousOn (fun u : E n => (fun p : ℝ × E n => F' p.1 p.2) (0, u)) K :=
          hF'_cont.comp (f := fun u : E n => ((0 : ℝ), u))
            (continuous_const.prodMk continuous_id).continuousOn hmap
        exact h0
      exact hcont'.aestronglyMeasurable hKm
    · refine ae_restrict_of_forall_mem hKm fun u huK t ht => ?_
      have hp : (t, u) ∈ Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ K :=
        ⟨Metric.ball_subset_closedBall ht, huK⟩
      exact hB₀ (t, u) hp
    · exact integrableOn_const (hs := hK_fin.ne)
    · refine ae_restrict_of_forall_mem hKm fun u huK t ht => hF_deriv t ht u huK
  have hI_zero : HasDerivAt (fun t : ℝ => ∫ u in K, F t u ∂volume) 0 0 := by
    have hev : (fun t : ℝ => ∫ u in K, F t u ∂volume) =ᶠ[𝓝 (0 : ℝ)] fun _ => ∫ u in K, jac f u ∂volume := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      exact hF_const t (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le)
    exact (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
  have hI_eq0 : ∫ u in K, F' 0 u ∂volume = 0 := hI_deriv.unique hI_zero
  -- Match F' 0 u with jac f u * tTrace (Df u) (D(v ↦ Df v (W v)) u)
  refine (setIntegral_congr_fun hKm fun u huK => ?_).symm.trans hI_eq0
  have hA0 : A 0 u = fderiv ℝ f u := by
    ext w; simp [A, ψ, hψ_fderiv]
  have hA'0 : A' 0 u = fderiv ℝ (fun v => fderiv ℝ f v (W v)) u := by
    have hf_c2 : ContDiffAt ℝ 2 f u :=
      (hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds (hKsub huK))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hf2D : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) u) u :=
      ((hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hWD : HasFDerivAt W (fderiv ℝ W u) u := (hW.differentiable (by simp) u).hasFDerivAt
    have heval := hf2D.clm_apply hWD
    have hsymm : IsSymmSndFDerivAt ℝ f u := hf_c2.isSymmSndFDerivAt (by simp)
    rw [heval.fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [A', ψ, hψ_fderiv, zero_smul, add_zero, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smul_apply, map_zero, ContinuousLinearMap.zero_apply]
    rw [hsymm.eq (W u) w]; exact add_comm _ _
  simp [F', hA0, hA'0, jac]

-- ===================== PART 3C: LOCAL FIRST VARIATION =====================

/-- Continuity of `tangentDiv (T_x M) (fderiv Z x)` on a single good patch `f '' U = M ∩ V`. -/
lemma continuousOn_tangentDiv_patch {n : ℕ} {M : Set (E (n + 1))}
    (hMin : MinimalHypersurface n M)
    {f : E n → E (n + 1)} {U : Set (E n)} {V : Set (E (n + 1))} (hP : IsGoodPatch M f U V)
    {Z : E (n + 1) → E (n + 1)} (hZ : ContDiff ℝ ∞ Z) :
    ContinuousOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)) (f '' U) := by
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  have hcontU : ContinuousOn (fun u => tTrace (fderiv ℝ f u) ((fderiv ℝ Z (f u)).comp (fderiv ℝ f u))) U := by
    have hDf : ContinuousOn (fderiv ℝ f) U := hP.contDiffOn.continuousOn_fderiv_of_isOpen hP.isOpen_U (by simp)
    have hG_c : ∀ i j, ContDiffOn ℝ ∞ (fun u => gramMatrix (fderiv ℝ f u) i j) U := fun i j =>
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 i)).contDiff.comp_contDiffOn
        (hP.contDiffOn.fderiv_of_isOpen hP.isOpen_U (by simp))).inner ℝ
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 j)).contDiff.comp_contDiffOn
        (hP.contDiffOn.fderiv_of_isOpen hP.isOpen_U (by simp)))
    have hGinv_c := contDiffOn_matrix_inv hG_c (fun u hu => (det_gram_pos (hP.fderiv_inj u hu)).ne')
    have hDZ_c : ContinuousOn (fun u => (fderiv ℝ Z (f u)).comp (fderiv ℝ f u)) U :=
      ((hZ.continuous_fderiv (by simp)).comp_continuousOn hP.contDiffOn.continuousOn).clm_comp hDf
    have heq : (fun u => tTrace (fderiv ℝ f u) ((fderiv ℝ Z (f u)).comp (fderiv ℝ f u))) =
        fun u => ∑ i : Fin n, ∑ j : Fin n, (gramMatrix (fderiv ℝ f u))⁻¹ i j *
          ⟪fderiv ℝ f u (e0 j), (fderiv ℝ Z (f u)) (fderiv ℝ f u (e0 i))⟫_ℝ := by
      ext u; simp [tTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, crossGram, e0, EuclideanSpace.basisFun_apply]
    rw [heq]
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => (hGinv_c i j).continuousOn.mul ?_
    exact (((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 j)).continuous.comp_continuousOn hDf)).inner
      (((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 i)).continuous.comp_continuousOn hDZ_c))
  have hcomp_eq : ∀ u : U,
      tangentDiv (tangentSpace M hMin (f u.1)) (fderiv ℝ Z (f u.1)) =
      tTrace (fderiv ℝ f u.1) ((fderiv ℝ Z (f u.1)).comp (fderiv ℝ f u.1)) := fun u => by
    rw [← range_fderiv_eq_tangentSpace hMin hP u.2, tTrace_eq_tangentDiv (hP.fderiv_inj u.1 u.2)]
  rw [continuousOn_iff_continuous_domRestrict]
  let hhomeo := hP.isEmbedding.toHomeomorph
  have hrng : Set.range (U.domRestrict f) = f '' U := Set.range_domRestrict f U
  have h1 : Continuous (fun u : U => tTrace (fderiv ℝ f u.1) ((fderiv ℝ Z (f u.1)).comp (fderiv ℝ f u.1))) :=
    continuousOn_iff_continuous_domRestrict.mp hcontU
  have h2 : (f '' U).domRestrict (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)) =
      fun x : ↥(f '' U) =>
        (fun u : U => tTrace (fderiv ℝ f u.1) ((fderiv ℝ Z (f u.1)).comp (fderiv ℝ f u.1)))
          (hhomeo.symm ⟨x.1, hrng.symm ▸ x.2⟩) := by
    ext ⟨x, hx⟩
    have heq : f (hhomeo.symm ⟨x, hrng.symm ▸ hx⟩).1 = x := by
      have h : (hhomeo (hhomeo.symm ⟨x, hrng.symm ▸ hx⟩)).1 = x :=
        congrArg Subtype.val (hhomeo.apply_symm_apply ⟨x, hrng.symm ▸ hx⟩)
      exact h
    change tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x) =
      tTrace (fderiv ℝ f (hhomeo.symm ⟨x, hrng.symm ▸ hx⟩).1)
        ((fderiv ℝ Z (f (hhomeo.symm ⟨x, hrng.symm ▸ hx⟩).1)).comp
          (fderiv ℝ f (hhomeo.symm ⟨x, hrng.symm ▸ hx⟩).1))
    rw [← hcomp_eq (hhomeo.symm ⟨x, hrng.symm ▸ hx⟩), heq]
  rw [h2]
  exact h1.comp (hhomeo.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))

/-- Integrability of `tangentDiv (T_x M) (fderiv Z x)` on `M` for smooth compactly supported `Z`. -/
lemma integrableOn_tangentDiv_of_compactSupport {n : ℕ} {M : Set (E (n + 1))}
    (hClosed : IsClosed M) (hMin : MinimalHypersurface n M)
    {Z : E (n + 1) → E (n + 1)} (hZ : ContDiff ℝ ∞ Z) (hZcomp : HasCompactSupport Z) :
    IntegrableOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x))
      M (Measure.hausdorffMeasure (n : ℝ)) := by
  set K : Set (E (n + 1)) := M ∩ tsupport Z
  have hKcomp : IsCompact K := hZcomp.inter_left hClosed
  have hKfin : Measure.hausdorffMeasure (n : ℝ) K < ⊤ :=
    hausdorffMeasure_inter_compact_lt_top hClosed hMin hZcomp
  have hcontK : ContinuousOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)) K := by
    intro x hxK
    obtain ⟨f, U, V, hxV, hP⟩ := exists_goodPatch hMin hxK.1
    have hcp := continuousOn_tangentDiv_patch hMin hP hZ
    have hsub : K ∩ V ⊆ f '' U := fun y hy => by
      have h : y ∈ M ∩ V := ⟨hy.1.1, hy.2⟩
      rwa [← hP.image_eq] at h
    have hcwa : ContinuousWithinAt (fun y => tangentDiv (tangentSpace M hMin y) (fderiv ℝ Z y))
        (K ∩ V) x := (hcp.mono hsub).continuousWithinAt ⟨hxK, hxV⟩
    exact hcwa.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin K (hP.isOpen_V.mem_nhds hxV))
  have hintK : IntegrableOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x))
      K (Measure.hausdorffMeasure (n : ℝ)) := by
    obtain ⟨B, hB⟩ := hKcomp.exists_bound_of_continuousOn hcontK
    exact Integrable.mono' (integrableOn_const (hs := hKfin.ne) (C := B))
      (hcontK.aestronglyMeasurable hKcomp.isClosed.measurableSet)
      (ae_restrict_of_forall_mem hKcomp.isClosed.measurableSet fun x hx => hB x hx)
  have hzero : ∀ x ∈ M \ K, tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x) = 0 := by
    rintro x ⟨hxM, hxK⟩
    have hnot : x ∉ tsupport Z := fun h => hxK ⟨hxM, h⟩
    have hDZ0 : fderiv ℝ Z x = 0 := by
      have hev : Z =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport Z).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    simp [hDZ0, tangentDiv]
  have hsplit : M = K ∪ (M \ K) := (union_diff_cancel inter_subset_left).symm
  have hint_diff : IntegrableOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x))
      (M \ K) (Measure.hausdorffMeasure (n : ℝ)) :=
    (integrableOn_zero (μ := Measure.hausdorffMeasure (n : ℝ)) (s := M \ K)).congr_fun
      (fun x hx => (hzero x hx).symm)
      (hClosed.measurableSet.diff hKcomp.isClosed.measurableSet)
  have hunion_int := hintK.union hint_diff
  rwa [← hsplit] at hunion_int

/-- Local first variation vanishes for any `C^∞` vector field `Z` with compact `M ∩ tsupport Z ⊆ M ∩ V`. -/
lemma local_first_variation_eq_zero {n : ℕ} {M : Set (E (n + 1))}
    (hClosed : IsClosed M) (hMin : MinimalHypersurface n M)
    {f : E n → E (n + 1)} {U : Set (E n)} {V : Set (E (n + 1))} (hP : IsGoodPatch M f U V)
    {Z : E (n + 1) → E (n + 1)} (hZ : ContDiff ℝ ∞ Z) (hZcomp : HasCompactSupport Z)
    (hZsub : M ∩ tsupport Z ⊆ M ∩ V) :
    ∫ x in M, tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)
      ∂Measure.hausdorffMeasure (n : ℝ) = 0 := by
  classical
  let e0 := EuclideanSpace.basisFun (Fin n) ℝ
  -- Restrict integral from M to M ∩ V = f '' U
  have hMV_meas : MeasurableSet (M ∩ V) := hClosed.measurableSet.inter hP.isOpen_V.measurableSet
  have hres : ∫ x in M, tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)
        ∂Measure.hausdorffMeasure (n : ℝ) =
      ∫ x in f '' U, tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)
        ∂Measure.hausdorffMeasure (n : ℝ) := by
    rw [hP.image_eq]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hClosed.measurableSet.nullMeasurableSet inter_subset_left ?_
    refine Eventually.of_forall fun x ⟨hxM, hxMV⟩ => ?_
    have hnot : x ∉ tsupport Z := fun h => hxMV (hZsub ⟨hxM, h⟩)
    have hDZ0 : fderiv ℝ Z x = 0 := by
      have hev : Z =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport Z).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    simp [hDZ0, tangentDiv]
  rw [hres]
  -- Pull back to U via area formula
  have hcont_div : ContinuousOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Z x)) (f '' U) :=
    continuousOn_tangentDiv_patch hMin hP hZ
  rw [setIntegral_image_eq_setIntegral_jac hP.isOpen_U (hP.contDiffOn.of_le (by simp)) hP.isEmbedding
    (hP.image_eq ▸ hMV_meas) hP.fderiv_inj hcont_div]
  -- Define smooth tangential vector field W on E n (0 outside U)
  set G : E n → Matrix (Fin n) (Fin n) ℝ := fun u => gramMatrix (fderiv ℝ f u)
  set W : E n → E n := fun u =>
    if u ∈ U then
      ∑ i : Fin n, (∑ j : Fin n, (G u)⁻¹ i j * ⟪Z (f u), fderiv ℝ f u (e0 j)⟫_ℝ) • e0 i
    else 0
  have hK_pre : IsCompact (U ∩ f ⁻¹' tsupport Z) := by
    have hMK_comp : IsCompact (M ∩ tsupport Z) := hZcomp.inter_left hClosed
    have hrng : Set.range (U.domRestrict f) = f '' U := Set.range_domRestrict f U
    have hsub : M ∩ tsupport Z ⊆ Set.range (U.domRestrict f) := hrng.symm ▸ (hP.image_eq ▸ hZsub)
    have hpre_eq : (Subtype.val : U → E n) '' ((U.domRestrict f) ⁻¹' tsupport Z) = U ∩ f ⁻¹' tsupport Z := by
      ext u; constructor
      · rintro ⟨⟨v, hv⟩, hvs, rfl⟩; exact ⟨hv, hvs⟩
      · rintro ⟨hu, hus⟩; exact ⟨⟨u, hu⟩, hus, rfl⟩
    rw [← hpre_eq]
    have hpre_comp : IsCompact ((U.domRestrict f) ⁻¹' tsupport Z) := by
      let hhomeo := hP.isEmbedding.toHomeomorph
      have heq : (U.domRestrict f) ⁻¹' tsupport Z =
          hhomeo.symm '' ((Subtype.val : Set.range (U.domRestrict f) → E (n + 1)) ⁻¹' (M ∩ tsupport Z)) := by
        ext u; constructor
        · intro hu
          have hmem : ((hhomeo u : Set.range (U.domRestrict f)) : E (n + 1)) ∈ M := by
            change f u.1 ∈ M
            exact (hP.image_eq.subset ⟨u.1, u.2, rfl⟩).1
          refine ⟨hhomeo u, ⟨hmem, by change f u.1 ∈ tsupport Z; exact hu⟩, hhomeo.symm_apply_apply u⟩
        · rintro ⟨⟨x, hx⟩, ⟨_, hxt⟩, rfl⟩
          have h : f (hhomeo.symm ⟨x, hx⟩).1 = x :=
            congrArg Subtype.val (hhomeo.apply_symm_apply ⟨x, hx⟩)
          change f (hhomeo.symm ⟨x, hx⟩).1 ∈ tsupport Z
          rw [h]; exact hxt
      rw [heq]
      refine IsCompact.image ?_ hhomeo.symm.continuous
      refine (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr ?_
      have himg : Subtype.val '' ((Subtype.val : Set.range (U.domRestrict f) → E (n + 1)) ⁻¹' (M ∩ tsupport Z)) =
          M ∩ tsupport Z := by
        rw [Set.image_preimage_eq_iff, Subtype.range_coe]
        exact hsub
      rw [himg]; exact hMK_comp
    exact hpre_comp.image continuous_subtype_val
  have hW_supp : Function.support W ⊆ U ∩ f ⁻¹' tsupport Z := by
    intro u hu
    by_contra hnot
    apply hu
    by_cases huU : u ∈ U
    · have hfnot : f u ∉ tsupport Z := fun h => hnot ⟨huU, h⟩
      simp [W, huU, image_eq_zero_of_notMem_tsupport hfnot]
    · simp [W, huU]
  have hW_tsupp : tsupport W ⊆ U ∩ f ⁻¹' tsupport Z :=
    closure_minimal hW_supp hK_pre.isClosed
  have hW_comp : HasCompactSupport W := hK_pre.of_isClosed_subset isClosed_closure hW_tsupp
  have hW_subU : tsupport W ⊆ U := hW_tsupp.trans inter_subset_left
  have hW_smooth : ContDiff ℝ ∞ W := by
    have hG_c : ∀ i j, ContDiffOn ℝ ∞ (fun u => G u i j) U := fun i j =>
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 i)).contDiff.comp_contDiffOn
        (hP.contDiffOn.fderiv_of_isOpen hP.isOpen_U (by simp))).inner ℝ
      ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 j)).contDiff.comp_contDiffOn
        (hP.contDiffOn.fderiv_of_isOpen hP.isOpen_U (by simp)))
    have hGinv_c := contDiffOn_matrix_inv hG_c (fun u hu => (det_gram_pos (hP.fderiv_inj u hu)).ne')
    have hW_on : ContDiffOn ℝ ∞ W U := by
      have hbody : ContDiffOn ℝ ∞
          (fun u => ∑ i : Fin n, (∑ j : Fin n, (G u)⁻¹ i j * ⟪Z (f u), fderiv ℝ f u (e0 j)⟫_ℝ) • e0 i) U := by
        refine ContDiffOn.sum fun i _ => ?_
        have hcoeff : ContDiffOn ℝ ∞ (fun u => ∑ j : Fin n, (G u)⁻¹ i j * ⟪Z (f u), fderiv ℝ f u (e0 j)⟫_ℝ) U := by
          refine ContDiffOn.sum fun j _ => ?_
          exact (hGinv_c i j).mul
            ((hZ.contDiffOn.comp hP.contDiffOn (Set.mapsTo_univ _ _)).inner ℝ
              ((ContinuousLinearMap.apply ℝ (E (n + 1)) (e0 j)).contDiff.comp_contDiffOn
                (hP.contDiffOn.fderiv_of_isOpen hP.isOpen_U (by simp))))
        exact hcoeff.smul contDiffOn_const
      exact hbody.congr fun u hu => by simp [W, hu]
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases huU : u ∈ U
    · exact hW_on.contDiffAt (hP.isOpen_U.mem_nhds huU)
    · have hnot : u ∉ tsupport W := fun h => huU (hW_subU h)
      have hev : W =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hnot] with v hv
        exact image_eq_zero_of_notMem_tsupport hv
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Split Z(f u) = Z_T u + Z_N u
  set Z_T : E n → E (n + 1) := fun u => fderiv ℝ f u (W u)
  set Z_N : E n → E (n + 1) := fun u => Z (f u) - Z_T u
  have hZT_smooth : ContDiffOn ℝ ∞ Z_T U :=
    (hP.contDiffOn.fderiv_of_isOpen hP.isOpen_U (by simp)).clm_apply hW_smooth.contDiffOn
  have hZN_smooth : ContDiffOn ℝ ∞ Z_N U :=
    (hZ.contDiffOn.comp hP.contDiffOn (Set.mapsTo_univ _ _)).sub hZT_smooth
  have hZN_orth : ∀ u ∈ U, ∀ w : E n, ⟪Z_N u, fderiv ℝ f u w⟫_ℝ = 0 := by
    intro u hu w
    have hbasis : ∀ k : Fin n, ⟪Z_N u, fderiv ℝ f u (e0 k)⟫_ℝ = 0 := by
      intro k
      have hG_inv : (G u) * (G u)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_gram_pos (hP.fderiv_inj u hu)).ne')
      have hZT_dot : ⟪Z_T u, fderiv ℝ f u (e0 k)⟫_ℝ = ⟪Z (f u), fderiv ℝ f u (e0 k)⟫_ℝ := by
        simp only [Z_T, W, hu, ↓reduceIte, map_sum, map_smul, sum_inner, real_inner_smul_left]
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        have : ∀ j : Fin n, ∑ i : Fin n, (G u)⁻¹ i j * (⟪Z (f u), fderiv ℝ f u (e0 j)⟫_ℝ *
              ⟪fderiv ℝ f u (e0 i), fderiv ℝ f u (e0 k)⟫_ℝ) =
            ⟪Z (f u), fderiv ℝ f u (e0 j)⟫_ℝ * (if k = j then (1 : ℝ) else 0) := by
          intro j
          have hsym : ∀ i : Fin n, ⟪fderiv ℝ f u (e0 i), fderiv ℝ f u (e0 k)⟫_ℝ = G u k i :=
            fun i => real_inner_comm _ _
          simp_rw [hsym]
          trans ⟪Z (f u), fderiv ℝ f u (e0 j)⟫_ℝ * (∑ i : Fin n, G u k i * (G u)⁻¹ i j)
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          · congr 1
            have := congrFun (congrFun hG_inv k) j
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp_rw [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
        simp
      simp [Z_N, inner_sub_left, hZT_dot]
    rw [show w = ∑ k : Fin n, e0.repr w k • e0 k from (e0.sum_repr w).symm, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, real_inner_smul_right, hbasis k, mul_zero]
  have hpoint : ∀ u ∈ U,
      jac f u * tangentDiv (tangentSpace M hMin (f u)) (fderiv ℝ Z (f u)) =
      jac f u * tTrace (fderiv ℝ f u) (fderiv ℝ Z_T u) := by
    intro u hu
    rw [← range_fderiv_eq_tangentSpace hMin hP hu, ← tTrace_eq_tangentDiv (hP.fderiv_inj u hu)]
    have hDsum : (fderiv ℝ Z (f u)).comp (fderiv ℝ f u) = fderiv ℝ Z_T u + fderiv ℝ Z_N u := by
      have hfD : HasFDerivAt f (fderiv ℝ f u) u :=
        ((hP.contDiffOn.contDiffAt (hP.isOpen_U.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      have hZ_comp : HasFDerivAt (fun v => Z (f v)) ((fderiv ℝ Z (f u)).comp (fderiv ℝ f u)) u :=
        ((hZ.differentiable (by simp) (f u)).hasFDerivAt).comp u hfD
      have hZT_D : HasFDerivAt Z_T (fderiv ℝ Z_T u) u :=
        ((hZT_smooth.contDiffAt (hP.isOpen_U.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      have hZN_D : HasFDerivAt Z_N (fderiv ℝ Z_N u) u :=
        ((hZN_smooth.contDiffAt (hP.isOpen_U.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      have hadd := (hZT_D.add hZN_D).fderiv
      have heq : Z_T + Z_N = fun v => Z (f v) := by ext v; simp [Z_N]
      rw [heq, hZ_comp.fderiv] at hadd
      exact hadd
    rw [hDsum, tTrace_add, tTrace_normal_eq_zero hMin hP hZN_smooth hZN_orth hu, add_zero]
  have hswap : ∫ u in U, tangentDiv (tangentSpace M hMin (f u)) (fderiv ℝ Z (f u)) * jac f u
        ∂Measure.hausdorffMeasure (n : ℝ) =
      ∫ u in U, jac f u * tTrace (fderiv ℝ f u) (fderiv ℝ Z_T u)
        ∂Measure.hausdorffMeasure (n : ℝ) := by
    refine setIntegral_congr_fun hP.isOpen_U.measurableSet fun u hu => ?_
    rw [mul_comm, hpoint u hu]
  rw [hswap]
  exact integral_tangential_first_variation_eq_zero hP hW_smooth hW_comp hW_subU

-- ===================== PART 4: GLOBAL FIRST VARIATION =====================

/-- Global first variation vanishes for any smooth compactly supported ambient vector field `Y`. -/
lemma global_first_variation_eq_zero {n : ℕ} {M : Set (E (n + 1))}
    (hClosed : IsClosed M) (hMin : MinimalHypersurface n M)
    {Y : E (n + 1) → E (n + 1)} (hY : ContDiff ℝ ∞ Y) (hYcomp : HasCompactSupport Y) :
    ∫ x in M, tangentDiv (tangentSpace M hMin x) (fderiv ℝ Y x)
      ∂Measure.hausdorffMeasure (n : ℝ) = 0 := by
  classical
  set K : Set (E (n + 1)) := M ∩ tsupport Y
  have hKcomp : IsCompact K := hYcomp.inter_left hClosed
  by_cases hKempty : K = ∅
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hxM => ?_
    have hnot : x ∉ tsupport Y := fun h => by
      have : x ∈ K := ⟨hxM, h⟩; rw [hKempty] at this; exact this
    have hDY0 : fderiv ℝ Y x = 0 := by
      have hev : Y =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    simp [hDY0, tangentDiv]
  -- Cover K by finitely many good patches V_i
  choose f U V hxV hP using fun x : ↥K => exists_goodPatch hMin x.2.1
  obtain ⟨t, ht⟩ := hKcomp.elim_finite_subcover V (fun x => (hP x).isOpen_V)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  set W_open : Set (E (n + 1)) := ⋃ x ∈ t, V x
  have hW_open : IsOpen W_open := isOpen_biUnion fun x _ => (hP x).isOpen_V
  -- Slightly larger open Ω with K ⊆ Ω ⊆ closure Ω ⊆ W_open and closure Ω compact
  obtain ⟨Ω, hΩopen, hKΩ, hΩcl_sub, hK'comp⟩ :=
    exists_open_between_and_isCompact_closure hKcomp hW_open ht
  set K' : Set (E (n + 1)) := closure Ω
  obtain ⟨ρ, hρsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := modelWithCornersSelf ℝ (E (n + 1))) (s := K') hK'comp.isClosed
    (U := fun x : ↥t => V x.1) (ho := fun x => (hP x.1).isOpen_V)
    (hU := fun z hz => by
      rcases Set.mem_iUnion₂.mp (hΩcl_sub hz) with ⟨x, hx, hzx⟩
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩)
  have hpiece : ∀ i : ↥t,
      ∫ x in M, tangentDiv (tangentSpace M hMin x) (fderiv ℝ (fun y => ρ i y • Y y) x)
        ∂Measure.hausdorffMeasure (n : ℝ) = 0 := fun i => by
    have hρY_smooth : ContDiff ℝ ∞ (fun y => ρ i y • Y y) :=
      ((ρ i).contMDiff.contDiff).smul hY
    have hρY_tsupp : tsupport (fun y => ρ i y • Y y) ⊆ tsupport (ρ i) ∩ tsupport Y := by
      refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).inter (isClosed_tsupport _))
      have hne : ρ i y • Y y ≠ 0 := hy
      exact ⟨subset_tsupport _ (fun h => hne (by simp [h])),
             subset_tsupport _ (fun h => hne (by simp [h]))⟩
    have hρY_comp : HasCompactSupport (fun y => ρ i y • Y y) :=
      hYcomp.of_isClosed_subset isClosed_closure (hρY_tsupp.trans inter_subset_right)
    have hρY_sub : M ∩ tsupport (fun y => ρ i y • Y y) ⊆ M ∩ V i.1 := by
      rintro z ⟨hzM, hzt⟩
      exact ⟨hzM, hρsub i (hρY_tsupp hzt).1⟩
    exact local_first_variation_eq_zero hClosed hMin (hP i.1) hρY_smooth hρY_comp hρY_sub
  -- On M, fderiv Y x = ∑ i : ↥t, fderiv (ρ i • Y) x
  have hsum_eq : ∀ x ∈ M,
      fderiv ℝ Y x = ∑ i : ↥t, fderiv ℝ (fun y => ρ i y • Y y) x := by
    intro x hxM
    by_cases hxK : x ∈ K
    · have hloc_sum : Y =ᶠ[𝓝 x] fun y => ∑ i : ↥t, ρ i y • Y y := by
        filter_upwards [hΩopen.mem_nhds (hKΩ hxK)] with y hyΩ
        have h1 : ∑ i : ↥t, ρ i y = 1 := by
          have := ρ.sum_eq_one (subset_closure hyΩ)
          simpa [finsum_eq_sum_of_fintype] using this
        rw [← Finset.sum_smul, h1, one_smul]
      rw [hloc_sum.fderiv_eq]
      exact (HasFDerivAt.fun_sum fun i _ =>
        (((ρ i).contMDiff.contDiff.smul hY).differentiable (by simp) x).hasFDerivAt).fderiv
    · have hnotY : x ∉ tsupport Y := fun h => hxK ⟨hxM, h⟩
      have hU0 : (tsupport Y)ᶜ ∈ 𝓝 x := (isClosed_tsupport Y).isOpen_compl.mem_nhds hnotY
      have hY0 : fderiv ℝ Y x = 0 := by
        have hev : Y =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hU0 fun y hy => image_eq_zero_of_notMem_tsupport hy
        rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      rw [hY0]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hev : (fun y => ρ i y • Y y) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem hU0 fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  have hlin : ∀ x ∈ M,
      tangentDiv (tangentSpace M hMin x) (fderiv ℝ Y x) =
      ∑ i : ↥t, tangentDiv (tangentSpace M hMin x) (fderiv ℝ (fun y => ρ i y • Y y) x) := by
    intro x hxM
    rw [hsum_eq x hxM]
    let V := tangentSpace M hMin x
    have hcomp : ((V.orthogonalProjectionOnto.toLinearMap.comp
          (∑ i : ↥t, fderiv ℝ (fun y => ρ i y • Y y) x).toLinearMap).comp V.subtype) =
        ∑ i : ↥t, ((V.orthogonalProjectionOnto.toLinearMap.comp
          (fderiv ℝ (fun y => ρ i y • Y y) x).toLinearMap).comp V.subtype) := by
      ext v; simp [Finset.sum_apply]
    change LinearMap.trace ℝ V _ = ∑ i : ↥t, LinearMap.trace ℝ V _
    rw [hcomp, map_sum]
  have hint_i : ∀ i : ↥t, IntegrableOn
      (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ (fun y => ρ i y • Y y) x))
      M (Measure.hausdorffMeasure (n : ℝ)) := by
    intro i
    have hρY_smooth : ContDiff ℝ ∞ (fun y => ρ i y • Y y) :=
      ((ρ i).contMDiff.contDiff).smul hY
    have hρY_tsupp : tsupport (fun y => ρ i y • Y y) ⊆ tsupport Y := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
      exact subset_tsupport _ (fun h => hy (by simp [h]))
    have hρY_comp : HasCompactSupport (fun y => ρ i y • Y y) :=
      hYcomp.of_isClosed_subset isClosed_closure hρY_tsupp
    exact integrableOn_tangentDiv_of_compactSupport hClosed hMin hρY_smooth hρY_comp
  rw [setIntegral_congr_fun hClosed.measurableSet hlin, integral_finset_sum Finset.univ (fun i _ => hint_i i)]
  exact Finset.sum_eq_zero fun i _ => hpiece i

-- ===================== PART 5: RADIAL MONOTONICITY & MAIN =====================

/-- Smooth nonincreasing cutoff: `1` on `(-∞, 1 - ε]`, `0` on `[1, ∞)`. -/
noncomputable def radCutoff (ε t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - (1 - ε)) / ε)

lemma radCutoff_contDiff (ε : ℝ) : ContDiff ℝ ∞ (radCutoff ε) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ε))

lemma radCutoff_nonneg (ε t : ℝ) : 0 ≤ radCutoff ε t := by
  unfold radCutoff; linarith [Real.smoothTransition.le_one ((t - (1 - ε)) / ε)]

lemma radCutoff_le_one (ε t : ℝ) : radCutoff ε t ≤ 1 := by
  unfold radCutoff; linarith [Real.smoothTransition.nonneg ((t - (1 - ε)) / ε)]

lemma radCutoff_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 1 - ε) : radCutoff ε t = 1 := by
  unfold radCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), sub_zero]

lemma radCutoff_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) : radCutoff ε t = 0 := by
  unfold radCutoff
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div hε]; linarith), sub_self]

lemma deriv_radCutoff_nonpos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : deriv (radCutoff ε) t ≤ 0 := by
  have hanti : Antitone (radCutoff ε) := fun a b hab => by
    unfold radCutoff
    have hle : (a - (1 - ε)) / ε ≤ (b - (1 - ε)) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    linarith [Real.smoothTransition.monotone hle]
  exact hanti.deriv_nonpos

/-- Radial monotonicity: `areaRatio n M r₁ ≤ areaRatio n M r₂` for `0 < r₁ ≤ r₂`. -/
lemma areaRatio_mono {n : ℕ} {M : Set (E (n + 1))}
    (hClosed : IsClosed M) (hMin : MinimalHypersurface n M)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    areaRatio n M r₁ ≤ areaRatio n M r₂ := by
  have hI_mono : ∀ ε : ℝ, 0 < ε → ε < 1 →
      r₁ ^ (-(n : ℤ)) * ∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ) ≤
      r₂ ^ (-(n : ℤ)) * ∫ x in M, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ) := by
    intro ε hε0 hε1
    set I : ℝ → ℝ := fun r =>
      r ^ (-(n : ℤ)) * ∫ x in M, radCutoff ε (‖x‖ / r) ∂Measure.hausdorffMeasure (n : ℝ)
    have hI_deriv_nonneg : ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt I d r := by
      intro r hr
      set Y : E (n + 1) → E (n + 1) := fun x => radCutoff ε (‖x‖ / r) • x
      have hY_smooth : ContDiff ℝ ∞ Y := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x = 0
        · subst hx
          have hev : Y =ᶠ[𝓝 (0 : E (n + 1))] id := by
            filter_upwards [Metric.ball_mem_nhds (0 : E (n + 1)) (mul_pos (by linarith : 0 < 1 - ε) hr)] with y hy
            have hy' : ‖y‖ / r ≤ 1 - ε := by
              rw [div_le_iff₀ hr]; exact (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < (1 - ε) * r).le
            simp [Y, radCutoff_eq_one hε0 hy']
          exact contDiffAt_id.congr_of_eventuallyEq hev
        · have hnorm : ContDiffAt ℝ ∞ (fun y : E (n + 1) => ‖y‖) x :=
            contDiffAt_norm ℝ hx
          exact ((radCutoff_contDiff ε).contDiffAt.comp x (hnorm.div_const r)).smul contDiffAt_id
      have hY_tsupp : tsupport Y ⊆ Metric.closedBall 0 r := by
        refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
        by_contra hnot
        apply hx
        have hx' : 1 ≤ ‖x‖ / r := by
          rw [one_le_div hr]
          have : r < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
          exact this.le
        simp [Y, radCutoff_eq_zero hε0 hx']
      have hY_comp : HasCompactSupport Y := (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure hY_tsupp
      have hfv := global_first_variation_eq_zero hClosed hMin hY_smooth hY_comp
      -- Pointwise inequality: n * ψ(‖x‖/r) + (‖x‖/r) * ψ'(‖x‖/r) ≤ tangentDiv (T_x M) (fderiv Y x)
      have hpt : ∀ x ∈ M,
          (n : ℝ) * radCutoff ε (‖x‖ / r) + (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r) ≤
          tangentDiv (tangentSpace M hMin x) (fderiv ℝ Y x) := by
        intro x hxM
        have hfr : Module.finrank ℝ (tangentSpace M hMin x) = n := by
          classical
          unfold tangentSpace; rw [dif_pos hxM]
          obtain ⟨_, hIso, _, _, _, _, _, _, _⟩ := (hMin x hxM).choose_spec.1
          rw [LinearMap.finrank_range_of_inj hIso.injective, finrank_euclideanSpace_fin]
        let b := (stdOrthonormalBasis ℝ (tangentSpace M hMin x)).reindex (finCongr hfr)
        rw [tangentDiv_eq_sum_orthonormalBasis b]
        by_cases hx : x = 0
        · subst hx
          have hev : Y =ᶠ[𝓝 (0 : E (n + 1))] id := by
            filter_upwards [Metric.ball_mem_nhds (0 : E (n + 1)) (mul_pos (by linarith : 0 < 1 - ε) hr)] with y hy
            have hy' : ‖y‖ / r ≤ 1 - ε := by
              rw [div_le_iff₀ hr]; exact (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < (1 - ε) * r).le
            simp [Y, radCutoff_eq_one hε0 hy']
          have hDY : fderiv ℝ Y 0 = ContinuousLinearMap.id ℝ (E (n + 1)) := by
            rw [hev.fderiv_eq, fderiv_id]
          simp only [hDY, ContinuousLinearMap.id_apply, radCutoff_eq_one hε0 (by linarith : (0 : ℝ) ≤ 1 - ε),
            norm_zero, zero_div, zero_mul, add_zero, mul_one]
          have hi : ∀ i : Fin n, ⟪(b i : E (n + 1)), (b i : E (n + 1))⟫_ℝ = 1 := fun i => by
            have := b.orthonormal.1 i; change ‖(b i : E (n + 1))‖ = 1 at this
            rw [real_inner_self_eq_norm_sq, this, one_pow]
          simp_rw [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          exact le_rfl
        · have hnormD : HasFDerivAt (fun y : E (n + 1) => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
            have hsq : HasFDerivAt (fun y : E (n + 1) => ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
              have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
              refine h.congr_fderiv ?_
              ext v
              simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
                innerSL_apply_apply, real_inner_comm x v, two_mul]
            have hpos : ⟪x, x⟫_ℝ ≠ 0 := by
              rw [real_inner_self_eq_norm_sq]; exact (pow_pos (norm_pos_iff.mpr hx) 2).ne'
            have hrt := hsq.sqrt hpos
            have heq : (fun y : E (n + 1) => Real.sqrt ⟪y, y⟫_ℝ) = fun y => ‖y‖ := by
              ext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
            rw [heq] at hrt
            refine hrt.congr_fderiv ?_
            ext v
            rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
            simp [ContinuousLinearMap.smul_apply, innerSL_apply_apply]
            have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
            field_simp
          have hψD : HasFDerivAt (fun y : E (n + 1) => radCutoff ε (‖y‖ / r))
              ((deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖)) • innerSL ℝ x) x := by
            have h1 := ((radCutoff_contDiff ε).differentiable (by simp) (‖x‖ / r)).hasDerivAt
            have h2 : HasFDerivAt (fun y : E (n + 1) => ‖y‖ / r) ((r * ‖x‖)⁻¹ • innerSL ℝ x) x := by
              have hmul : HasFDerivAt (fun y : E (n + 1) => r⁻¹ * ‖y‖) (r⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
                hnormD.const_mul r⁻¹
              have hfun : (fun y : E (n + 1) => r⁻¹ * ‖y‖) = fun y => ‖y‖ / r := by
                ext y; simp [div_eq_inv_mul]
              rw [hfun] at hmul
              refine hmul.congr_fderiv ?_
              ext v; simp [mul_inv_rev]; ring
            have h3 := h1.comp_hasFDerivAt x h2
            refine h3.congr_fderiv ?_
            ext v; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
          have hYD := hψD.smul (hasFDerivAt_id x)
          have hYDf : fderiv ℝ Y x =
              radCutoff ε (‖x‖ / r) • ContinuousLinearMap.id ℝ (E (n + 1)) +
              ((deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖)) • innerSL ℝ x).smulRight x := by
            exact hYD.fderiv
          rw [hYDf]
          have hsum_val : ∑ i : Fin n, ⟪(b i : E (n + 1)),
                (radCutoff ε (‖x‖ / r) • ContinuousLinearMap.id ℝ (E (n + 1)) +
                  ((deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖)) • innerSL ℝ x).smulRight x) (b i : E (n + 1))⟫_ℝ =
              (n : ℝ) * radCutoff ε (‖x‖ / r) +
                (deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖)) * ∑ i : Fin n, ⟪x, (b i : E (n + 1))⟫_ℝ ^ 2 := by
            simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
              innerSL_apply_apply, inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
            have h1 : ∑ i : Fin n, radCutoff ε (‖x‖ / r) * ⟪(b i : E (n + 1)), (b i : E (n + 1))⟫_ℝ =
                (n : ℝ) * radCutoff ε (‖x‖ / r) := by
              have hi : ∀ i : Fin n, ⟪(b i : E (n + 1)), (b i : E (n + 1))⟫_ℝ = 1 := fun i => by
                have := b.orthonormal.1 i; change ‖(b i : E (n + 1))‖ = 1 at this
                rw [real_inner_self_eq_norm_sq, this, one_pow]
              simp_rw [hi, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [h1]
            have h2 : ∑ i : Fin n, (deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖)) • ⟪x, (b i : E (n + 1))⟫_ℝ *
                  ⟪(b i : E (n + 1)), x⟫_ℝ =
                (deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖)) * ∑ i : Fin n, ⟪x, (b i : E (n + 1))⟫_ℝ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_eq_mul, real_inner_comm (b i : E (n + 1)) x]; ring
            exact congrArg ((n : ℝ) * radCutoff ε (‖x‖ / r) + ·) h2
          rw [hsum_val]
          have hbessel : ∑ i : Fin n, ⟪x, (b i : E (n + 1))⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
            let xV : tangentSpace M hMin x := (tangentSpace M hMin x).orthogonalProjectionOnto x
            have h1 : ∑ i : Fin n, ⟪x, (b i : E (n + 1))⟫_ℝ ^ 2 = ‖xV‖ ^ 2 := by
              have hparseval := b.sum_sq_inner_right xV
              rw [← hparseval]
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              rw [real_inner_comm (b i : E (n + 1)) x]
              exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) x).symm
            rw [h1]
            exact sq_le_sq' (by linarith [norm_nonneg xV, norm_nonneg x])
              (Submodule.norm_orthogonalProjectionOnto_apply_le _ x)
          have hcoef : deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (deriv_radCutoff_nonpos hε0 _) (by positivity)
          have hmul_le := mul_le_mul_of_nonpos_left hbessel hcoef
          have hsimp : deriv (radCutoff ε) (‖x‖ / r) / (r * ‖x‖) * ‖x‖ ^ 2 =
              (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r) := by
            have hxne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
            field_simp
          linarith
      -- Differentiate I at r under the integral sign on M ∩ closedBall 0 (2 * r)
      have hK2_fin : Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.closedBall 0 (2 * r)) < ⊤ :=
        hausdorffMeasure_inter_compact_lt_top hClosed hMin (isCompact_closedBall 0 (2 * r))
      have hD_int : HasDerivAt
          (fun s => ∫ x in M, radCutoff ε (‖x‖ / s) ∂Measure.hausdorffMeasure (n : ℝ))
          (∫ x in M, (-(‖x‖ / r ^ 2)) * deriv (radCutoff ε) (‖x‖ / r)
            ∂Measure.hausdorffMeasure (n : ℝ)) r := by
        obtain ⟨Cd, hCd⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
          ((radCutoff_contDiff ε).continuous_deriv (by simp)).continuousOn
        set Md : ℝ := max Cd 0 + 1
        have hderiv_le : ∀ t : ℝ, |deriv (radCutoff ε) t| ≤ Md := fun t => by
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · exact (hCd t (by simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using ⟨by linarith [ht.1], ht.2⟩)).trans
              (by linarith [le_max_left Cd 0])
          · have h0 : deriv (radCutoff ε) t = 0 := by
              by_cases hlt : t < 0
              · have hev : radCutoff ε =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
                  filter_upwards [isOpen_Iio.mem_nhds (by linarith : t < 1 - ε)] with u hu
                  exact radCutoff_eq_one hε0 (le_of_lt hu)
                rw [hev.deriv_eq]; simp
              · have hgt : 1 < t := by
                  have hge : 0 ≤ t := not_lt.mp hlt
                  by_contra hle1; push_neg at hle1; exact ht ⟨hge, hle1⟩
                have hev : radCutoff ε =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
                  filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
                  exact radCutoff_eq_zero hε0 (le_of_lt hu)
                rw [hev.deriv_eq]; simp
            rw [h0, abs_zero]; positivity
        have hres : ∀ s ∈ Metric.ball r (r / 2),
            ∫ x in M, radCutoff ε (‖x‖ / s) ∂Measure.hausdorffMeasure (n : ℝ) =
            ∫ x in M ∩ Metric.closedBall 0 (2 * r), radCutoff ε (‖x‖ / s) ∂Measure.hausdorffMeasure (n : ℝ) := by
          intro s hs
          have hs_lt : s < 2 * r := by
            have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
          have hs_pos : 0 < s := by
            have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hClosed.measurableSet.nullMeasurableSet
            inter_subset_left ?_
          refine Eventually.of_forall fun x ⟨hxM, hxB⟩ => ?_
          have hnorm : 2 * r < ‖x‖ := by
            by_contra hle; push_neg at hle
            exact hxB ⟨hxM, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
          exact radCutoff_eq_zero hε0 (by rw [one_le_div hs_pos]; linarith)
        have hres_d :
            ∫ x in M, (-(‖x‖ / r ^ 2)) * deriv (radCutoff ε) (‖x‖ / r) ∂Measure.hausdorffMeasure (n : ℝ) =
            ∫ x in M ∩ Metric.closedBall 0 (2 * r), (-(‖x‖ / r ^ 2)) * deriv (radCutoff ε) (‖x‖ / r)
              ∂Measure.hausdorffMeasure (n : ℝ) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hClosed.measurableSet.nullMeasurableSet
            inter_subset_left ?_
          refine Eventually.of_forall fun x ⟨hxM, hxB⟩ => ?_
          have hnorm : 2 * r < ‖x‖ := by
            by_contra hle; push_neg at hle
            exact hxB ⟨hxM, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
          have hgt : 1 < ‖x‖ / r := by rw [one_lt_div hr]; linarith
          have hev : radCutoff ε =ᶠ[𝓝 (‖x‖ / r)] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
            exact radCutoff_eq_zero hε0 (le_of_lt hu)
          rw [hev.deriv_eq, deriv_const, mul_zero]
        rw [hres_d]
        have hloc_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := (Measure.hausdorffMeasure (n : ℝ)).restrict (M ∩ Metric.closedBall 0 (2 * r)))
          (F := fun s x => radCutoff ε (‖x‖ / s))
          (F' := fun s x => (-(‖x‖ / s ^ 2)) * deriv (radCutoff ε) (‖x‖ / s))
          (x₀ := r) (s := Metric.ball r (r / 2)) (bound := fun _ => (8 / r) * Md)
          (Metric.ball_mem_nhds r (by positivity))
          (by filter_upwards [Metric.ball_mem_nhds r (by positivity)] with s _
              exact ((radCutoff_contDiff ε).continuous.comp (continuous_norm.div_const s)).aestronglyMeasurable)
          (by refine IntegrableOn.mono_set (f := fun x => radCutoff ε (‖x‖ / r)) ?_ Subset.rfl
              exact Integrable.mono' (integrableOn_const (hs := hK2_fin.ne) (C := (1 : ℝ)))
                ((radCutoff_contDiff ε).continuous.comp (continuous_norm.div_const r)).aestronglyMeasurable
                (Eventually.of_forall fun x => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (radCutoff_nonneg ε _)]; exact radCutoff_le_one ε _))
          (((continuous_norm.div_const (r ^ 2)).neg.mul
            (((radCutoff_contDiff ε).continuous_deriv (by simp)).comp (continuous_norm.div_const r))).aestronglyMeasurable)
          (ae_restrict_of_forall_mem (hClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
            fun x ⟨_, hxB⟩ s hs => by
              have hnorm : ‖x‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
              have hs_lb : r / 2 < s := by
                have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
              rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
              refine mul_le_mul ?_ (hderiv_le _) (abs_nonneg _) (by positivity)
              calc ‖x‖ / s ^ 2 ≤ (2 * r) / (r / 2) ^ 2 := by gcongr
                _ = 8 / r := by field_simp; ring)
          (integrableOn_const (hs := hK2_fin.ne))
          (ae_restrict_of_forall_mem (hClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
            fun x _ s hs => by
              have hs_pos : 0 < s := by
                have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
              have h1 := ((radCutoff_contDiff ε).differentiable (by simp) (‖x‖ / s)).hasDerivAt
              have h2 : HasDerivAt (fun t : ℝ => ‖x‖ / t) (-(‖x‖ / s ^ 2)) s := by
                simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hs_pos.ne').const_mul ‖x‖
              exact (h1.comp s h2).congr_deriv (mul_comm _ _))).2
        exact hloc_int.congr_of_eventuallyEq (by
          filter_upwards [Metric.ball_mem_nhds r (by positivity : 0 < r / 2)] with s hs
          exact hres s hs)
      have hD_pow : HasDerivAt (fun s : ℝ => s ^ (-(n : ℤ))) (-(n : ℝ) * r ^ (-(n : ℤ) - 1)) r := by
        simpa using hasDerivAt_zpow (-(n : ℤ)) r (Or.inl hr.ne')
      have hI_d := hD_pow.mul hD_int
      refine ⟨_, ?_, hI_d⟩
      have hint_term1 : IntegrableOn (fun x : E (n + 1) => (n : ℝ) * radCutoff ε (‖x‖ / r))
          M (Measure.hausdorffMeasure (n : ℝ)) := by
        set Kr : Set (E (n + 1)) := M ∩ Metric.closedBall 0 r
        have hKr_fin : Measure.hausdorffMeasure (n : ℝ) Kr < ⊤ :=
          hausdorffMeasure_inter_compact_lt_top hClosed hMin (isCompact_closedBall 0 r)
        have hK1 : IntegrableOn (fun x : E (n + 1) => (n : ℝ) * radCutoff ε (‖x‖ / r))
            Kr (Measure.hausdorffMeasure (n : ℝ)) :=
          Integrable.mono' (integrableOn_const (hs := hKr_fin.ne) (C := (n : ℝ)))
            (continuous_const.mul ((radCutoff_contDiff ε).continuous.comp (continuous_norm.div_const r))).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (radCutoff_nonneg ε _))]
              exact mul_le_of_le_one_right (Nat.cast_nonneg n) (radCutoff_le_one ε _))
        have hsplit : M = Kr ∪ (M \ Kr) := (union_diff_cancel inter_subset_left).symm
        rw [hsplit]
        refine hK1.union ?_
        refine (integrableOn_zero (μ := Measure.hausdorffMeasure (n : ℝ)) (s := M \ Kr)).congr_fun ?_
          (hClosed.measurableSet.diff (hClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet))
        rintro x ⟨hxM, hxKr⟩
        have hgt : 1 ≤ ‖x‖ / r := by
          rw [one_le_div hr]
          have hlt : r < ‖x‖ := by
            by_contra hle; push_neg at hle
            exact hxKr ⟨hxM, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
          exact hlt.le
        simp [radCutoff_eq_zero hε0 hgt]
      have hint_term2 : IntegrableOn (fun x : E (n + 1) => (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r))
          M (Measure.hausdorffMeasure (n : ℝ)) := by
        set Kr : Set (E (n + 1)) := M ∩ Metric.closedBall 0 r
        have hKr_fin : Measure.hausdorffMeasure (n : ℝ) Kr < ⊤ :=
          hausdorffMeasure_inter_compact_lt_top hClosed hMin (isCompact_closedBall 0 r)
        have hcont2 : Continuous (fun x : E (n + 1) => (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r)) :=
          (continuous_norm.div_const r).mul
            (((radCutoff_contDiff ε).continuous_deriv (by simp)).comp (continuous_norm.div_const r))
        have hK2 : IntegrableOn (fun x : E (n + 1) => (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r))
            Kr (Measure.hausdorffMeasure (n : ℝ)) := by
          obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E (n + 1)) r).exists_bound_of_continuousOn hcont2.continuousOn
          exact Integrable.mono' (integrableOn_const (hs := hKr_fin.ne) (C := B))
            hcont2.aestronglyMeasurable
            (ae_restrict_of_forall_mem (hClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
              fun x hx => hB x hx.2)
        have hsplit : M = Kr ∪ (M \ Kr) := (union_diff_cancel inter_subset_left).symm
        rw [hsplit]
        refine hK2.union ?_
        refine (integrableOn_zero (μ := Measure.hausdorffMeasure (n : ℝ)) (s := M \ Kr)).congr_fun ?_
          (hClosed.measurableSet.diff (hClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet))
        rintro x ⟨hxM, hxKr⟩
        have hgt : 1 < ‖x‖ / r := by
          rw [one_lt_div hr]
          by_contra hle; push_neg at hle
          exact hxKr ⟨hxM, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
        have hev : radCutoff ε =ᶠ[𝓝 (‖x‖ / r)] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
          exact radCutoff_eq_zero hε0 (le_of_lt hu)
        simp [hev.deriv_eq]
      have hfactor :
          -(n : ℝ) * r ^ (-(n : ℤ) - 1) * ∫ x in M, radCutoff ε (‖x‖ / r) ∂Measure.hausdorffMeasure (n : ℝ) +
            r ^ (-(n : ℤ)) * ∫ x in M, (-(‖x‖ / r ^ 2)) * deriv (radCutoff ε) (‖x‖ / r)
              ∂Measure.hausdorffMeasure (n : ℝ) =
          -(r ^ (-(n : ℤ) - 1)) * ∫ x in M,
            ((n : ℝ) * radCutoff ε (‖x‖ / r) + (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r))
              ∂Measure.hausdorffMeasure (n : ℝ) := by
        have h1 : r ^ (-(n : ℤ)) * ∫ x in M, (-(‖x‖ / r ^ 2)) * deriv (radCutoff ε) (‖x‖ / r)
              ∂Measure.hausdorffMeasure (n : ℝ) =
            -(r ^ (-(n : ℤ) - 1)) * ∫ x in M, (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r)
              ∂Measure.hausdorffMeasure (n : ℝ) := by
          have : (fun x : E (n + 1) => (-(‖x‖ / r ^ 2)) * deriv (radCutoff ε) (‖x‖ / r)) =
              fun x => (-r⁻¹) * ((‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r)) := by
            ext x; field_simp
          rw [this, integral_const_mul, ← mul_assoc]
          congr 1; rw [zpow_sub_one₀ hr.ne']; ring
        rw [h1, integral_add hint_term1 hint_term2, integral_const_mul]
        ring
      rw [hfactor]
      have hint_div : IntegrableOn (fun x => tangentDiv (tangentSpace M hMin x) (fderiv ℝ Y x))
          M (Measure.hausdorffMeasure (n : ℝ)) :=
        integrableOn_tangentDiv_of_compactSupport hClosed hMin hY_smooth hY_comp
      have hle_fv : ∫ x in M,
            ((n : ℝ) * radCutoff ε (‖x‖ / r) + (‖x‖ / r) * deriv (radCutoff ε) (‖x‖ / r))
              ∂Measure.hausdorffMeasure (n : ℝ) ≤
          ∫ x in M, tangentDiv (tangentSpace M hMin x) (fderiv ℝ Y x)
            ∂Measure.hausdorffMeasure (n : ℝ) :=
        setIntegral_mono_on (hint_term1.add hint_term2) hint_div hClosed.measurableSet hpt
      rw [hfv] at hle_fv
      exact mul_nonneg_of_nonpos_of_nonpos (by have : 0 < r ^ (-(n : ℤ) - 1) := zpow_pos hr _; linarith) hle_fv
    have hI_diff : DifferentiableOn ℝ I (Set.Ioi 0) :=
      fun r hr => (hI_deriv_nonneg r hr).choose_spec.2.differentiableAt.differentiableWithinAt
    have hI_mono_on : MonotoneOn I (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hI_diff.continuousOn
        (hI_diff.mono interior_subset) (fun r hr => ?_)
      rw [interior_Ioi] at hr
      obtain ⟨d, hd, hhd⟩ := hI_deriv_nonneg r hr
      rwa [hhd.deriv]
    exact hI_mono_on hr₁ (lt_of_lt_of_le hr₁ hle) hle
  -- Pass ε_k = 1 / (k + 2) → 0 to get areaRatio n M r₁ ≤ areaRatio n M r₂
  have hbound : ∀ k : ℕ,
      ENNReal.ofReal (r₁ ^ (-(n : ℤ))) *
        Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 ((1 - 1 / ((k : ℝ) + 2)) * r₁)) ≤
      areaRatio n M r₂ := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
    have h1 : Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 ((1 - ε) * r₁)) ≤
        ENNReal.ofReal (∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ)) := by
      have hfin : Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.closedBall 0 r₁) < ⊤ :=
        hausdorffMeasure_inter_compact_lt_top hClosed hMin (isCompact_closedBall 0 r₁)
      have hle_int : ∫ x in M ∩ Metric.ball 0 ((1 - ε) * r₁), (1 : ℝ) ∂Measure.hausdorffMeasure (n : ℝ) ≤
          ∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ) := by
        have hsub : M ∩ Metric.ball 0 ((1 - ε) * r₁) ⊆ M ∩ Metric.closedBall 0 r₁ :=
          inter_subset_inter_right M (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by nlinarith)))
        have hres : ∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ) =
            ∫ x in M ∩ Metric.closedBall 0 r₁, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hClosed.measurableSet.nullMeasurableSet
            inter_subset_left ?_
          refine Eventually.of_forall fun x ⟨hxM, hxB⟩ => ?_
          have hlt : r₁ < ‖x‖ := by
            by_contra hle; push_neg at hle
            exact hxB ⟨hxM, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
          exact radCutoff_eq_zero hε0 (by rw [one_le_div hr₁]; exact hlt.le)
        rw [hres]
        calc ∫ x in M ∩ Metric.ball 0 ((1 - ε) * r₁), (1 : ℝ) ∂Measure.hausdorffMeasure (n : ℝ)
            = ∫ x in M ∩ Metric.ball 0 ((1 - ε) * r₁), radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ) := by
                refine setIntegral_congr_fun (hClosed.measurableSet.inter Metric.isOpen_ball.measurableSet) fun x hx => ?_
                have hlt : ‖x‖ / r₁ ≤ 1 - ε := by
                  rw [div_le_iff₀ hr₁]
                  exact (by simpa [Metric.mem_ball, dist_zero_right] using hx.2 : ‖x‖ < (1 - ε) * r₁).le
                exact (radCutoff_eq_one hε0 hlt).symm
          _ ≤ ∫ x in M ∩ Metric.closedBall 0 r₁, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ) := by
                refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => radCutoff_nonneg ε _)
                  (Eventually.of_forall fun x hx => hsub hx)
                exact Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := (1 : ℝ)))
                  ((radCutoff_contDiff ε).continuous.comp (continuous_norm.div_const r₁)).aestronglyMeasurable
                  (Eventually.of_forall fun x => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (radCutoff_nonneg ε _)]; exact radCutoff_le_one ε _)
      rw [setIntegral_const, smul_eq_mul, mul_one] at hle_int
      have hfin_b : Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 ((1 - ε) * r₁)) < ⊤ :=
        lt_of_le_of_lt (measure_mono (inter_subset_inter_right M
          (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by nlinarith))))) hfin
      calc Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 ((1 - ε) * r₁))
          = ENNReal.ofReal (Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 ((1 - ε) * r₁))).toReal :=
            (ENNReal.ofReal_toReal hfin_b.ne).symm
        _ ≤ ENNReal.ofReal (∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ)) :=
            ENNReal.ofReal_le_ofReal hle_int
    have h2 : ENNReal.ofReal (∫ x in M, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ)) ≤
        Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂) := by
      have hfin : Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.closedBall 0 r₂) < ⊤ :=
        hausdorffMeasure_inter_compact_lt_top hClosed hMin (isCompact_closedBall 0 r₂)
      have hres : ∫ x in M, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ) =
          ∫ x in M ∩ Metric.ball 0 r₂, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hClosed.measurableSet.nullMeasurableSet
          inter_subset_left ?_
        refine Eventually.of_forall fun x ⟨hxM, hxB⟩ => ?_
        have hge : r₂ ≤ ‖x‖ := by
          by_contra hlt; push_neg at hlt
          exact hxB ⟨hxM, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
        exact radCutoff_eq_zero hε0 (by rw [one_le_div hr₂]; exact hge)
      rw [hres]
      have hfin_b : Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂) < ⊤ :=
        lt_of_le_of_lt (measure_mono (inter_subset_inter_right M Metric.ball_subset_closedBall)) hfin
      have hle_int : ∫ x in M ∩ Metric.ball 0 r₂, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ) ≤
          (Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂)).toReal := by
        calc ∫ x in M ∩ Metric.ball 0 r₂, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ)
            ≤ ∫ x in M ∩ Metric.ball 0 r₂, (1 : ℝ) ∂Measure.hausdorffMeasure (n : ℝ) := by
                refine setIntegral_mono_on ?_ (integrableOn_const (hs := hfin_b.ne))
                  (hClosed.measurableSet.inter Metric.isOpen_ball.measurableSet) fun x _ => radCutoff_le_one ε _
                exact Integrable.mono' (integrableOn_const (hs := hfin_b.ne) (C := (1 : ℝ)))
                  ((radCutoff_contDiff ε).continuous.comp (continuous_norm.div_const r₂)).aestronglyMeasurable
                  (Eventually.of_forall fun x => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (radCutoff_nonneg ε _)]; exact radCutoff_le_one ε _)
          _ = (Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂)).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      calc ENNReal.ofReal (∫ x in M ∩ Metric.ball 0 r₂, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ))
          ≤ ENNReal.ofReal (Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂)).toReal :=
            ENNReal.ofReal_le_ofReal hle_int
        _ = Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂) := ENNReal.ofReal_toReal hfin_b.ne
    calc ENNReal.ofReal (r₁ ^ (-(n : ℤ))) *
            Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 ((1 - ε) * r₁))
        ≤ ENNReal.ofReal (r₁ ^ (-(n : ℤ))) *
            ENNReal.ofReal (∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ)) := by gcongr
      _ = ENNReal.ofReal (r₁ ^ (-(n : ℤ)) * ∫ x in M, radCutoff ε (‖x‖ / r₁) ∂Measure.hausdorffMeasure (n : ℝ)) :=
            (ENNReal.ofReal_mul (zpow_nonneg hr₁.le _)).symm
      _ ≤ ENNReal.ofReal (r₂ ^ (-(n : ℤ)) * ∫ x in M, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ)) :=
            ENNReal.ofReal_le_ofReal (hI_mono ε hε0 hε1)
      _ = ENNReal.ofReal (r₂ ^ (-(n : ℤ))) *
            ENNReal.ofReal (∫ x in M, radCutoff ε (‖x‖ / r₂) ∂Measure.hausdorffMeasure (n : ℝ)) :=
            ENNReal.ofReal_mul (zpow_nonneg hr₂.le _)
      _ ≤ ENNReal.ofReal (r₂ ^ (-(n : ℤ))) * Measure.hausdorffMeasure (n : ℝ) (M ∩ Metric.ball 0 r₂) := by gcongr
      _ = areaRatio n M r₂ := rfl
  have hunion : (⋃ k : ℕ, M ∩ Metric.ball (0 : E (n + 1)) ((1 - 1 / ((k : ℝ) + 2)) * r₁)) =
      M ∩ Metric.ball 0 r₁ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨k, hxM, hlt⟩
      exact ⟨hxM, lt_of_lt_of_le hlt (by
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
        nlinarith)⟩
    · rintro ⟨hxM, hlt⟩
      have hgap : 0 < (r₁ - ‖x‖) / r₁ := div_pos (by linarith) hr₁
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
      refine ⟨k, hxM, ?_⟩
      have h1 : 1 / ((k : ℝ) + 2) < (r₁ - ‖x‖) / r₁ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hk
      have h2 := (lt_div_iff₀ hr₁).mp h1
      linarith
  have hmono_set : Monotone (fun k : ℕ => M ∩ Metric.ball (0 : E (n + 1)) ((1 - 1 / ((k : ℝ) + 2)) * r₁)) := by
    intro i j hij x ⟨hxM, hxB⟩
    refine ⟨hxM, Metric.ball_subset_ball ?_ hxB⟩
    have : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : i + 2 ≤ j + 2))
    nlinarith
  unfold areaRatio
  rw [← hunion, hmono_set.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hbound

end OMA_H_mo429829

theorem OMA.solution : type_of% @OMA.S_mo_429829.main := by
  intro n _hn M C₀ Cinf _h0 hClosed hMin _hlim _hC₀ _hCinf hr hR
  rcases hr with ⟨r, hrpos, hrtend, hrat⟩
  rcases hR with ⟨R, _hRpos, hRtend, hRat⟩
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      OMA.S_mo_429829.areaRatio n M (r k) ≤ OMA.S_mo_429829.areaRatio n M (R k) := by
    filter_upwards [hrtend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hRtend.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with k hrk hRk
    exact OMA_H_mo429829.areaRatio_mono hClosed hMin (hrpos k) (by linarith)
  exact le_of_tendsto_of_tendsto hrat hRat hev

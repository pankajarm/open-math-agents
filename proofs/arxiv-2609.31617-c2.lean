import OMAStatements.S_arxiv_2609_31617_c2
import Mathlib

namespace OMA.P_arxiv_2609_31617_c2

open OMA.S_arxiv_2609_31617_c2 MeasureTheory Metric Pointwise

/-- Scale invariance of the density of a cone, and invariance under a linear isometry. -/
theorem density_invariant :
    (∀ (n : ℕ) (u : Sp n → ℝ), IsOneHomogeneous u →
      ∀ r : ℝ, 0 < r → density u r = density u 1) ∧
    (∀ (n : ℕ) (u : Sp n → ℝ) (T : Sp n ≃ₗᵢ[ℝ] Sp n) (r : ℝ),
      density (u ∘ T) r = density u r) := by
  constructor
  · intro n u hu r hr
    have hdiff : ∀ s : ℝ, 0 < s → ∀ x : Sp n,
        DifferentiableAt ℝ u x → DifferentiableAt ℝ u (s • x) := by
      intro s hs x hx
      have hrep : u = fun z : Sp n => s * u (s⁻¹ • z) := by
        funext z
        rw [hu s⁻¹ (by positivity) z]
        field_simp
      rw [hrep]
      refine DifferentiableAt.const_mul ?_ _
      have h2 : DifferentiableAt ℝ (fun z : Sp n => s⁻¹ • z) (s • x) :=
        (differentiable_id.const_smul (s⁻¹ : ℝ)).differentiableAt
      have hcomp : DifferentiableAt ℝ u (s⁻¹ • (s • x)) := by
        rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]; exact hx
      exact DifferentiableAt.comp _ hcomp h2
    have hfd : ∀ x : Sp n, fderiv ℝ u (r • x) = fderiv ℝ u x := by
      intro x
      by_cases hx : DifferentiableAt ℝ u x
      · have hrx : DifferentiableAt ℝ u (r • x) := hdiff r hr x hx
        have h0 : HasFDerivAt (fun y : Sp n => r • y)
            (r • ContinuousLinearMap.id ℝ (Sp n)) x := (hasFDerivAt_id x).const_smul r
        have h1 := (hrx.hasFDerivAt.comp x h0).fderiv
        have hfun : (u ∘ fun y : Sp n => r • y) = (fun y : Sp n => r * u y) := by
          funext y; exact hu r hr y
        rw [hfun, fderiv_const_mul hx r] at h1
        have h3 : (fderiv ℝ u (r • x)).comp (r • ContinuousLinearMap.id ℝ (Sp n))
            = r • fderiv ℝ u (r • x) := by ext v; simp
        rw [h3] at h1
        exact (smul_right_injective _ hr.ne' h1).symm
      · have hrx : ¬ DifferentiableAt ℝ u (r • x) := by
          intro hc
          exact hx (by
            have := hdiff r⁻¹ (by positivity) _ hc
            rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this)
        rw [fderiv_zero_of_not_differentiableAt hx,
          fderiv_zero_of_not_differentiableAt hrx]
    have hball : (r • ball (0 : Sp n) 1 : Set (Sp n)) = ball (0 : Sp n) r := by
      rw [smul_ball hr.ne' (0 : Sp n) 1]
      simp [Real.norm_eq_abs, abs_of_pos hr]
    have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Sp n))
      (fun x => ‖fderiv ℝ u x‖ ^ 2) (ball (0 : Sp n) 1) hr
    simp only [hfd, finrank_euclideanSpace_fin, smul_eq_mul] at h
    rw [hball] at h
    have hE : (∫ x in ball (0 : Sp n) r, ‖fderiv ℝ u x‖ ^ 2)
        = r ^ n * ∫ x in ball (0 : Sp n) 1, ‖fderiv ℝ u x‖ ^ 2 := by
      rw [h]
      have hrn : (r : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    have hpos : (r • {x : Sp n | 0 < u x} : Set (Sp n)) = {x : Sp n | 0 < u x} := by
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
      simp only [Set.mem_setOf_eq]
      rw [hu r⁻¹ (by positivity) z]
      constructor
      · intro hz
        have h4 := mul_pos hr hz
        rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h4
      · intro hz
        exact mul_pos (by positivity) hz
    have hV : (volume ({x : Sp n | 0 < u x} ∩ ball (0 : Sp n) r)).toReal
        = r ^ n * (volume ({x : Sp n | 0 < u x} ∩ ball (0 : Sp n) 1)).toReal := by
      have hinter : {x : Sp n | 0 < u x} ∩ ball (0 : Sp n) r
          = (r • ({x : Sp n | 0 < u x} ∩ ball (0 : Sp n) 1) : Set (Sp n)) := by
        rw [Set.smul_set_inter₀ hr.ne', hpos, hball]
      rw [hinter, Measure.addHaar_smul, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity : (0:ℝ) < r ^ n)]
    rw [density, density, hE, hV]
    have hrn : (r : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  · intro n u T r
    have hfd : ∀ x : Sp n, ‖fderiv ℝ (u ∘ T) x‖ = ‖fderiv ℝ u (T x)‖ := by
      intro x
      rw [show fderiv ℝ (u ∘ T) x
          = (fderiv ℝ u (T x)).comp T.toContinuousLinearEquiv.toContinuousLinearMap from
        T.toContinuousLinearEquiv.comp_right_fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ T
    have hmp : MeasurePreserving (T : Sp n → Sp n) volume volume := T.measurePreserving
    have hpre : (T : Sp n → Sp n) ⁻¹' ball (0 : Sp n) r = ball (0 : Sp n) r := by
      ext x
      simp only [Set.mem_preimage, mem_ball, dist_zero_right, T.norm_map]
    have hE : (∫ x in ball (0 : Sp n) r, ‖fderiv ℝ (u ∘ T) x‖ ^ 2)
        = ∫ x in ball (0 : Sp n) r, ‖fderiv ℝ u x‖ ^ 2 := by
      have h5 := hmp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
        (fun y => ‖fderiv ℝ u y‖ ^ 2) (ball (0 : Sp n) r)
      rw [hpre] at h5
      simp only [hfd]
      exact h5
    have hV : volume ({x : Sp n | 0 < (u ∘ T) x} ∩ ball (0 : Sp n) r)
        = volume ({x : Sp n | 0 < u x} ∩ ball (0 : Sp n) r) := by
      have hset : {x : Sp n | 0 < (u ∘ T) x} ∩ ball (0 : Sp n) r
          = (T : Sp n → Sp n) ⁻¹' ({x : Sp n | 0 < u x} ∩ ball (0 : Sp n) r) := by
        rw [Set.preimage_inter, hpre]; rfl
      rw [hset, hmp.measure_preimage_emb T.toHomeomorph.measurableEmbedding]
    rw [density, density, hE, hV]

end OMA.P_arxiv_2609_31617_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617_c2.main :=
  OMA.P_arxiv_2609_31617_c2.density_invariant

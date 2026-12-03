import OMAStatements.S_mo_261275
import Mathlib

namespace OMA.P261275

open Matrix MeasureTheory ProbabilityTheory

theorem map_std (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map (toEuclideanCLM (𝕜 := ℝ) B)
      = multivariateGaussian 0 (B * Bᵀ) := by
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp
  · ext u v
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      covarianceBilin_multivariateGaussian]
    · rw [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← map_mul, inner_toEuclideanCLM]
      simp [Matrix.star_eq_conjTranspose]
    · have := posSemidef_self_mul_conjTranspose B
      simpa using this

theorem pre (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (s : Set (EuclideanSpace ℝ (Fin k)))
    (hs : MeasurableSet s) :
    Measure.pi (fun _ : Fin k => gaussianReal 0 1) ((fun x => WithLp.toLp 2 (B *ᵥ x)) ⁻¹' s)
      = multivariateGaussian 0 (B * Bᵀ) s := by
  rw [← map_std, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) hs]
  rfl

theorem bridge_eq (n : ℕ) (μ σ : ℝ) (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k
      = (OMA.S_mo_261275.bridgeMatrix n σ *ᵥ x) k := by
  unfold OMA.S_mo_261275.bridge OMA.S_mo_261275.bridgeMatrix
  simp only [mulVec, dotProduct]
  set c : ℝ := ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) with hc
  set e : Fin (n+1) → ℝ := fun i => if i ≤ k then 1 else 0 with he
  have h1 : ∑ i, e i = (k.val : ℝ) + 1 := by
    simp only [he, Finset.sum_boole]
    have : (Finset.univ.filter (fun i : Fin (n+1) => i ≤ k)) = Finset.Iic k := by
      ext i; simp
    rw [this, Fin.card_Iic]; push_cast; ring
  have hL1 : (∑ i, if i ≤ k then μ + σ * x i else 0) = μ * ∑ i, e i + σ * ∑ i, e i * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [he]; split_ifs <;> ring
  have hL2 : (∑ i, (μ + σ * x i)) = ((n + 1 : ℕ) : ℝ) * μ + σ * ∑ i, x i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp
  have hR : (∑ i, σ * ((if i ≤ k then 1 else 0) - c) * x i)
      = σ * ∑ i, e i * x i - σ * c * ∑ i, x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [he]; ring
  rw [hL1, hL2, hR, h1]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [hc]
  field_simp
  ring

end OMA.P261275

open Matrix MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_261275.main := by
  intro n μ σ a P A G
  have hms : ∀ b : ℝ, MeasurableSet {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ b} := by
    intro b
    have : {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ b} = ⋂ k, {z | z k ≤ b} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  constructor
  · have hset : {x : Fin (n+1) → ℝ | ∀ k, OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k ≤ a}
        = (fun x => WithLp.toLp 2 (A *ᵥ x)) ⁻¹' {z | ∀ k, z k ≤ a} := by
      ext x; simp [OMA.P261275.bridge_eq, A]
    rw [hset]
    exact OMA.P261275.pre (n+1) A _ (hms a)
  · have hset : {x : Fin (n+1) → ℝ | ∀ k, a ≤ OMA.S_mo_261275.bridge n (fun i => μ + σ * x i) k}
        = (fun x => WithLp.toLp 2 ((-A) *ᵥ x)) ⁻¹' {z | ∀ k, z k ≤ -a} := by
      ext x; simp [OMA.P261275.bridge_eq, A, neg_mulVec]
    rw [hset, OMA.P261275.pre (n+1) (-A) _ (hms (-a))]
    simp [G]

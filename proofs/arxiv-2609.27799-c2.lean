import OMAStatements.S_arxiv_2609_27799_c2
open OMA.S_arxiv_2609_27799_c2 Filter Topology
open scoped NNReal

namespace ConifoldFlags

private theorem zeroNormal {F : ℝ≥0 → ℝ≥0 → Cone} {θj : B}
    (r : FaceReg F θj) : (r.reg (F 0 0) θ₂).1 = 0 := by
  have h : Tendsto (fun t => (r.reg (F 0 t) θ₂).1) (𝓝[>] (0 : ℝ≥0))
      (𝓝 ((r.reg (F 0 0) θ₂).1)) :=
    (r.cont θ₂).continuousWithinAt
  have h₀ : Tendsto (fun t => (r.reg (F 0 t) θ₂).1) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨u, _, _, hu⟩ := r.normal t ht
    simp [hu, logCoeff]
  exact tendsto_nhds_unique h h₀

private theorem coefficients {F : ℝ≥0 → ℝ≥0 → Cone} {θj : B}
    (r : FaceReg F θj) (e : EdgeScale) (a b c : ℝ) :
    along r e (a,b,c) 0 =
      a + b * (r.reg (F 0 0) θ₃).1 + c * (r.reg (F 0 0) θ₄).1 := by
  have hv : (a,b,c) = a • θ₁ + b • θ₃ + c • θ₄ := by
    simp [θ₁, θ₃, θ₄, Prod.smul_mk, Prod.mk_add_mk]
  rw [hv]
  simp [along, logCoeff, map_add, map_smul, r.first]

end ConifoldFlags

open ConifoldFlags in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799_c2.main := by
  intro r q e f
  have hr := zeroNormal r
  have hq := zeroNormal q
  simp [θ₂, r.first, r.second] at hr
  simp [θ₂, q.first, q.second] at hq
  have H : ∀ v : B, along q f v 0 - along r e v 0 = v.2.1 - v.2.2 := by
    rintro ⟨a,b,c⟩
    rw [coefficients, coefficients]
    simp [r.second, q.second, sub_eq_zero.mp hr, sub_eq_zero.mp hq]
  refine ⟨H, ?_⟩
  intro heq
  have h := H θ₃
  rw [heq] at h
  simp [θ₃] at h

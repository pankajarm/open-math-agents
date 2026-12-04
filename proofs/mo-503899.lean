import OMAStatements.S_mo_503899
import Mathlib

namespace W290

lemma gen_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A) (c : ℝ) (hc : 0 ≤ c) (x : A)
    (hx : x ∈ AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z}) :
    c • x ∈ AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    apply AddSubmonoid.subset_closure
    refine ⟨Real.sqrt c • z, L.smul_mem hz _, ?_⟩
    rw [map_smul, smul_mul_smul_comm, Real.mul_self_sqrt hc]
  | zero => simp
  | add y w _ _ hy hw => rw [smul_add]; exact add_mem hy hw

lemma cone_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A) (c : ℝ) (hc : 0 ≤ c) (x : A)
    (hx : x ∈ OMA.S_mo_503899.reflectionCone θ L) :
    c • x ∈ OMA.S_mo_503899.reflectionCone θ L := by
  unfold OMA.S_mo_503899.reflectionCone at *
  have hcont : Continuous (fun y : A => c • y) := continuous_const_smul c
  have := image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩
  refine closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  exact gen_smul θ L c hc y hy

lemma cone_map {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A) (K : A →⋆ₐ[ℝ] A) (hK : Continuous K)
    (hL : ∀ z, z ∈ L → K z ∈ L) (hθ : ∀ z, z ∈ L → K (θ z) = θ (K z)) (x : A)
    (hx : x ∈ OMA.S_mo_503899.reflectionCone θ L) :
    K x ∈ OMA.S_mo_503899.reflectionCone θ L := by
  unfold OMA.S_mo_503899.reflectionCone at *
  have := image_closure_subset_closure_image hK ⟨x, hx, rfl⟩
  refine closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  induction hy using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    apply AddSubmonoid.subset_closure
    exact ⟨K z, hL z hz, by rw [map_mul, hθ z hz]⟩
  | zero => simp
  | add y w _ _ hy hw => rw [map_add]; exact add_mem hy hw

end W290

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hK hL hθ hw _ x hx
  let M := (AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z}).topologicalClosure
  have hM : ∀ y, y ∈ OMA.S_mo_503899.reflectionCone θ L ↔ y ∈ M := fun y => Iff.rfl
  rw [hM]
  refine AddSubmonoid.sum_mem M fun i _ => ?_
  rw [← hM]
  exact W290.cone_smul θ L (w i) (hw i) _ (W290.cone_map θ L (K i) (hK i) (hL i) (hθ i) x hx)

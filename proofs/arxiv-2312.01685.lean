import OMAStatements.S_arxiv_2312_01685
import Mathlib

namespace OMA.W215

lemma key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (A : H →L[ℝ] H)
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (c : ℝ) (hK : ∀ x ∈ K, A x = c • x) (v w : H) :
    inner ℝ (K.starProjection (A v)) w = c * inner ℝ (K.starProjection v) w := by
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right K v w]
  have h1 : inner ℝ (A v) (K.starProjection w) = inner ℝ v (A (K.starProjection w)) := hA v _
  rw [h1, hK _ (Submodule.starProjection_apply_mem K w), inner_smul_right]

end OMA.W215

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_01685.main := by
  intro H _ _ _ A μ hA hμ
  unfold OMA.S_arxiv_2312_01685.eigenspaceProjection
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, inner_smul_left]
  rw [OMA.W215.key _ A hA μ⁻¹]
  · simp [hμ.ne']
  · intro x hx
    simpa [sub_eq_zero] using hx


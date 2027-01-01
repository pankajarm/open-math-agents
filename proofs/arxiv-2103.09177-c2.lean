import OMAStatements.S_arxiv_2103_09177_c2
import Mathlib

namespace W5_09177

open Matrix

theorem minnorm {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (u : Fin n → ℝ)
    (θ : Fin d → ℝ) (hu : X *ᵥ (Xᵀ *ᵥ u) = y) (hθ : X *ᵥ θ = y) :
    (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) ≤ θ ⬝ᵥ θ ∧
      ((Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) = θ ⬝ᵥ θ → θ = Xᵀ *ᵥ u) := by
  set p := Xᵀ *ᵥ u
  set w := θ - p
  have hw : X *ᵥ w = 0 := by simp [w, mulVec_sub, hu, hθ]
  have horth : p ⬝ᵥ w = 0 := by
    simp only [p]
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hw,
      dotProduct_zero]
  have hθw : θ = p + w := by simp [w]
  have hexp : θ ⬝ᵥ θ = p ⬝ᵥ p + w ⬝ᵥ w := by
    rw [hθw, add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm w p, horth]
    ring
  have hnn : 0 ≤ w ⬝ᵥ w := dotProduct_self_star_nonneg w
  refine ⟨by linarith, fun h => ?_⟩
  have h0 : w ⬝ᵥ w = 0 := by linarith
  rw [dotProduct_self_eq_zero] at h0
  rw [hθw, h0, add_zero]

end W5_09177

open OMA.S_arxiv_2103_09177_c2 W5_09177 Matrix Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177_c2.main := by
  intro n d X y η
  have hrow : ∀ t, ∃ u : Fin n → ℝ, gd X y η t = Xᵀ *ᵥ u := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp [gd]⟩
    | succ t ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u - η • (X *ᵥ gd X y η t - y), ?_⟩
      simp only [gd, mulVec_sub, mulVec_smul, hu]
  refine ⟨hrow, fun u θ hu hθ => minnorm X y u θ hu hθ, ?_⟩
  intro θinf hlim hinf θ hθ
  let R : Submodule ℝ (Fin d → ℝ) := LinearMap.range (Matrix.mulVecLin Xᵀ)
  have hclosed : IsClosed (R : Set (Fin d → ℝ)) := R.closed_of_finiteDimensional
  have hmem : θinf ∈ R := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    obtain ⟨u, hu⟩ := hrow t
    exact ⟨u, by rw [hu]; rfl⟩
  obtain ⟨u, hu⟩ := hmem
  have hu' : Xᵀ *ᵥ u = θinf := hu
  rw [← hu'] at hinf ⊢
  exact (minnorm X y u θ hinf hθ).1

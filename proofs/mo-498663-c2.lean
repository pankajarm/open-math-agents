import OMAStatements.S_mo_498663_c2
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix OMA.S_mo_498663_c2
open scoped Kronecker

private lemma traceBound {d : Type} [Fintype d] [DecidableEq d] {V : Matrix d d ℂ}
    (hV : V ∈ unitaryGroup d ℂ) : ‖V.trace‖ ≤ (Fintype.card d : ℝ) := by
  calc
    ‖V.trace‖ = ‖∑ i, V i i‖ := rfl
    _ ≤ ∑ i, ‖V i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : d, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hV i i
    _ = _ := by simp

private lemma scaleDefect {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    (X : Matrix ι ι ℂ) {V : Matrix d d ℂ} (hV : V ∈ unitaryGroup d ℂ) :
    defect (X ⊗ₖ V) = defect X * Fintype.card d := by
  have hv : Vᴴ * V = 1 := hV.1
  unfold defect
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hv, trace_kronecker, trace_one, norm_mul]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_498663_c2.main := by
  intro G d _ _ _ _ σ P h1 hu hm approx S ε hε
  obtain ⟨ι, fi, ni, dec, U, u1, uu, ut, ud⟩ := approx S ε hε
  let W (g : G) := U g ⊗ₖ P g
  refine ⟨ι × d, inferInstance, inferInstance, inferInstance, W, ?_, ?_, ?_, ?_⟩
  · unfold W
    rw [u1, h1, one_kronecker_one]
  · intro g
    exact kronecker_mem_unitary (uu g) (hu g)
  · intro g hg hne
    unfold W
    rw [trace_kronecker, norm_mul, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul (ut g hg hne) (traceBound (hu g)) (norm_nonneg _)
      (mul_nonneg hε.le (Nat.cast_nonneg _))
  · intro g hg h hh
    have e : W g * W h - σ g h • W (g * h) =
        (U g * U h - U (g * h)) ⊗ₖ (P g * P h) := by
      unfold W
      rw [← mul_kronecker_mul]
      have t (A B : Matrix ι ι ℂ) (V : Matrix d d ℂ) :
          (A - B) ⊗ₖ V = A ⊗ₖ V - B ⊗ₖ V := by
        ext ⟨i, j⟩ ⟨k, l⟩
        simp only [Matrix.sub_apply, kronecker_apply, sub_mul]
      rw [t, hm, kronecker_smul, kronecker_smul]
    rw [e, scaleDefect _ ((unitaryGroup d ℂ).mul_mem (hu g) (hu h)),
      Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [one_smul] using ud g hg h hh

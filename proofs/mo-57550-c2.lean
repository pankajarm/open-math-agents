import OMAStatements.S_mo_57550_c2
import Mathlib

open Matrix OMA.S_mo_57550_c2

theorem OMA.solution : type_of% @OMA.S_mo_57550_c2.main := by
  have hK : IsCompact {R : Three | rotation R} := by
    have hcl : IsClosed {R : Three | rotation R} :=
      (isClosed_eq ((continuous_id.matrix_transpose).matrix_mul continuous_id) continuous_const).inter
        (isClosed_eq continuous_id.matrix_det continuous_const)
    have hbox : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 =>
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have key : ∀ R : Three, rotation R → ∀ i j, -1 ≤ R i j ∧ R i j ≤ 1 := by
      intro R hR i j
      have h0 : ((Rᵀ * R : Three) j j) = (1 : Three) j j := congrFun (congrFun hR.1 j) j
      have h : R 0 j * R 0 j + R 1 j * R 1 j + R 2 j * R 2 j = 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h0
        simpa [Matrix.transpose_apply] using h0
      fin_cases i <;> simp <;> constructor <;>
        nlinarith [sq_nonneg (R 0 j), sq_nonneg (R 1 j), sq_nonneg (R 2 j)]
    refine hbox.of_isClosed_subset hcl ?_
    intro R hR
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact key R hR
  refine ⟨hK, ?_⟩
  intro m n A v
  let Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hB : Continuous (blockProduct A v) := by
    show Continuous fun R : Three => fun t j => ∑ a, A t (j, a) * (∑ b, R a b * v j b)
    fun_prop
  have hobj : Continuous (objective A v) := by
    show Continuous fun R => ‖Φ (blockProduct A v R)‖
    exact continuous_norm.comp (hΦ.comp hB)
  have h1 : (1 : Three) ∈ {R : Three | rotation R} := by
    show (1 : Three)ᵀ * 1 = 1 ∧ (1 : Three).det = 1
    simp
  obtain ⟨R, hR, hmax⟩ := hK.exists_isMaxOn ⟨1, h1⟩ hobj.continuousOn
  exact ⟨R, hR, fun S hS => hmax hS⟩

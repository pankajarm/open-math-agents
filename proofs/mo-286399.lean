import OMAStatements.S_mo_286399
import Mathlib

namespace W238A

open Matrix

theorem rz_mem (t : ℝ) : !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1] ∈
    Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp
    nlinarith

theorem ry_mem (t : ℝ) : !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t] ∈
    Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp
    nlinarith

theorem rx_mem (t : ℝ) : !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] ∈
    Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp
    nlinarith

theorem rx_cont : Continuous (fun t : ℝ =>
    !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem rx_zero : !![1, 0, 0; 0, Real.cos 0, -Real.sin 0; 0, Real.sin 0, Real.cos 0] =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

theorem euler_entries (a b c : ℝ) :
    let M := !![Real.cos a, -Real.sin a, 0; Real.sin a, Real.cos a, 0; 0, 0, 1] *
      !![Real.cos b, 0, Real.sin b; 0, 1, 0; -Real.sin b, 0, Real.cos b] *
      !![Real.cos c, -Real.sin c, 0; Real.sin c, Real.cos c, 0; 0, 0, 1]
    M 0 2 = Real.cos a * Real.sin b ∧ M 1 2 = Real.sin a * Real.sin b := by
  intro M
  simp [M, Matrix.mul_apply, Fin.sum_univ_three]

end W238A

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz Ry euler SO
  have hmem : ∀ a, euler a ∈ SO := by
    intro a
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (W238A.rz_mem _) (W238A.ry_mem _))
      (W238A.rz_mem _)
  refine ⟨hmem, fun R => 1 + R 0 2 ^ 2 - R 1 2 ^ 2, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro R hR
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      ((Matrix.mem_specialOrthogonalGroup_iff).mp hR).1
    have h11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h11
    show 0 ≤ 1 + R 0 2 ^ 2 - R 1 2 ^ 2
    nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 0 2)]
  · have hval : ∀ a : ℝ × ℝ × ℝ, (fun R : Matrix (Fin 3) (Fin 3) ℝ =>
        1 + R 0 2 ^ 2 - R 1 2 ^ 2) (euler a) =
        1 + Real.sin a.2.1 ^ 2 * (Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2) := by
      intro a
      obtain ⟨h1, h2⟩ := W238A.euler_entries a.1 a.2.1 a.2.2
      have e1 : (euler a) 0 2 = Real.cos a.1 * Real.sin a.2.1 := h1
      have e2 : (euler a) 1 2 = Real.sin a.1 * Real.sin a.2.1 := h2
      show 1 + (euler a) 0 2 ^ 2 - (euler a) 1 2 ^ 2 = _
      rw [e1, e2]; ring
    have hev : ∀ᶠ a in nhds (0 : ℝ × ℝ × ℝ), (3 / 4 : ℝ) < Real.cos a.1 := by
      have hc : Continuous (fun a : ℝ × ℝ × ℝ => Real.cos a.1) := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simp; norm_num))
    filter_upwards [hev] with a ha
    show (fun R : Matrix (Fin 3) (Fin 3) ℝ => 1 + R 0 2 ^ 2 - R 1 2 ^ 2) (euler 0) ≤
      (fun R : Matrix (Fin 3) (Fin 3) ℝ => 1 + R 0 2 ^ 2 - R 1 2 ^ 2) (euler a)
    rw [hval, hval]
    have hs := Real.sin_sq_add_cos_sq a.1
    have : 0 ≤ Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 := by nlinarith
    simp
    positivity
  · intro h
    have ht : Filter.Tendsto (fun t : ℝ =>
        !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t])
        (nhds 0) (nhdsWithin 1 SO) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun t => W238A.rx_mem t⟩
      have := W238A.rx_cont.tendsto 0
      rwa [W238A.rx_zero] at this
    have h2 := ht.eventually h
    obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp h2
    set y : ℝ := min (ε / 2) 1 with hy
    have hy0 : 0 < y := lt_min (by linarith) one_pos
    have hy1 : y ≤ 1 := min_le_right _ _
    have hyd : dist y 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsin : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_gt_three])
    have := hP hyd
    simp [Matrix.one_apply] at this
    nlinarith

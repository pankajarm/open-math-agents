import OMAStatements.S_mo_499531_c2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_499531_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_499531_c2.main := by
  constructor
  · intro d G U
    have law : (Uᵀ * G * U).det = U.det^2 * G.det := by
      rw [det_mul, det_mul, det_transpose]
      ring
    refine ⟨law, ?_⟩
    rintro (h|h) <;> rw [law,h] <;> ring
  intro a b c ha hd B
  rw [gram, det_fin_two_of] at hd
  let R := Real.sqrt (2*|B| * a)
  obtain ⟨n, hn⟩ := exists_nat_gt ((R-b)/a)
  let u := b + n*a
  let v := c + 2*n*b + (n : ℝ)^2*a
  have hu : R < u := by
    unfold u
    linarith [(div_lt_iff₀ ha).mp hn]
  have hv : 2*|B| < v := by
    have hsq := pow_lt_pow_left₀ hu (show 0 ≤ R from Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    have hR : R^2 = 2*|B| * a := Real.sq_sqrt (by positivity)
    apply lt_of_mul_lt_mul_right _ ha.le
    unfold v
    unfold u at hsq
    nlinarith
  let z := Real.sqrt ((a-v)^2 + 4*u^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = (a-v)^2 + 4*u^2 := Real.sq_sqrt (by positivity)
  let l := (a+v+z)/2
  let m := (a+v-z)/2
  have hl : |B| < l := by unfold l; linarith
  have hsum : l+m = a+v := by unfold l m; ring
  have hprod : l*m = a*v-u^2 := by
    unfold l m
    nlinarith
  have hdet : a*v-u^2 = a*c-b*b := by unfold v u; ring
  have hm : 0 < m := pos_of_mul_pos_right (hd.trans_eq (hprod.trans hdet).symm)
    ((abs_nonneg B).trans hl.le)
  refine ⟨n, l, m, ?_, (le_abs_self B).trans_lt hl, hm, ?_, ?_, ?_⟩
  · rw [det_fin_two_of]
    ring
  · unfold m l
    linarith
  · intro t
    simp [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, gram]
    have hs := congrArg (fun r : ℝ => t*r) hsum
    have hp := hprod.trans hdet
    unfold v at hs
    linear_combination hs - hp
  · rw [gram, det_fin_two_of]
    exact hprod.trans hdet

import OMAStatements.S_arxiv_1910_07739_c2

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07739_c2.main := by
  intro R κ _ _ _ red F D P b r a h c d w v hf hs ha hr hw _ hd z hz hb hroot
  have hn := pow_ne_zero h (sub_ne_zero.mpr hb)
  rw [hf, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hroot
  have hD := (mul_eq_zero.mp hroot).resolve_left hn
  have hv := congrArg (fun Q : R[X] => Q.eval z) hs
  change (D.comp (C r * X)).eval z = (C a * P).eval z at hv
  rw [eval_comp, eval_mul, eval_C, eval_X, hD, eval_mul, eval_C] at hv
  have hP := (mul_eq_zero.mp hv.symm).resolve_left ha
  have hW : (C w * X^c).eval (red z) ≠ 0 := by
    rw [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero hw (pow_ne_zero _ hz)
  have hV : (X^d + C v).eval (red z) = 0 := by
    have h₁ : (P.map red).eval (red z) = 0 := by
      rw [eval_map_apply, hP, _root_.map_zero]
    rw [hr, eval_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hW
  have hp : (derivative P).eval z ≠ 0 := by
    have hm : (derivative (P.map red)).eval (red z) ≠ 0 := by
      rw [hr, derivative_mul, eval_add, eval_mul, hV, mul_zero, zero_add, eval_mul]
      apply mul_ne_zero hW
      rw [_root_.map_add, derivative_C, add_zero, derivative_X_pow,
        eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero hd (pow_ne_zero _ hz)
    intro he
    apply hm
    rw [derivative_map, eval_map_apply, he, _root_.map_zero]
  have hD' : (derivative D).eval (r*z) ≠ 0 := by
    have diff := congrArg (fun Q : R[X] => (derivative Q).eval z) hs
    change (derivative (D.comp (C r * X))).eval z = (derivative (C a * P)).eval z at diff
    rw [derivative_comp, derivative_C_mul_X, derivative_C_mul, eval_mul, eval_C,
      eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C] at diff
    intro he
    rw [he, mul_zero] at diff
    exact mul_ne_zero ha hp diff.symm
  rw [hf, derivative_mul, eval_add, eval_mul, hD, mul_zero, zero_add, eval_mul,
    eval_pow, eval_sub, eval_X, eval_C]
  exact mul_ne_zero hn hD'

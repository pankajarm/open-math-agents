import OMAStatements.S_arxiv_2103_14143_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2103_14143_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14143_c2.main := by
  intro X n ε q r H u v w hn he hq hroot hr hh sol hmax
  have neg (x : X) : L n ε (r x) (B ε (r x) (H x))
      (V ε q (r x) (H x)) (W ε q (r x) (H x)) < 0 := by
    have hp := add_pos_of_pos_of_nonneg he (sq_nonneg (r x))
    calc
      _ = ((2*n+2)*q + 2 + 4*q^2)*(r x)^3*(ε+(r x)^2)^2*H x -
          (4*q^2*ε*(r x)^3*(ε+(r x)^2)*H x) := by unfold L B V W; ring
      _ < 0 := by
        rw [hroot, zero_mul, zero_mul, zero_mul, zero_sub]
        exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos (mul_pos
          (mul_pos (by norm_num) (sq_pos_of_ne_zero hq.ne)) he) (pow_pos (hr x) 3)) hp) (hh x))
  intro x
  refine ⟨neg x, le_of_not_gt ?_⟩
  intro hx
  obtain ⟨z, hu, hv, hw⟩ := hmax ⟨x,hx⟩
  have hz := sol z
  have hz' := neg z
  rw [hv] at hz
  unfold L at hz hz'
  have ht := mul_le_mul_of_nonneg_left hw (sq_nonneg (r z))
  have ha := mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt ht
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hu (r z * V ε q (r z) (H z))) (sub_pos.mpr hn)))
    (add_pos_of_pos_of_nonneg he (sq_nonneg (r z)))
  linarith only [ha,hz,hz']

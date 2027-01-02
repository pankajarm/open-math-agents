import OMAStatements.S_mo_179654_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_179654_c2

private noncomputable def profile (t : ℝ) := if 1 < t then -(t-1)^2 else 0
private noncomputable def speed (t : ℝ) := if 1 < t then -2*(t-1) else 0

private theorem time_slope (t : ℝ) : slope profile t (speed t) := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro h hh
  have hb : h^2 ≤ ε*|h| := by
    simpa [sq_abs, ← pow_two] using mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  apply le_trans _ hb
  rw [abs_le]
  unfold profile speed
  by_cases ht : 1 < t
  · rw [if_pos ht, if_pos ht]
    by_cases hu : 1 < t+h
    · rw [if_pos hu]
      constructor <;> nlinarith [sq_nonneg h]
    · rw [if_neg hu]
      constructor <;> nlinarith [sq_nonneg (t+h-1), sq_nonneg h,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le)
          (sub_nonpos.mpr (not_lt.mp hu))]
  · rw [if_neg ht, if_neg ht]
    by_cases hu : 1 < t+h
    · rw [if_pos hu]
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hu.le)
        (show t+h-1 ≤ h by linarith) 2
      constructor <;> nlinarith [sq_nonneg (t+h-1), sq_nonneg h]
    · rw [if_neg hu]
      constructor <;> nlinarith [sq_nonneg h]

private theorem flat_slope (c x : ℝ) : slope (fun _ => c) x 0 := by
  intro ε he
  refine ⟨ε,he,fun h _ => ?_⟩
  simpa using mul_nonneg he.le (abs_nonneg h)

theorem OMA.solution : type_of% @OMA.S_mo_179654_c2.main := by
  refine ⟨fun t _ => profile t, fun t _ => speed t, fun _ _ => 0,
    fun _ _ => 0, ?_, ?_, ?_, ?_⟩
  · intro t x
    refine ⟨time_slope t, flat_slope _ _, flat_slope _ _, ?_⟩
    change speed t - 0 ≤ 0
    unfold speed
    split <;> linarith
  · intro t x ht
    exact if_neg (not_lt.mpr ht)
  · intro t x ht
    simp only [profile, if_pos ht]
    exact neg_lt_zero.mpr (pow_pos (sub_pos.mpr ht) 2)
  · norm_num [profile]

import OMAStatements.S_arxiv_2208_11952_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_2208_11952_c2

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11952_c2.main := by
  intro J I C L s m ν l δ compare hs hm hd hν cov loc w K X ci si ai wi li sqi
  have c0 : 0 ≤ C 0 := (abs_nonneg _).trans (cov 0)
  have vn : 0 < ν := by rw [hν]; exact add_pos_of_pos_of_nonneg hs (mul_nonneg hm c0)
  have interval (x : ℝ) : s ≤ ν-m*C x ∧ ν-m*C x ≤ ν+m*C 0 := by
    obtain ⟨a,b⟩ := abs_le.mp (cov x)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b hm, mul_le_mul_of_nonneg_left a hm]
  have pt (x : ℝ) :
      m*(C x)^2 ≤ (ν+m*C 0)*(ν*w x-C x) ∧ s*(ν*w x-C x) ≤ m*(C x)^2 := by
    obtain ⟨a,b⟩ := interval x
    have den : 0 < ν-m*C x := hs.trans_le a
    have id : (ν-m*C x)*(ν*w x-C x) = m*(C x)^2 := by
      unfold w
      field_simp
      ring
    have z : 0 ≤ ν*w x-C x := by
      apply nonneg_of_mul_nonneg_right _ den
      rw [id]
      exact mul_nonneg hm (sq_nonneg _)
    rw [← id]
    exact ⟨mul_le_mul_of_nonneg_right b z, mul_le_mul_of_nonneg_right a z⟩
  have low : m*J (fun x => (C x)^2) ≤ (ν+m*C 0)*(K-J C) := by
    have a := compare _ _ _ si ci wi m (ν+m*C 0) ((ν+m*C 0)*ν)
      (fun x => by linarith [(pt x).1])
    unfold K
    linarith
  have high : s*(K-J C) ≤ m*J (fun x => (C x)^2) := by
    have a := compare _ _ _ wi ci si (s*ν) (-s) m (fun x => by linarith [(pt x).2])
    unfold K
    linarith
  refine ⟨low,high,?_,?_⟩
  · constructor
    · intro h
      exact pos_of_mul_pos_left ((mul_pos hs (sub_pos.mpr h)).trans_le high) sqi.le
    · intro h
      exact sub_pos.mp (pos_of_mul_pos_right ((mul_pos h sqi).trans_le low)
        (by nlinarith [mul_nonneg hm c0]))
  · have p (x : ℝ) : |s*(w x*L x-l*w x)| ≤ δ*|C x| := by
      by_cases z : C x = 0
      · simp [w,z]
      have den : 0 < ν-m*C x := hs.trans_le (interval x).1
      have q : s*|w x| ≤ |C x| := by
        unfold w
        rw [abs_div, abs_of_pos den, ← mul_div_assoc, div_le_iff₀ den, mul_comm s]
        exact mul_le_mul_of_nonneg_left (interval x).1 (abs_nonneg _)
      rw [show s*(w x*L x-l*w x) = (L x-l)*(s*w x) by ring,abs_mul, abs_mul s, abs_of_pos hs]
      exact mul_le_mul (loc x z) q (mul_nonneg hs.le (abs_nonneg _)) hd
    have lo := compare _ _ _ li wi ai (-s) (s*l) δ (fun x => by linarith [(abs_le.mp (p x)).1])
    have up := compare _ _ _ li wi ai s (-(s*l)) δ (fun x => by linarith [(abs_le.mp (p x)).2])
    rw [← abs_of_pos hs, ← abs_mul, abs_le]
    unfold K X
    constructor <;> linarith [mul_le_mul_of_nonneg_left lo vn.le, mul_le_mul_of_nonneg_left up vn.le]

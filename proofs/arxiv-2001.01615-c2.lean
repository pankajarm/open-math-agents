import OMAStatements.S_arxiv_2001_01615_c2
import Mathlib

namespace Wd01B

open OMA.S_arxiv_2001_01615_c2

lemma cut_eq (L s h : ℝ) (hs : 0 < s) (hsL : s < L) (hh : 0 < h) :
    cutRatio h (s * h) ((L - s) * h) = 1 / min s (L - s) := by
  unfold cutRatio
  rcases le_total s (L - s) with h1 | h1
  · rw [min_eq_left h1, min_eq_left (mul_le_mul_of_nonneg_right h1 hh.le)]
    field_simp
  · rw [min_eq_right h1, min_eq_right (mul_le_mul_of_nonneg_right h1 hh.le)]
    have : 0 < L - s := by linarith
    field_simp

lemma cut_bound (L s : ℝ) (hs : 0 < s) (hsL : s < L) :
    2 / L ≤ 1 / min s (L - s) ∧ (1 / min s (L - s) = 2 / L ↔ s = L / 2) := by
  have hL : 0 < L := by linarith
  have hm : 0 < min s (L - s) := lt_min hs (by linarith)
  have hle : min s (L - s) ≤ L / 2 := by
    rcases le_total s (L - s) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hL hm]; linarith
  · constructor
    · intro h
      rw [div_eq_div_iff hm.ne' hL.ne'] at h
      rcases le_total s (L - s) with h1 | h1
      · rw [min_eq_left h1] at h; linarith
      · rw [min_eq_right h1] at h; linarith
    · intro h
      subst h
      have : L - L / 2 = L / 2 := by ring
      rw [this, min_self]
      field_simp

lemma step_gt (e : ℝ) (he : 2 < e) : step e = e / 2 := by
  unfold step
  apply max_eq_left
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

lemma iter_aux : ∀ N : ℕ, ∀ e : ℝ, 1 ≤ e → e ≤ 2 ^ (N + 1) → ∃ n : ℕ, step^[n] e ≤ 2 := by
  intro N
  induction N with
  | zero => intro e _ h; exact ⟨0, by simpa using h⟩
  | succ N ih =>
    intro e he1 he2
    by_cases h : e ≤ 2
    · exact ⟨0, by simpa using h⟩
    · push_neg at h
      obtain ⟨n, hn⟩ := ih (e / 2) (by linarith) (by rw [pow_succ] at he2; linarith)
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, step_gt e h]
      exact hn

end Wd01B

open OMA.S_arxiv_2001_01615_c2 Wd01B in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615_c2.main := by
  intro a b hb hab
  have ha : 0 < a := lt_of_lt_of_le hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsa
    rw [cut_eq a s b hs hsa hb]
    exact cut_bound a s hs hsa
  · intro y hy hyb
    rw [cut_eq b y a hy hyb ha]
    refine le_trans ?_ (cut_bound b y hy hyb).1
    rw [div_le_div_iff₀ ha hb]; linarith
  · have h1 : ecc a b = a / b := by
      unfold ecc
      apply max_eq_left
      rw [div_le_div_iff₀ ha hb]; nlinarith
    rw [h1]
    unfold ecc step
    congr 1
    · ring
    · field_simp
  · intro e he1 he2
    have hs : step e = 2 / e := by
      unfold step
      apply max_eq_right
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hlo : 1 ≤ 2 / e := by rw [le_div_iff₀ (by linarith)]; linarith
    have hhi : 2 / e ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨hs ▸ hlo, hs ▸ hhi, ?_⟩
    rw [hs]
    unfold step
    have hpos : 0 < e := by linarith
    have : 2 / (2 / e) = e := by field_simp
    rw [this]
    apply max_eq_right
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · intro e he
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt e (by norm_num : (1 : ℝ) < 2)
    refine iter_aux N e he ?_
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]

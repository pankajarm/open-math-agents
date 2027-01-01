import OMAStatements.S_arxiv_2505_22556_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2505_22556_c2

namespace LightSquare

private def Good (n : ℕ) (u v : ℝ) : Prop :=
  |v| ≤ 1 ∧ 0 ≤ u * v ∧ ((n : ℝ) + 1) * |u - v| ≤ 1 ∧ (0 < n → v ≠ 0)

private lemma lower {x u v : ℝ} {m : ℤ} (hx : 0 < x) (h1 : x < 1)
    (hu : |u| < 1) (hv : |v| ≤ 1) (hs : 0 ≤ u * v)
    (h : x * (m + u) = 1) : 1 ≤ (m : ℝ) + v := by
  have ht : 1 < (m : ℝ) + u := by
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle hx.le]
  have hm : (0 : ℤ) < m := by
    have : 0 < (m : ℝ) := by linarith [(abs_lt.mp hu).2]
    exact_mod_cast this
  by_cases hme : m = 1
  · subst m
    rw [Int.cast_one] at ht ⊢
    have hp : 0 ≤ v := nonneg_of_mul_nonneg_right hs (by linarith : 0 < u)
    linarith
  · have hm2 : (2 : ℤ) ≤ m := by omega
    have hmr : 2 ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith [(abs_le.mp hv).1]

private lemma contract {x y : ℝ} (hx : |x| < 1) (hy : |y| ≤ 1)
    (hxy : 0 ≤ x * y) : |x| * |y| + |x-y| ≤ 1 := by
  rw [← abs_mul, abs_of_nonneg hxy, add_comm, ← le_sub_iff_add_le, abs_le]
  obtain ⟨hxm, hxp⟩ := abs_lt.mp hx
  obtain ⟨hym, hyp⟩ := abs_le.mp hy
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + x) (by linarith : 0 ≤ 1 - y)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x) (by linarith : 0 ≤ 1 + y)]

private lemma step {n : ℕ} {x u v : ℝ} (m : ℤ) (hx : |x| < 1) (hu : |u| < 1)
    (h : x * (m + u) = 1) (hv : Good n u v) : Good (n+1) x ((m : ℝ) + v)⁻¹ := by
  obtain ⟨hv', hs, hb, _⟩ := hv
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hd : 1 ≤ |(m : ℝ) + v| ∧ 0 ≤ x * ((m : ℝ) + v)⁻¹ := by
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · have hn' : 1 ≤ ((-m : ℤ) : ℝ) + -v := by
        apply lower (x := -x) (u := -u) (neg_pos.mpr hn) (by linarith [(abs_lt.mp hx).1])
        · rwa [abs_neg]
        · rwa [abs_neg]
        · rwa [neg_mul_neg]
        · rw [Int.cast_neg, ← neg_add, neg_mul_neg, h]
      rw [Int.cast_neg] at hn'
      have hm : (m : ℝ) + v ≤ 0 := by linarith
      exact ⟨by rw [abs_of_nonpos hm]; linarith,
        mul_nonneg_of_nonpos_of_nonpos hn.le (inv_nonpos.mpr hm)⟩
    · have he := lower hp (abs_lt.mp hx).2 hu hv' hs h
      have hm : 0 ≤ (m : ℝ) + v := by linarith
      exact ⟨by rwa [abs_of_nonneg hm], mul_nonneg hp.le (inv_nonneg.mpr hm)⟩
  let y := ((m : ℝ) + v)⁻¹
  have hy : |y| ≤ 1 := by
    unfold y
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hd.1
  have hnz : (m : ℝ) + v ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hd.1)
  refine ⟨hy, hd.2, ?_, fun _ => inv_ne_zero hnz⟩
  have h' : y * (m + v) = 1 := inv_mul_cancel₀ hnz
  have herr : x - y = x * y * (v - u) := by
    calc
      _ = x * (y * (m + v)) - y * (x * (m + u)) := by rw [h', h]; ring
      _ = _ := by ring
  have hc := contract hx hy hd.2
  have hh : ((n : ℝ) + 1) * |x - y| ≤ |x| * |y| := by
    rw [herr, abs_mul, abs_mul, abs_sub_comm v u, mul_left_comm]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb
  change (((n + 1 : ℕ) : ℝ) + 1) * |x - y| ≤ 1
  rw [Nat.cast_add, Nat.cast_one]
  linarith

private lemma small {a : ℕ → ℤ × ℤ} {x : ℕ → Bool → ℝ}
    (h : squareOrbit a x) (i : ℕ) (b : Bool) : |x i b| < 1 := by
  have hp : 0 < |x i (!b)| := abs_pos.mpr (left_ne_zero_of_mul_eq_one ((h i).2 (!b)))
  cases b <;> simp only [Bool.not_true, Bool.not_false] at hp <;> linarith [(h i).1]

private lemma control {a : ℕ → ℤ × ℤ} {x : ℕ → Bool → ℝ}
    (h : squareOrbit a x) (n i : ℕ) (b : Bool) : Good n (x i b) (cut a n i b) := by
  induction n generalizing i b with
  | zero => simp [Good, cut, (small h i b).le]
  | succ n ih =>
    rw [cut]
    exact step (digit (a i) (!b)) (small h i b) (small h (i+1) (!b))
      ((h i).2 b) (ih (i+1) (!b))

end LightSquare

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22556_c2.main := by
  intro a x h n i b
  obtain ⟨_, _, he, hn⟩ := LightSquare.control h n i b
  have hx := LightSquare.small h i b
  refine ⟨he, hn, ?_, sub_pos.mpr hx, ?_⟩
  · have h0 : x i (!b) * ((digit (a i) b : ℝ) + x (i+1) b) = 1 := by
      simpa using (h i).2 (!b)
    have hr : (x i (!b))⁻¹ = (digit (a i) b : ℝ) + x (i+1) b := by
      calc
        _ = (x i (!b))⁻¹ * (x i (!b) * ((digit (a i) b : ℝ) + x (i+1) b)) := by rw [h0, mul_one]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one h0), one_mul]
    rw [hr, plain, add_sub_add_left_eq_sub]
    exact (LightSquare.control h n (i+1) b).2.2.1
  · obtain ⟨hu, _, _, hz⟩ := LightSquare.control h (n+1) i (!b)
    have hplain : cut a (n+1) i (!b) = (plain a n i b)⁻¹ := by simp [cut, plain]
    rw [hplain, abs_inv] at hu
    have hne : plain a n i b ≠ 0 := by
      intro hzero
      apply hz (Nat.succ_pos _)
      rw [hplain, hzero, inv_zero]
    apply sub_le_iff_le_add.mpr
    calc
      _ ≤ |plain a n i b| := (inv_le_one₀ (abs_pos.mpr hne)).mp hu
      _ = |plain a n i b - x i b + x i b| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _

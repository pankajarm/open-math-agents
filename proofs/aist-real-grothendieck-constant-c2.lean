import OMAStatements.S_aist_real_grothendieck_constant_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_aist_real_grothendieck_constant_c2

private lemma signCost (s : ℝ) (l : List Col) : 0 ≤ cost s l := by
  induction l with
  | nil => exact le_rfl
  | cons c l h => exact add_nonneg (abs_nonneg _) h

private lemma separate {p q : ℝ} (l : List Col)
    (h : ∀ c ∈ l, |c.u + c.v| ≤ p ∧ |c.u - c.v| ≤ q) :
    2 * |score l| ≤ p * cost 1 l + q * cost (-1) l := by
  induction l with
  | nil => simp [score, cost]
  | cons c l ih =>
    obtain ⟨hp,hq⟩ := h c (List.mem_cons_self ..)
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have one : 2 * |c.a * c.u + c.b * c.v| ≤
        |c.a + c.b| * p + |c.a - c.b| * q := by
      have eq : 2 * (c.a * c.u + c.b * c.v) =
          (c.a + c.b) * (c.u + c.v) + (c.a - c.b) * (c.u - c.v) := by ring
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 by linarith), ← abs_mul, eq]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    rw [score, cost, cost, one_mul, neg_one_mul, ← sub_eq_add_neg]
    linarith [abs_add_le (c.a * c.u + c.b * c.v) (score l)]

private lemma sharp (p q K : ℝ) (h : Lengths p q) :
    Works p q K ↔ p + q ≤ 2 * K := by
  obtain ⟨hp,hq,_⟩ := h
  constructor
  · intro hk
    let x : Col := ⟨1,1,p/2,p/2⟩
    let y : Col := ⟨1,-1,q/2,-(q/2)⟩
    have hx : |x.u + x.v| ≤ p ∧ |x.u - x.v| ≤ q := by
      simp only [x, add_halves, sub_self, abs_zero, abs_of_nonneg hp]
      exact ⟨le_rfl,hq⟩
    have hy : |y.u + y.v| ≤ p ∧ |y.u - y.v| ≤ q := by
      simp only [y, add_neg_cancel, sub_neg_eq_add, add_halves, abs_zero, abs_of_nonneg hq]
      exact ⟨hp,le_rfl⟩
    have b := hk [x,y] (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hx
      · exact hy)
    have cx : cost 1 [x,y] = 2 := by
      norm_num [cost,x,y, abs_of_nonneg (show (0 : ℝ) ≤ 1+1 by linarith)]
    have cy : cost (-1) [x,y] = 2 := by
      norm_num [cost,x,y, abs_of_nonneg (show (0 : ℝ) ≤ 1+1 by linarith)]
    rw [cx, cy, max_self] at b
    have small := (le_abs_self _).trans b
    simp only [score,x,y] at small
    linarith
  · intro hk l hl
    let C := max (cost 1 l) (cost (-1) l)
    have hC : 0 ≤ C := (signCost 1 l).trans (le_max_left _ _)
    have b : p * cost 1 l + q * cost (-1) l ≤ p*C + q*C :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
    change |score l| ≤ K*C
    linarith [separate l hl, mul_le_mul_of_nonneg_right hk hC]

theorem OMA.solution : type_of% @OMA.S_aist_real_grothendieck_constant_c2.main := by
  refine ⟨sharp, ?_⟩
  intro R K hr hr2
  constructor
  · intro h
    have lens : Lengths R R := ⟨hr.le,hr.le,by linarith⟩
    linarith [(sharp R R K lens).mp (h R R lens)]
  · intro h p q lens
    apply (sharp p q K lens).mpr
    have h1 : (p + q)^2 ≤ (2*R)^2 := by nlinarith [lens.2.2, sq_nonneg (p-q)]
    have h2 : p + q ≤ 2*R := by
      apply le_of_not_gt
      intro gt
      nlinarith [mul_pos (sub_pos.mpr gt) (show 0 < p+q+2*R by linarith)]
    linarith

import OMAStatements.S_arxiv_2408_04513_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2408_04513_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_04513_c2.main := by
  constructor
  · intro f g a b x y
    by_cases h : |x| < |y|
    · by_cases k : 0 < y <;> by_cases j : 1 < |y| ∧ |y| < 2 <;>
        apply Prod.ext <;> simp [extend,h,k,speed,j] <;> ring
    · by_cases k : 0 < x <;> by_cases j : 1 < |x| ∧ |x| < 2 <;>
        apply Prod.ext <;> simp [extend,h,k,speed,j] <;> ring
  intro f U
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hx hy hy'
    have hp : 0 < y := by linarith
    simp [U,extend,speed,abs_of_pos hp,hp,lt_trans hx hy,hy,hy']
  · intro x y h
    by_cases k : |x| < |y|
    · have j : ¬(1 < |y| ∧ |y| < 2) := by rcases h with h|h <;> intro hh <;> linarith
      simp [U,extend,k,speed,j]
    · have j : ¬(1 < |x| ∧ |x| < 2) := by rcases h with h|h <;> intro hh <;> linarith
      simp [U,extend,k,speed,j]
  · intro C hc hf x y
    have hs : ∀ r, |speed f r| ≤ C := by
      intro r
      by_cases h : 1 < r ∧ r < 2
      · simpa [speed,h] using hf r h.1 h.2
      simp [speed,h,hc]
    by_cases h : |x| < |y|
    · by_cases k : 0 < y <;> simpa [U,extend,h,k] using hs |y|
    · by_cases k : 0 < x <;> simpa [U,extend,h,k] using hs |x|
  intro r J hr congrJ constant
  let s := speed f r
  have top : ∀ t, |t| < r → U t r = (s,0) := by
    intro t ht
    simp [U,extend,s,hr,abs_of_pos hr,ht]
  have bot : ∀ t, |t| < r → U t (-r) = (-s,0) := by
    intro t ht
    simp [U,extend,s,abs_of_pos hr,ht,show ¬0 < -r by linarith]
  have rt : ∀ t, |t| < r → U r t = (0,-s) := by
    intro t ht
    simp [U,extend,s,hr,abs_of_pos hr,not_lt.mpr ht.le]
  have lt : ∀ t, |t| < r → U (-r) t = (0,s) := by
    intro t ht
    simp [U,extend,s,abs_of_pos hr,not_lt.mpr ht.le,show ¬0 < -r by linarith]
  have edges (g : ℝ → ℝ → ℝ × ℝ → ℝ) :
      perimeter r J (fun x y => g x y (U x y)) =
      J (fun t => g t r (s,0)) + J (fun t => g t (-r) (-s,0)) +
      J (fun t => g r t (0,-s)) + J (fun t => g (-r) t (0,s)) := by
    unfold perimeter
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrJ _ _ ?_) (congrJ _ _ ?_)) (congrJ _ _ ?_)) (congrJ _ _ ?_)
    · intro t ht; simp only [top t ht]
    · intro t ht; simp only [bot t ht]
    · intro t ht; simp only [rt t ht]
    · intro t ht; simp only [lt t ht]
  constructor
  · rw [edges (fun _ _ v => |v.1| + |v.2|)]
    simp only [abs_zero,abs_neg,add_zero,zero_add,constant]
    by_cases h : 1 < r ∧ r < 2
    · simp only [s,speed,if_pos h]
      linarith [mul_nonneg (sub_nonneg.mpr h.2.le) (abs_nonneg (f r))]
    simp [s,speed,h]
  · intro φ p q hp hq
    rw [edges (fun x y v => v.1 * p x y + v.2 * q x y)]
    simp only [zero_mul,add_zero,zero_add,hp,hq]
    ring

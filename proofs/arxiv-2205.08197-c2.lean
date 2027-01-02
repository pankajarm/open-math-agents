import OMAStatements.S_arxiv_2205_08197_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2205_08197_c2

open Finset

private theorem abelBound {a : ℕ → ℝ} {L C t : ℝ}
    (h : ∀ n, countW a n ≤ C + n*L) (ht : 0 < t) (hu : t < 1)
    (hl : 0 < L) (n : ℕ) : (1-t)*part a t n ≤ (1-t)*C + L := by
  let s (j : ℕ) := C + j*L - countW a j
  have pos (j : ℕ) : 0 ≤ s j := sub_nonneg.mpr (h j)
  have d : 0 ≤ 1-t := by linarith
  have bound (j : ℕ) :
      (1-t)*(part a t j + s j*t^j) ≤ (1-t)*C + L*(1-t^j) := by
    induction j with
    | zero => simp [s, countW, part]
    | succ j ih =>
      have step : part a t (j+1) + s (j+1)*t^(j+1) ≤
          part a t j + s j*t^j + L*t^j := by
        have shrink : s (j+1)*t^(j+1) ≤ s (j+1)*t^j := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (pow_pos ht j).le hu.le) (pos _)
        apply le_trans (add_le_add le_rfl shrink)
        unfold s countW part
        rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
        exact le_of_eq (by ring)
      have hh := mul_le_mul_of_nonneg_left step d
      rw [pow_succ] at hh ⊢
      linarith only [hh, ih]
  have hs := mul_nonneg d (mul_nonneg (pos n) (pow_pos ht n).le)
  linarith only [bound n, hs, mul_pos hl (pow_pos ht n)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197_c2.main := by
  intro a A B pos sparse recover ε hp
  have he : 0 < ε/8 := by linarith
  obtain ⟨C,hc,h⟩ := sparse (ε/8) he
  refine ⟨(ε/8)/C, div_pos he hc, ?_⟩
  intro t ht hu hd
  obtain ⟨n,approx⟩ := recover t ht hu (ε/2) (by linarith)
  have est := abelBound h ht hu he n
  have small : (1-t)*part a t n < ε/4 := by
    linarith [(lt_div_iff₀ hc).mp hd]
  have nonneg : 0 ≤ part a t n :=
    sum_nonneg (fun j _ => mul_nonneg (pos j) (pow_pos ht j).le)
  have lo : 0 ≤ (1-t)*part a t n :=
    mul_nonneg (by linarith) nonneg
  have upper := mul_lt_mul_of_pos_left small (show 0 < 1+t by linarith)
  have low := mul_nonneg (show 0 ≤ 1+t by linarith) lo
  obtain ⟨l,u⟩ := abs_lt.mp approx
  have hte := mul_lt_mul_of_pos_right hu hp
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

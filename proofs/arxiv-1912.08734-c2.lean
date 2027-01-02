import OMAStatements.S_arxiv_1912_08734_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_1912_08734_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08734_c2.main := by
  intro E C S p k D hp hk hD e0 he hs hc cp sp
  have edge (h : p ≤ k*D) : 0 ≤ p/k ∧ p/k ≤ D ∧ root E C S k (p/k) 0 k := by
    refine ⟨(div_pos hp hk).le, (div_le_iff₀ hk).mpr (by rwa [mul_comm D]), ?_⟩
    have t : k * (p/k) = p := by field_simp
    simp [root,zero_mul,e0,t,cp,sp]
  refine ⟨⟨?_,?_⟩,edge⟩
  · intro stable
    by_contra! h
    obtain ⟨a,b,r⟩ := edge h
    exact (lt_irrefl 0) (stable _ a b 0 k r)
  · rintro small t ht td x y ⟨re,im⟩
    by_contra! hx
    obtain ⟨pos,one⟩ := he (x*t) (mul_nonneg hx ht)
    have b : |y| ≤ k := by
      calc
        |y| = |k * E (x*t) * S (y*t)| := congrArg (fun z : ℝ => |z|) im
        _ = k * E (x*t) * |S (y*t)| := by
          rw [abs_mul,abs_of_pos (mul_pos hk pos)]
        _ ≤ k * E (x*t) * 1 := mul_le_mul_of_nonneg_left (hs _) (mul_pos hk pos).le
        _ ≤ k := by nlinarith
    have u : |y*t| < p := by
      rw [abs_mul,abs_of_nonneg ht]
      exact lt_of_le_of_lt (mul_le_mul b td ht hk.le) small
    exact (ne_of_gt (add_pos_of_nonneg_of_pos hx (mul_pos (mul_pos hk pos) (hc _ u)))) re

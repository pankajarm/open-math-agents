import OMAStatements.S_arxiv_2206_11111_c2
import Mathlib

namespace WF04B

open OMA.S_arxiv_2206_11111_c2

/-- A harmonic function on `ℤ` is affine. -/
theorem affine (f : ℤ → ℝ) (hf : IsHarmonic f) :
    ∀ n : ℤ, f n = f 0 + n * (f 1 - f 0) := by
  -- consecutive differences are all equal
  have hstep : ∀ x : ℤ, f (x + 1) - f x = f x - f (x - 1) := by
    intro x
    have := hf x
    linarith
  have hd : ∀ x : ℤ, f (x + 1) - f x = f 1 - f 0 := by
    intro x
    induction x using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have := hstep (k + 1)
      simp only [add_sub_cancel_right] at this
      linarith
    | pred k ih =>
      have := hstep (-(k : ℤ))
      have e : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [e]
      linarith
  intro n
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := hd k
    push_cast at ih ⊢
    linarith
  | pred k ih =>
    have := hd (-(k : ℤ) - 1)
    have e : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [e] at this
    push_cast at ih ⊢
    linarith

end WF04B

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111_c2.main := by
  intro f ⟨C, hC⟩ hf x y
  have ha := WF04B.affine f hf
  set d := f 1 - f 0 with hdd
  -- a bounded affine function has zero slope
  have hd : d = 0 := by
    by_contra hne
    have hpos : 0 < |d| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * C + 1) / |d|)
    have h1 := hC (n : ℤ)
    have h2 := hC 0
    rw [ha] at h1
    have h3 : |(n : ℝ) * d| ≤ 2 * C := by
      have : ((n : ℤ) : ℝ) * d = (f 0 + ((n : ℤ) : ℝ) * d) - f 0 := by ring
      push_cast at this
      rw [this]
      calc |(f 0 + (n : ℝ) * d) - f 0| ≤ |f 0 + (n : ℝ) * d| + |f 0| := abs_sub _ _
        _ ≤ 2 * C := by push_cast at h1; linarith
    rw [abs_mul, Nat.abs_cast] at h3
    rw [div_lt_iff₀ hpos] at hn
    linarith
  rw [ha x, ha y, hd]
  ring

import OMAStatements.S_arxiv_2607_21328_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2607_21328_c2

private theorem waveSystem (B r a : ℝ) (hb : B^2 = r*(1-r)) :
    solves B (velocity r a) (magnetic B r a) := by
  intro t x
  have du : deriv (velocity r a t) = fun z => -r * a * Real.exp (-r*t) * Real.cos z :=
    funext fun z => ((Real.hasDerivAt_sin z).const_mul _).deriv
  have ddu : deriv (deriv (velocity r a t)) x =
      -r * a * Real.exp (-r*t) * (-Real.sin x) := by
    rw [du]
    exact ((Real.hasDerivAt_cos x).const_mul _).deriv
  have dm : deriv (magnetic B r a t) x = B * a * Real.exp (-r*t) * (-Real.sin x) :=
    ((Real.hasDerivAt_cos x).const_mul _).deriv
  have e := ((hasDerivAt_id' t).const_mul (-r)).exp
  refine ⟨?_,?_,?_,?_⟩
  · rw [ddu,dm]
    apply ((e.const_mul (-r*a)).mul_const (Real.sin x)).congr_deriv
    linear_combination a * Real.exp (-r*t) * Real.sin x * hb
  · rw [du]
    apply ((e.const_mul (B*a)).mul_const (Real.cos x)).congr_deriv
    ring
  · simp [velocity, Real.sin_add_pi]
  · simp [magnetic, Real.cos_add_pi]

private theorem unbounded (B r a : ℝ) (hB : 0 < B) (hr : r < 1/4) (ha : 0 < a)
    (C : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ C < Real.exp (t/4) * |magnetic B r a t 0| := by
  have h : 0 < 1/4-r := sub_pos.mpr hr
  have ba := mul_pos hB ha
  let t := (|C|/(B*a)) / (1/4-r)
  have ht : (1/4-r)*t = |C|/(B*a) := mul_div_cancel₀ _ h.ne'
  refine ⟨t,by unfold t; positivity,?_⟩
  simp only [magnetic, Real.cos_zero, mul_one, abs_of_pos (mul_pos ba (Real.exp_pos _))]
  calc
    C ≤ |C| := le_abs_self _
    _ < B*a*Real.exp ((1/4-r)*t) := by
      rw [ht, mul_comm]
      apply (div_lt_iff₀ ba).mp
      linarith [Real.add_one_le_exp (|C|/(B*a))]
    _ = _ := by
      rw [show (1/4-r)*t = t/4 + -r*t by ring, Real.exp_add]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_21328_c2.main := by
  intro ε hε
  let r := min (1/8 : ℝ) (ε^2/2)
  let B := Real.sqrt (r*(1-r))
  let a := ε/2
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb : 0 < B := Real.sqrt_pos.2 (mul_pos hr (by linarith))
  have hsq : B^2 = r*(1-r) := Real.sq_sqrt (by nlinarith)
  have hsmall : B < ε := by
    by_contra! bad
    have rr : r ≤ ε^2/2 := min_le_right _ _
    nlinarith [sq_nonneg r]
  have hone : r + B ≤ 1 := by nlinarith [sq_nonneg r]
  have h := unbounded B r a hb hr' ha
  refine ⟨B,r,a,hb,hsmall,hr,hr',ha,by unfold a; linarith,hsq,
    waveSystem _ _ _ hsq,?_,h,?_⟩
  · intro t _ x
    simp only [velocity, magnetic, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hr,
      abs_of_pos hb, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ r*a*Real.exp (-r*t)*1 + B*a*Real.exp (-r*t)*1 :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
      _ = (r+B)*(a*Real.exp (-r*t)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hone
  · intro family H hm
    obtain ⟨C,hC⟩ := H _ hm
    obtain ⟨t,ht,g⟩ := h C
    have hp : |magnetic B r a t 0| ≤ C * Real.exp (-(1/4)*t) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC t ht 0)
    have hle := mul_le_mul_of_nonneg_left hp (Real.exp_pos (t/4)).le
    rw [mul_left_comm, ← Real.exp_add, show t/4 + -(1/4)*t = 0 by ring,
      Real.exp_zero, mul_one] at hle
    exact (not_lt_of_ge hle) g

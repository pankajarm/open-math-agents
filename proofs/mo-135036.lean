import OMAStatements.S_mo_135036
import Mathlib

lemma OMA.aux135036_d1 (t : ℝ) :
    deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) = fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
  funext y
  exact (((Real.hasDerivAt_arctan' y).const_mul (1 - t)).const_add 10).deriv

lemma OMA.aux135036_d2 (t x : ℝ) :
    deriv (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) x = (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have hne : (1 + x ^ 2) ≠ 0 := by positivity
  have h2 := (h1.inv hne).const_mul (1 - t)
  exact h2.deriv

lemma OMA.aux135036_dt (x t : ℝ) :
    deriv (fun s : ℝ => 10 + (1 - s) * Real.arctan x) t = - Real.arctan x := by
  have h : HasDerivAt (fun s : ℝ => 10 + (1 - s) * Real.arctan x) (-1 * Real.arctan x) t := by
    have := (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10
    simpa using this
  rw [h.deriv]; ring

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    simp only [u, f, c]
    rw [OMA.aux135036_d1, OMA.aux135036_d2, OMA.aux135036_dt]
    have hpi := Real.pi_lt_four
    have ha1 := Real.arctan_lt_pi_div_two x
    have ha2 := Real.neg_pi_div_two_lt_arctan x
    have hu : (10 + (1 - t) * Real.arctan x) ≠ 0 := by
      have : 0 < 10 + (1 - t) * Real.arctan x := by
        rcases le_total 0 (1 - t) with h | h <;> rcases le_total 0 (Real.arctan x) with h' | h'
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      exact this.ne'
    have hne : (1 + x ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  · intro a b hab
    simp only [u]
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro t _ _ a b hab
    simp only [f]
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro hm
    simp only [u] at hm
    have := hm (show (0:ℝ) ≤ 1 by norm_num)
    have h2 := Real.arctan_strictMono (show (0:ℝ) < 1 by norm_num)
    linarith


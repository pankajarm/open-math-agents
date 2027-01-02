import OMAStatements.S_mo_264972_c2
import Mathlib

namespace P4Mo264972

open OMA.S_mo_264972_c2 intervalIntegral

theorem expInt (c d a b : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, Real.exp (c * x + d) = (Real.exp (c * b + d) - Real.exp (c * a + d)) / c := by
  rw [integral_comp_mul_add (f := Real.exp) hc, integral_exp, smul_eq_mul]
  field_simp

theorem k_cont (θ u : ℝ) : Continuous (fun v => k θ u v) := by
  unfold k; fun_prop

theorem k_cont' (θ r : ℝ) : Continuous (fun u => k θ u r) := by
  unfold k; fun_prop

/-- `∫_a^b k(u, r) du` for `r ≤ a`. -/
theorem int_right (θ r a b : ℝ) (hθ : θ ≠ 0) (ha : r ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, k θ u r = (Real.exp (-θ * b + θ * r) - Real.exp (-θ * a + θ * r)) / (-θ) := by
  rw [← expInt _ _ _ _ (neg_ne_zero.mpr hθ)]
  apply integral_congr
  intro u hu
  rw [Set.uIcc_of_le hab] at hu
  simp only [k]
  rw [abs_of_nonneg (by linarith [hu.1])]
  congr 1; ring

/-- `∫_a^b k(u, r) du` for `b ≤ r`. -/
theorem int_left (θ r a b : ℝ) (hθ : θ ≠ 0) (hb : b ≤ r) (hab : a ≤ b) :
    ∫ u in a..b, k θ u r = (Real.exp (θ * b + -θ * r) - Real.exp (θ * a + -θ * r)) / θ := by
  rw [← expInt _ _ _ _ hθ]
  apply integral_congr
  intro u hu
  rw [Set.uIcc_of_le hab] at hu
  simp only [k]
  rw [abs_of_nonpos (by linarith [hu.2])]
  congr 1; ring

theorem inner (θ s t u : ℝ) (hθ : θ ≠ 0) (hs : s ≤ u) (ht : u ≤ t) :
    ∫ v in s..t, k θ u v =
      (2 - Real.exp (-θ * u + θ * s) - Real.exp (θ * u + -θ * t)) / θ := by
  have hsym : ∀ v, k θ u v = k θ v u := fun v => by simp only [k, abs_sub_comm]
  simp only [hsym]
  rw [← integral_add_adjacent_intervals (b := u) ((k_cont' θ u).intervalIntegrable _ _)
    ((k_cont' θ u).intervalIntegrable _ _), int_left θ u s u hθ le_rfl hs,
    int_right θ u u t hθ le_rfl ht]
  have h1 : θ * u + -θ * u = 0 := by ring
  have h2 : -θ * u + θ * u = 0 := by ring
  rw [h1, h2, Real.exp_zero]
  field_simp
  ring_nf

theorem orth (θ : ℝ) (hθ : 0 < θ) (r s t : ℝ) (hr : r ≤ s) (hs : s ≤ t) :
    k θ t r - k θ s r + θ * ∫ u in s..t, k θ u r = 0 := by
  rw [int_right θ r s t hθ.ne' hr hs]
  simp only [k]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  have e1 : -(θ * (t - r)) = -θ * t + θ * r := by ring
  have e2 : -(θ * (s - r)) = -θ * s + θ * r := by ring
  rw [e1, e2]
  field_simp
  ring

theorem cross (θ : ℝ) (hθ : 0 < θ) (s t : ℝ) (hs : s ≤ t) :
    ∫ u in s..t, (k θ t u - k θ s u) = 0 := by
  rw [integral_sub ((k_cont θ t).intervalIntegrable _ _) ((k_cont θ s).intervalIntegrable _ _)]
  have hsym : ∀ a b, k θ a b = k θ b a := fun a b => by simp only [k, abs_sub_comm]
  simp only [hsym t, hsym s]
  rw [int_left θ t s t hθ.ne' le_rfl hs, int_right θ s s t hθ.ne' le_rfl hs]
  have h1 : θ * t + -θ * t = 0 := by ring
  have h2 : -θ * s + θ * s = 0 := by ring
  rw [h1, h2, Real.exp_zero]
  have h3 : θ * s + -θ * t = -θ * t + θ * s := by ring
  rw [h3]
  field_simp
  ring

theorem double (θ : ℝ) (hθ : 0 < θ) (s t : ℝ) (hs : s ≤ t) :
    ∫ u in s..t, ∫ v in s..t, k θ u v =
      (2 * (t - s) - 2 * (1 - Real.exp (-θ * t + θ * s)) / θ) / θ := by
  have hθ' := hθ.ne'
  rw [integral_congr (g := fun u => (2 - Real.exp (-θ * u + θ * s) -
    Real.exp (θ * u + -θ * t)) / θ)]
  · rw [intervalIntegral.integral_div]
    rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_const,
      expInt _ _ _ _ (neg_ne_zero.mpr hθ'), expInt _ _ _ _ hθ']
    have h1 : θ * t + -θ * t = 0 := by ring
    have h2 : -θ * s + θ * s = 0 := by ring
    have h3 : θ * s + -θ * t = -θ * t + θ * s := by ring
    rw [h1, h2, h3, Real.exp_zero, smul_eq_mul]
    field_simp
    ring
  · intro u hu
    rw [Set.uIcc_of_le hs] at hu
    exact inner θ s t u hθ' hu.1 hu.2

end P4Mo264972

theorem OMA.solution : type_of% @OMA.S_mo_264972_c2.main := by
  intro θ hθ
  refine ⟨P4Mo264972.orth θ hθ, ?_⟩
  intro s t hs
  rw [P4Mo264972.cross θ hθ s t hs, P4Mo264972.double θ hθ s t hs]
  simp only [OMA.S_mo_264972_c2.k]
  rw [abs_of_nonneg (by linarith)]
  have e : -(θ * (t - s)) = -θ * t + θ * s := by ring
  rw [e]
  field_simp
  ring

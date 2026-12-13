import OMAStatements.S_mo_424363
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.P424363

theorem bound (k : ℕ) (y : ℝ) :
    |y| ^ k * Real.exp (-y ^ 2) ≤
      Real.exp (-1 * y ^ 2) + (2 ^ k * (k.factorial : ℝ)) * Real.exp (-(1 / 2) * y ^ 2) := by
  have h1 : |y| ^ k ≤ 1 + y ^ (2 * k) := by
    have hy2 : 0 ≤ y ^ (2 * k) := by rw [pow_mul]; positivity
    rcases le_total |y| 1 with h | h
    · have := pow_le_one₀ (abs_nonneg y) h (n := k)
      linarith
    · have h' : |y| ^ k ≤ |y| ^ (2 * k) := pow_le_pow_right₀ h (by omega)
      have e : |y| ^ (2 * k) = y ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
      linarith
  have h2 : y ^ (2 * k) ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (y ^ 2 / 2) := by
    have := Real.pow_div_factorial_le_exp (x := y ^ 2 / 2) (by positivity) k
    have e : y ^ (2 * k) = 2 ^ k * (k.factorial : ℝ) * ((y ^ 2 / 2) ^ k / k.factorial) := by
      rw [pow_mul, div_pow]; field_simp
    rw [e]
    gcongr
  have h3 : Real.exp (y ^ 2 / 2) * Real.exp (-y ^ 2) = Real.exp (-(1 / 2) * y ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hE := Real.exp_pos (-y ^ 2)
  calc |y| ^ k * Real.exp (-y ^ 2) ≤ (1 + y ^ (2 * k)) * Real.exp (-y ^ 2) := by gcongr
    _ ≤ (1 + 2 ^ k * (k.factorial : ℝ) * Real.exp (y ^ 2 / 2)) * Real.exp (-y ^ 2) := by gcongr
    _ = _ := by rw [add_mul, mul_assoc _ (Real.exp _), h3]; ring_nf

theorem integ_base (k : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2))) := by
  refine Integrable.mono' (((integrable_exp_neg_mul_sq one_pos).add
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 2)).const_mul
      (2 ^ k * (k.factorial : ℝ))))) (by fun_prop) (ae_of_all _ fun y => ?_)
  have e : -((y : ℂ) ^ 2) = ((-y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_mul, norm_pow, Complex.norm_exp_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact bound k y

theorem integ (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2))) := by
  have g : Integrable (fun y : ℝ => ((y : ℂ) + b) ^ n * Complex.exp (-((y : ℂ) ^ 2))) := by
    have : (fun y : ℝ => ((y : ℂ) + b) ^ n * Complex.exp (-((y : ℂ) ^ 2))) = fun y : ℝ =>
        ∑ k ∈ Finset.range (n + 1), ((b : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
          ((y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2))) := by
      funext y; rw [add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact integrable_finset_sum _ fun k _ => (integ_base k).const_mul _
  convert g.comp_sub_right b using 1
  funext x
  simp

theorem base0 (b : ℝ) :
    ∫ x : ℝ, (x : ℂ) ^ 0 * Complex.exp (-((x - b : ℂ) ^ 2)) = (Real.sqrt Real.pi : ℂ) := by
  have := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => Complex.exp (-((y : ℂ) ^ 2))) b
  simp only [pow_zero, one_mul]
  simp only [Complex.ofReal_sub] at this
  rw [this]
  have e : ∀ y : ℝ, Complex.exp (-((y : ℂ) ^ 2)) = ((Real.exp (-1 * y ^ 2) : ℝ) : ℂ) := by
    intro y; push_cast; ring_nf
  simp_rw [e]
  rw [integral_complex_ofReal, integral_gaussian, div_one]

theorem ibp (b : ℝ) (u u' : ℝ → ℂ) (hu : ∀ x, HasDerivAt u (u' x) x)
    (h1 : Integrable fun x => u x * (-2 * ((x : ℂ) - b) * Complex.exp (-((x - b : ℂ) ^ 2))))
    (h2 : Integrable fun x => u' x * Complex.exp (-((x - b : ℂ) ^ 2)))
    (h3 : Integrable fun x => u x * Complex.exp (-((x - b : ℂ) ^ 2))) :
    ∫ x : ℝ, u x * (-2 * ((x : ℂ) - b) * Complex.exp (-((x - b : ℂ) ^ 2))) =
      -∫ x : ℝ, u' x * Complex.exp (-((x - b : ℂ) ^ 2)) := by
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-((x - b : ℂ) ^ 2)))
      (-2 * ((x : ℂ) - b) * Complex.exp (-((x - b : ℂ) ^ 2))) x := by
    intro x
    have hl : HasDerivAt (fun x : ℝ => (x : ℂ) - b) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const (b : ℂ)
    have := ((hl.pow 2).neg).cexp
    simp only [Pi.neg_apply, Pi.pow_apply] at this
    refine this.congr_deriv ?_
    push_cast
    ring
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    h1 h2 h3


theorem step (b : ℝ) (n : ℕ) (u : ℝ → ℂ) (hu : ∀ x, u x = (x : ℂ) ^ n) :
    (fun x : ℝ => u x * (-2 * ((x : ℂ) - b) * Complex.exp (-((x - b : ℂ) ^ 2)))) =
      fun x : ℝ => (-2 : ℂ) * ((x : ℂ) ^ (n + 1) * Complex.exp (-((x - b : ℂ) ^ 2))) +
        (2 * b : ℂ) * ((x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2))) := by
  funext x; rw [hu]; ring

theorem recur (b : ℝ) (n : ℕ) :
    (∫ x : ℝ, (x : ℂ) ^ (n + 2) * Complex.exp (-((x - b : ℂ) ^ 2))) =
      b * (∫ x : ℝ, (x : ℂ) ^ (n + 1) * Complex.exp (-((x - b : ℂ) ^ 2))) +
      ((n + 1 : ℂ) / 2) * ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2)) := by
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n) x := by
    intro x
    exact ((hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal).congr_deriv (by push_cast; ring)
  have hs := step b (n + 1) (fun x : ℝ => (x : ℂ) ^ (n + 1)) (fun x => rfl)
  have key := ibp b _ _ hu (by rw [hs]; exact ((integ b _).const_mul _).add ((integ b _).const_mul _))
    (by simpa only [mul_assoc] using (integ b n).const_mul (((n + 1 : ℕ) : ℂ)))
    (integ b (n + 1))
  rw [hs, integral_add ((integ b _).const_mul _) ((integ b _).const_mul _), integral_const_mul,
    integral_const_mul] at key
  simp only [mul_assoc] at key
  rw [integral_const_mul] at key
  push_cast at key
  linear_combination (-1 / 2 : ℂ) * key

theorem rec1 (b : ℝ) :
    (∫ x : ℝ, (x : ℂ) ^ 1 * Complex.exp (-((x - b : ℂ) ^ 2))) =
      b * ∫ x : ℝ, (x : ℂ) ^ 0 * Complex.exp (-((x - b : ℂ) ^ 2)) := by
  have hu : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 x := fun x => hasDerivAt_const x _
  have hs := step b 0 (fun _ : ℝ => (1 : ℂ)) (fun x => by simp)
  have key := ibp b _ _ hu (by rw [hs]; exact ((integ b _).const_mul _).add ((integ b _).const_mul _))
    (by simp) (by simpa using integ b 0)
  rw [hs, integral_add ((integ b _).const_mul _) ((integ b _).const_mul _), integral_const_mul,
    integral_const_mul] at key
  simp at key
  simp
  linear_combination (-1 / 2 : ℂ) * key

theorem herm_rec (b : ℝ) (n : ℕ) :
    (Real.sqrt Real.pi : ℂ) * OMA.S_mo_424363.physHermite (n + 2) (Complex.I * b) /
        (2 * Complex.I) ^ (n + 2) =
      b * ((Real.sqrt Real.pi : ℂ) * OMA.S_mo_424363.physHermite (n + 1) (Complex.I * b) /
        (2 * Complex.I) ^ (n + 1)) +
      ((n + 1 : ℂ) / 2) * ((Real.sqrt Real.pi : ℂ) *
        OMA.S_mo_424363.physHermite n (Complex.I * b) / (2 * Complex.I) ^ n) := by
  rw [OMA.S_mo_424363.physHermite]
  have h2I : (2 * Complex.I) ≠ 0 := by simp
  rw [pow_succ, pow_succ]
  field_simp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end OMA.P424363

open OMA.P424363 in
theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  intro n b
  have hJ : ∀ m : ℕ, (2 * Complex.I) ^ (-(m : ℤ)) * (Real.sqrt Real.pi : ℂ) *
      OMA.S_mo_424363.physHermite m (Complex.I * (b : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * OMA.S_mo_424363.physHermite m (Complex.I * b) /
        (2 * Complex.I) ^ m := by
    intro m; rw [zpow_neg, zpow_natCast]; ring
  rw [hJ]
  have : ∀ m : ℕ,
      (∫ x : ℝ, (x : ℂ) ^ m * Complex.exp (-((x - b : ℂ) ^ 2))) =
        (Real.sqrt Real.pi : ℂ) * OMA.S_mo_424363.physHermite m (Complex.I * b) /
          (2 * Complex.I) ^ m ∧
      (∫ x : ℝ, (x : ℂ) ^ (m + 1) * Complex.exp (-((x - b : ℂ) ^ 2))) =
        (Real.sqrt Real.pi : ℂ) * OMA.S_mo_424363.physHermite (m + 1) (Complex.I * b) /
          (2 * Complex.I) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [base0]; simp [OMA.S_mo_424363.physHermite]
      · rw [rec1, base0]
        simp only [OMA.S_mo_424363.physHermite, zero_add, pow_one]
        field_simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [recur, ih.1, ih.2, herm_rec]
  exact (this n).1

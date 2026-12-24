import OMAStatements.S_mo_478153
import Mathlib

namespace OMA_H_S
open OMA.S_mo_478153 Real

lemma d1 (t y : ℝ) (h : 0 < 1 - (t^2 + y^2)) :
    HasDerivAt (fun t => poincareU t y) (2 * t / (1 - (t^2 + y^2))) t := by
  unfold poincareU
  have a : HasDerivAt (fun t : ℝ => (1 - (t^2 + y^2)) / 2) (-(2*t)/2) t := by
    have := (((hasDerivAt_pow 2 t).add_const (y^2)).const_sub 1).div_const 2
    simpa using this
  have b := (a.log (by positivity)).neg
  refine b.congr_deriv ?_
  field_simp

lemma d2 (x y : ℝ) (h : 0 < 1 - (x^2 + y^2)) :
    deriv (fun s => deriv (fun t => poincareU t y) s) x = 2 * (1 + x^2 - y^2) / (1 - (x^2+y^2))^2 := by
  have ev : (fun s => deriv (fun t => poincareU t y) s) =ᶠ[nhds x] fun s => 2 * s / (1 - (s^2 + y^2)) := by
    have c : ContinuousAt (fun s : ℝ => 1 - (s^2 + y^2)) x := by fun_prop
    filter_upwards [c.eventually (lt_mem_nhds h)] with s hs
    exact (d1 s y hs).deriv
  rw [ev.deriv_eq]
  have n : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2:ℝ)
  have m : HasDerivAt (fun s : ℝ => 1 - (s^2 + y^2)) (-(2*x)) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (y^2)).const_sub 1
  have q : HasDerivAt (fun s : ℝ => 2 * s / (1 - (s^2 + y^2)))
      ((2 * (1 - (x^2+y^2)) - 2 * x * (-(2*x))) / (1 - (x^2+y^2))^2) x := n.div m h.ne'
  rw [q.deriv]
  ring
end OMA_H_S

open OMA.S_mo_478153 OMA_H_S Real Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_478153.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q u D
    have e1 : exp (-u) * exp (-u) = exp (-2*u) := by rw [← exp_add]; ring_nf
    have e2 : exp u * exp u = exp (2*u) := by rw [← exp_add]; ring_nf
    have e1' : (exp (-u) : ℂ) * (exp (-u) : ℂ) = (exp (-2*u) : ℂ) := by exact_mod_cast e1
    have e2' : (exp u : ℂ) * (exp u : ℂ) = (exp (2*u) : ℂ) := by exact_mod_cast e2
    have C : (hitchinPhi q u * (hitchinPhi q u).conjTranspose - (hitchinPhi q u).conjTranspose * hitchinPhi q u) = Matrix.diagonal ![(Complex.normSq q * Real.exp (-2 * u) - Real.exp (2 * u) : ℂ), -((Complex.normSq q * Real.exp (-2 * u) - Real.exp (2 * u) : ℝ) : ℂ)] := by
      have n : (Complex.normSq q : ℂ) = q * (starRingEnd ℂ) q := (Complex.mul_conj q).symm
      have H : (hitchinPhi q u).conjTranspose = !![0, (exp u : ℂ); (starRingEnd ℂ) q * (exp (-u) : ℂ), 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hitchinPhi, Complex.conj_ofReal, -Complex.ofReal_exp]
      have H0 : hitchinPhi q u = !![0, q * (exp (-u) : ℂ); (exp u : ℂ), 0] := rfl
      rw [H, H0, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, -Complex.ofReal_exp, -neg_mul]
      · rw [n, ← e1', ← e2']; ring
      · rw [n, ← e1', ← e2']; ring
    refine ⟨?_, ?_, C, ?_⟩
    · simp [hitchinPhi, Matrix.trace_fin_two]
    · have : (exp (-u) : ℂ) * (exp u : ℂ) = 1 := by
        have : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
        exact_mod_cast this
      simp [hitchinPhi, Matrix.det_fin_two, -Complex.ofReal_exp]
      linear_combination q * this
    · rw [C]
      constructor
      · intro h
        have := congrFun (congrFun h 0) 0
        simp [-Complex.ofReal_exp, -neg_mul] at this
        have r : D + (Complex.normSq q * exp (-2 * u) - exp (2 * u)) = 0 := by exact_mod_cast this
        linarith
      · intro h
        have r : (D:ℂ) = (exp (2*u) : ℂ) - (Complex.normSq q : ℂ) * (exp (-2*u) : ℂ) := by exact_mod_cast h
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, -Complex.ofReal_exp, -neg_mul] <;> rw [r] <;> ring
  · intro x y h D
    have p : 0 < 1 - (x^2 + y^2) := by linarith
    have sw : (fun s => deriv (fun t => poincareU x t) s) = (fun s => deriv (fun t => poincareU t x) s) := by
      have : ∀ t, poincareU x t = poincareU t x := fun t => by unfold poincareU; rw [add_comm]
      simp only [this]
    have hD : D = 4 / (1 - (x^2+y^2))^2 := by
      show deriv (fun s => deriv (fun t => poincareU t y) s) x + deriv (fun s => deriv (fun t => poincareU x t) s) y = _
      rw [sw, d2 x y p, d2 y x (by linarith), add_comm (y^2)]
      ring
    have E : exp (2 * poincareU x y) = 4 / (1 - (x^2+y^2))^2 := by
      unfold poincareU
      have : 0 < (1 - (x^2+y^2))/2 := by positivity
      rw [show 2 * -log ((1 - (x^2+y^2))/2) = -(log ((1 - (x^2+y^2))/2) + log ((1 - (x^2+y^2))/2)) by ring,
        Real.exp_neg, exp_add, exp_log this]
      field_simp
      ring
    refine ⟨by rw [hD, E], ?_⟩
    rw [show -2 * poincareU x y = -(2 * poincareU x y) by ring, Real.exp_neg, E, hD]
    field_simp
  · intro q u D K
    have a : exp (2*u) * exp (-2*u) = 1 := by rw [← exp_add]; ring_nf; simp
    have b : exp (-2*u) * exp (-2*u) = exp (-4*u) := by rw [← exp_add]; ring_nf
    have hK : K = -1 + Complex.normSq q * exp (-4*u) := by
      show -(exp (2*u) - Complex.normSq q * exp (-2*u)) * exp (-2*u) = _
      rw [← b]; linear_combination -a
    have n := Complex.normSq_nonneg q
    have p := exp_pos (-4*u)
    refine ⟨hK, ?_, ?_, ?_⟩
    · rw [hK]; have := mul_nonneg n p.le; linarith
    · rw [hK]
      constructor
      · intro h
        have : Complex.normSq q * exp (-4*u) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact Complex.normSq_eq_zero.mp h
        · exact absurd h p.ne'
      · rintro rfl; simp
    · have c : exp (2*u) ^ 2 * exp (-4*u) = 1 := by
        rw [sq, ← exp_add, ← exp_add]; ring_nf; simp
      have d : Complex.normSq q = ‖q‖^2 := Complex.normSq_eq_norm_sq q
      rw [hK, d]
      have w := exp_pos (2*u)
      rw [← pow_lt_pow_iff_left₀ (norm_nonneg q) w.le two_ne_zero]
      constructor
      · intro h
        by_contra hc
        have := mul_le_mul_of_nonneg_right (not_lt.mp hc) p.le
        linarith
      · intro h
        have := mul_lt_mul_of_pos_right h p
        linarith
  · intro q hq u
    have n := norm_pos_iff.mpr hq
    have a : exp (2*u) = ‖q‖ := by
      show exp (2 * (log ‖q‖ / 2)) = _
      rw [mul_div_cancel₀ _ two_ne_zero, exp_log n]
    rw [show -2 * u = -(2*u) by ring, Real.exp_neg, a, Complex.normSq_eq_norm_sq]
    field_simp
    ring

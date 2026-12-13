import OMAStatements.S_mo_477957
import Mathlib
-- Credit: @pankajarm

namespace OMA.P477957

theorem normE (h φ : ℝ) (hh : 0 < h) :
    ‖((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 1 / h := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hh.le, one_div]

theorem part1 (d : ℕ) (h : ℝ) (ω : Fin d → ℝ) (α : ℝ)
      (a0 at1 att : ℂ) (ax axx : Fin d → ℂ) (φ : ℝ)
      (hh : 0 < h) (hω : (∑ k : Fin d, ω k ^ 2) = 1) :
      let E : ℂ := ((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * (φ : ℂ));
      let utt : ℂ := E * ((-(1 / h ^ 2 : ℝ) : ℂ) * a0 - (2 * Complex.I / (h : ℂ)) * at1 + att);
      let uxx : Fin d → ℂ := fun k => E * ((-(ω k ^ 2 / h ^ 2 : ℝ) : ℂ) * a0 + (2 * Complex.I * (ω k : ℂ) / (h : ℂ)) * ax k + axx k);
      -utt + (∑ k : Fin d, uxx k) - (α : ℂ) * ((‖E * a0‖ ^ 2 : ℝ) : ℂ) * (E * a0) =
        E * (((1 / (h : ℂ)) * (2 * Complex.I * (at1 + ∑ k : Fin d, (ω k : ℂ) * ax k) -
              (α : ℂ) * ((‖a0‖ ^ 2 : ℝ) : ℂ) * a0)) +
            (-att + ∑ k : Fin d, axx k)) := by
  intro E utt uxx
  have hE : ‖E‖ ^ 2 = 1 / h := normE h φ hh
  have hs : ∑ k : Fin d, uxx k = E * ((-(1 / h ^ 2 : ℝ) : ℂ) * a0 +
      (2 * Complex.I / (h : ℂ)) * ∑ k : Fin d, (ω k : ℂ) * ax k + ∑ k : Fin d, axx k) := by
    simp only [uxx]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.mul_sum]
    have h1 : ∑ k : Fin d, ((-(ω k ^ 2 / h ^ 2 : ℝ)) : ℂ) = ((-(1 / h ^ 2) : ℝ) : ℂ) := by
      have : ∑ k : Fin d, -(ω k ^ 2 / h ^ 2) = -(1 / h ^ 2) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, hω]
      exact_mod_cast this
    rw [h1]
    congr 1; congr 1; congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  simp only [utt]
  rw [norm_mul, mul_pow, hE]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp
  ring

end OMA.P477957

open OMA.P477957 in
theorem OMA.solution : type_of% @OMA.S_mo_477957.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d h ω α a0 at1 att ax axx φ hh hω
    exact part1 d h ω α a0 at1 att ax axx φ hh hω
  · intro h c f f' s hh hf
    have h1 : HasDerivAt (fun s : ℝ => ((c * s / h : ℝ) : ℂ)) ((c / h : ℝ) : ℂ) s := by
      have : HasDerivAt (fun s : ℝ => c * s / h) (c / h) s := by
        simpa using ((hasDerivAt_id s).const_mul c).div_const h
      exact this.ofReal_comp
    have h2 := ((h1.const_mul Complex.I).cexp.const_mul (((Real.sqrt h)⁻¹ : ℝ) : ℂ)).mul hf
    unfold OMA.S_mo_477957.wkbOsc
    exact h2.congr_deriv (by push_cast; ring)
  · intro b α hb
    have hd : ∀ s, HasDerivAt (fun s => ‖b s‖ ^ 2) 0 s := by
      intro s
      have := (hb s).norm_sq
      convert this using 1
      rw [Complex.inner, mul_assoc (-(Complex.I / 2) * ↑(α s) * ↑(‖b s‖ ^ 2)) (b s),
        Complex.mul_conj]
      simp [Complex.mul_re]
      left; right
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    intro s
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) s 0
  · intro b₀ α A hA
    let θ : ℝ → ℝ := fun s => -(1 / 2) * ‖b₀‖ ^ 2 * (A s - A 0)
    refine ⟨fun s => b₀ * Complex.exp ((θ s : ℂ) * Complex.I), ?_, ?_, ?_⟩
    · simp [θ]
    · intro s
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    · intro s
      have hθ : HasDerivAt θ (-(1 / 2) * ‖b₀‖ ^ 2 * α s) s := by
        exact ((hA s).sub_const (A 0)).const_mul (-(1 / 2) * ‖b₀‖ ^ 2)
      have h2 := ((hθ.ofReal_comp.mul_const Complex.I).cexp).const_mul b₀
      refine h2.congr_deriv ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      push_cast
      ring

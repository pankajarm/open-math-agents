import OMAStatements.S_mo_357914_c2
import Mathlib

namespace CuspGrad
open OMA.S_mo_357914_c2 UpperHalfPlane Filter Topology

lemma norm_cusp (τ : ℍ) : ‖cusp τ‖ = Real.exp (-τ.im) := by
  simp [cusp, Complex.norm_exp]

lemma cover (z : ℂ) : (0 < ‖z‖ ∧ ‖z‖ < 1) ↔ ∃ τ : ℍ, cusp τ = z := by
  constructor
  · rintro ⟨h0, h1⟩
    have hz : z ≠ 0 := norm_pos_iff.1 h0
    refine ⟨⟨-Complex.I * Complex.log z, ?_⟩, ?_⟩
    · have := Real.log_neg h0 h1
      simp [Complex.log_re]; exact this
    · show Complex.exp (Complex.I * (-Complex.I * Complex.log z)) = z
      have : Complex.I * (-Complex.I * Complex.log z) = Complex.log z := by
        linear_combination (-Complex.log z) * Complex.I_mul_I
      rw [this, Complex.exp_log hz]
  · rintro ⟨τ, rfl⟩
    rw [norm_cusp]
    exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith [τ.im_pos]⟩

lemma deck (τ σ : ℍ) : cusp τ = cusp σ ↔ ∃ n : ℤ, σ = (2 * Real.pi * n : ℝ) +ᵥ τ := by
  rw [eq_comm, cusp, cusp, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [UpperHalfPlane.ext_iff, coe_vadd]
  push_cast
  constructor
  · intro h
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination h
  · intro h
    rw [h]; ring

lemma grad (k : ℕ) (hk : 1 ≤ k) (τ : ℍ) : gradNorm (fun z => z ^ k) (cusp τ) = k * τ.im := by
  have hz : cusp τ ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖cusp τ‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hl : Real.log (1 / ‖cusp τ‖) = τ.im := by
    rw [norm_cusp, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold gradNorm
  rw [hl]
  have him := τ.im_pos.ne'
  simp only [deriv_pow_field, norm_mul, norm_pow, Complex.norm_natCast, Nat.add_sub_cancel]
  field_simp
  ring

lemma disp (τ : ℍ) (x : ℝ) : dist τ (x +ᵥ τ) = 2 * Real.arsinh (|x| / (2 * τ.im)) := by
  rw [UpperHalfPlane.dist_eq, vadd_im, Real.sqrt_mul_self τ.im_pos.le, coe_vadd, dist_eq_norm]
  have : (τ : ℂ) - (x + τ) = ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg]

lemma inj (τ : ℍ) : injRad τ = Real.arsinh (Real.pi / τ.im) := by
  have hy := τ.im_pos
  have key : (⨅ n : {n : ℤ // n ≠ 0}, dist τ ((2 * Real.pi * (n : ℤ) : ℝ) +ᵥ τ))
      = 2 * Real.arsinh (Real.pi / τ.im) := by
    haveI : Nonempty {n : ℤ // n ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    apply le_antisymm
    · refine (ciInf_le ⟨0, ?_⟩ (⟨1, one_ne_zero⟩ : {n : ℤ // n ≠ 0})).trans (le_of_eq ?_)
      · rintro _ ⟨n, rfl⟩; exact dist_nonneg
      · rw [disp]
        congr 2
        rw [abs_of_pos (by simp [Real.pi_pos])]
        push_cast
        field_simp
    · refine le_ciInf fun n => ?_
      rw [disp]
      have h1 : (1 : ℝ) ≤ |((n : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs n.2
      have h2 : Real.pi / τ.im ≤ |2 * Real.pi * ((n : ℤ) : ℝ)| / (2 * τ.im) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_div_iff₀ hy (by positivity)]
        have : 0 < Real.pi * τ.im := by positivity
        nlinarith
      have := Real.arsinh_le_arsinh.2 h2
      linarith
  rw [injRad, key]; ring

lemma arsinh_le {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  have := Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2 hx)
  rwa [Real.sinh_arsinh] at this

lemma lim : Tendsto (fun y : ℝ => y * Real.arsinh (Real.pi / y)) atTop (𝓝 Real.pi) := by
  have h1 := (Real.hasDerivAt_arsinh 0).tendsto_slope_zero_right
  have h2 : Tendsto (fun y : ℝ => Real.pi / y) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun y hy => div_pos Real.pi_pos hy⟩
  have h3 := (h1.comp h2).const_mul Real.pi
  simp only [Function.comp_def, zero_add, Real.arsinh_zero, sub_zero, smul_eq_mul] at h3
  norm_num at h3
  refine h3.congr' ((eventually_gt_atTop 0).mono fun y hy => ?_)
  have := Real.pi_pos.ne'
  field_simp

end CuspGrad

open CuspGrad OMA.S_mo_357914_c2 UpperHalfPlane Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_357914_c2.main := by
  refine ⟨cover, deck, fun k hk => ⟨fun τ => ⟨grad k hk τ, inj τ, ?_⟩, ?_, ?_⟩⟩
  · rw [grad k hk, inj]
    have hy := τ.im_pos
    have h := arsinh_le (div_nonneg Real.pi_pos.le hy.le)
    calc (k : ℝ) * τ.im * Real.arsinh (Real.pi / τ.im) ≤ k * τ.im * (Real.pi / τ.im) := by gcongr
      _ = k * Real.pi := by field_simp
  · rintro ⟨C, hC⟩
    let τ : ℍ := ⟨((|C| + 1 : ℝ) : ℂ) * Complex.I, by simp; positivity⟩
    have him : τ.im = |C| + 1 := by
      show (((|C| + 1 : ℝ) : ℂ) * Complex.I).im = _
      simp
    have h0 := (cover (cusp τ)).2 ⟨τ, rfl⟩
    have h := hC _ h0.1 h0.2
    rw [grad k hk, him] at h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [le_abs_self C, abs_nonneg C]
  · have h := (lim.comp (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)).const_mul (k : ℝ)
    refine h.congr fun τ => ?_
    rw [grad k hk, inj]
    simp only [Function.comp_def]; ring

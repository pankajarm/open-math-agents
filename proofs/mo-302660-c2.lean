import OMAStatements.S_mo_302660_c2
import Mathlib

namespace Sol302660
open OMA.S_mo_302660_c2 Filter Topology

noncomputable def perL (ω₁ ω₂ : ℂ) : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun := per ω₁ ω₂
  map_add' := by intro a b; simp [per]; ring
  map_smul' := by intro a b; simp [per]; ring

theorem inj {ω₁ ω₂ : ℂ} (h : LinearIndependent ℝ ![ω₁, ω₂]) : Function.Injective (perL ω₁ ω₂) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have := LinearIndependent.pair_iff.1 h a b (by simpa [perL, per] using hab)
  exact Prod.ext this.1 this.2

theorem core {ω₁ ω₂ : ℂ} (hω : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ h, e h = per ω₁ ω₂ h := by
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (perL ω₁ ω₂) (inj hω) hd).toContinuousLinearEquiv, fun h => rfl⟩

theorem finite_ball (R : ℝ) : {h : ℤ × ℤ | ‖real h‖ ≤ R}.Finite := by
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset ?_
  rintro ⟨a, b⟩ h
  have h' := Prod.norm_def (real (a, b))
  have h0 : ‖real (a, b)‖ ≤ R := h
  rw [h', max_le_iff] at h0
  have key : ∀ z : ℤ, ‖(z : ℝ)‖ ≤ R → z ∈ Set.Icc (-⌈R⌉) ⌈R⌉ := by
    intro z hz
    rw [Real.norm_eq_abs, abs_le] at hz
    have := Int.le_ceil R
    constructor
    · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ z := by push_cast; linarith
      exact_mod_cast this
    · have : (z : ℝ) ≤ (⌈R⌉ : ℤ) := by linarith
      exact_mod_cast this
  exact ⟨key a h0.1, key b h0.2⟩

end Sol302660

open Sol302660 OMA.S_mo_302660_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_302660_c2.main := by
  intro ω₁ ω₂ hω
  obtain ⟨e, he⟩ := core hω
  have hl : e (e.symm Complex.I) = Complex.I := e.apply_symm_apply _
  set l := e.symm Complex.I with hldef
  have hker : ∀ h : ℝ × ℝ, (per ω₁ ω₂ h).re = 0 ↔ ∃ r : ℝ, h = r • l := by
    intro h
    rw [← he]
    constructor
    · intro h0
      refine ⟨(e h).im, e.injective ?_⟩
      rw [map_smul, hl]
      apply Complex.ext <;> simp [h0]
    · rintro ⟨r, rfl⟩
      rw [map_smul, hl]; simp
  have hdiff : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ h : ℤ × ℤ, IsReturn ω₁ ω₂ a h →
      ‖real h - (per ω₁ ω₂ (real h)).im • l‖ ≤ ‖(e.symm : ℂ →L[ℝ] ℝ × ℝ)‖ := by
    rintro a ⟨ha0, ha1⟩ h ⟨t, s, ht, hs1, hs2, hp⟩
    have e1 : real h - (per ω₁ ω₂ (real h)).im • l = (e.symm : ℂ →L[ℝ] ℝ × ℝ) (-(s : ℂ)) := by
      apply e.injective
      have e2 : e ((e.symm : ℂ →L[ℝ] ℝ × ℝ) (-(s : ℂ))) = -(s : ℂ) := e.apply_symm_apply _
      rw [e2, map_sub, map_smul, hl, he, hp]
      apply Complex.ext <;> simp
    rw [e1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have : ‖-(s : ℂ)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_right (norm_nonneg _) this
  refine ⟨l, ⟨by rw [← he]; exact hl, hker, ⟨_, hdiff⟩, ?_⟩, ?_⟩
  · intro a ha c hc hr
    have hT : Tendsto (fun n => (per ω₁ ω₂ (real (c n))).im) atTop atTop := by
      rw [tendsto_atTop]
      intro B
      have hpos : ∀ n, 0 < (per ω₁ ω₂ (real (c n))).im := by
        intro n
        obtain ⟨t, s, ht, _, _, hp⟩ := hr n
        rw [hp]; simpa using ht
      have hf : {n | ¬ B ≤ (per ω₁ ω₂ (real (c n))).im}.Finite := by
        refine ((finite_ball (‖(e.symm : ℂ →L[ℝ] ℝ × ℝ)‖ + |B| * ‖l‖)).preimage hc.injOn).subset ?_
        intro n hn
        have hn' : (per ω₁ ω₂ (real (c n))).im < B := not_le.1 hn
        have h1 := hdiff a ha _ (hr n)
        change ‖real (c n)‖ ≤ _
        have h2 : real (c n) = (real (c n) - (per ω₁ ω₂ (real (c n))).im • l) +
          (per ω₁ ω₂ (real (c n))).im • l := by abel
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n)]
        exact mul_le_mul_of_nonneg_right (hn'.le.trans (le_abs_self B)) (norm_nonneg _)
      rw [← Nat.cofinite_eq_atTop]
      exact hf
    refine ⟨hT, ?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hz : Tendsto (fun n => ((per ω₁ ω₂ (real (c n))).im)⁻¹ * ‖(e.symm : ℂ →L[ℝ] ℝ × ℝ)‖) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hT).mul_const ‖(e.symm : ℂ →L[ℝ] ℝ × ℝ)‖
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hz
      filter_upwards [hT.eventually_gt_atTop 0] with n hn
      have h2 : ((per ω₁ ω₂ (real (c n))).im)⁻¹ • real (c n) - l =
          ((per ω₁ ω₂ (real (c n))).im)⁻¹ • (real (c n) - (per ω₁ ω₂ (real (c n))).im • l) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
      exact mul_le_mul_of_nonneg_left (hdiff a ha _ (hr n)) (inv_pos.2 hn).le
    · intro l' hl'
      rw [← hker, ← he]
      have h1 : Tendsto (fun n : ℕ => (e ((n : ℝ)⁻¹ • real (c n))).re) atTop (𝓝 (e l').re) :=
        ((Complex.continuous_re.comp e.continuous).tendsto l').comp hl'
      have h2 : Tendsto (fun n : ℕ => (e ((n : ℝ)⁻¹ • real (c n))).re) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) tendsto_inv_atTop_nhds_zero_nat
        obtain ⟨t, s, ht, hs1, hs2, hp⟩ := hr n
        rw [map_smul, he, hp]
        have : ((n : ℝ)⁻¹ • (Complex.I * t - s : ℂ)).re = (n : ℝ)⁻¹ * (-s) := by simp
        rw [this, norm_mul, norm_inv, Real.norm_natCast]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [norm_neg, Real.norm_eq_abs, abs_le]
        obtain ⟨ha0, ha1⟩ := ha
        constructor <;> linarith
      exact tendsto_nhds_unique h1 h2
  · rintro l' ⟨h1, _⟩
    apply e.injective
    rw [he, h1, hl]

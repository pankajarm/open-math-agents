import OMAStatements.S_mo_354122_c2
import Mathlib

open Complex OMA.S_mo_354122_c2
open scoped ContDiff

namespace W4b354122

/-- The Cauchy-Riemann equations in two variables. -/
theorem cr {F : ℂ × ℂ → ℂ} (hF : Differentiable ℝ F) :
    Differentiable ℂ F ↔ ∀ z, dbar (1, 0) F z = 0 ∧ dbar (0, 1) F z = 0 := by
  constructor
  · intro h z
    have e := (h z).fderiv_restrictScalars ℝ
    have key (v : ℂ × ℂ) : dbar v F z = 0 := by
      unfold dbar
      rw [e]
      simp only [ContinuousLinearMap.coe_restrictScalars']
      rw [map_smul, smul_eq_mul, ← mul_assoc, I_mul_I]
      ring
    exact ⟨key _, key _⟩
  · intro h z
    rw [differentiableAt_iff_restrictScalars ℝ (hF z)]
    obtain ⟨h1, h2⟩ := h z
    unfold dbar at h1 h2
    set L := fderiv ℝ F z with hL
    refine ⟨(L (1, 0)) • ContinuousLinearMap.fst ℂ ℂ ℂ + (L (0, 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ, ?_⟩
    have e1 : L (I, 0) = I * L (1, 0) := by
      have : (I • ((1 : ℂ), (0 : ℂ))) = (I, 0) := by simp
      rw [this] at h1
      linear_combination (-2 * I) * h1 + L (I, 0) * I_mul_I
    have e2 : L (0, I) = I * L (0, 1) := by
      have : (I • ((0 : ℂ), (1 : ℂ))) = (0, I) := by simp
      rw [this] at h2
      linear_combination (-2 * I) * h2 + L (0, I) * I_mul_I
    ext v
    · have : ((v : ℂ), (0 : ℂ)) = v.re • ((1 : ℂ), (0 : ℂ)) + v.im • (I, (0 : ℂ)) := by
        ext <;> simp
      change L (1, 0) * v + L (0, 1) * 0 = L (v, 0)
      rw [this, map_add, map_smul, map_smul, e1, real_smul, real_smul]
      nth_rw 1 [← re_add_im v]
      ring
    · have : ((0 : ℂ), (v : ℂ)) = v.re • ((0 : ℂ), (1 : ℂ)) + v.im • ((0 : ℂ), I) := by
        ext <;> simp
      change L (1, 0) * 0 + L (0, 1) * v = L (0, v)
      rw [this, map_add, map_smul, map_smul, e2, real_smul, real_smul]
      nth_rw 1 [← re_add_im v]
      ring

theorem dbar_mul (v : ℂ × ℂ) {F g : ℂ × ℂ → ℂ} (hF : Differentiable ℝ F) (hg : Differentiable ℝ g)
    (z : ℂ × ℂ) : dbar v (fun z => F z * g z) z = F z * dbar v g z + g z * dbar v F z := by
  unfold dbar
  rw [fderiv_fun_mul (hF z) (hg z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem unique (g g' A₁ A₂ : ℂ × ℂ → ℂ) (h : IsGauge g A₁ A₂) (hs : ContDiff ℝ ∞ g')
    (h0 : ∀ z, g' z ≠ 0) :
    IsGauge g' A₁ A₂ ↔ Differentiable ℂ fun z => g' z / g z := by
  obtain ⟨gs, g0, a1, a2⟩ := h
  have dg : Differentiable ℝ g := gs.differentiable (by simp)
  have dg' : Differentiable ℝ g' := hs.differentiable (by simp)
  have dF : Differentiable ℝ fun z => g' z / g z := by
    simp only [div_eq_mul_inv]
    exact dg'.mul (dg.inv g0)
  have e (v : ℂ × ℂ) (z : ℂ × ℂ) :
      dbar v g' z = g' z / g z * dbar v g z + g z * dbar v (fun z => g' z / g z) z := by
    rw [← dbar_mul v dF dg]
    congr 1
    funext z
    rw [div_mul_cancel₀ _ (g0 z)]
  have iff (v : ℂ × ℂ) (z : ℂ × ℂ) :
      -dbar v g z * (g z)⁻¹ = -dbar v g' z * (g' z)⁻¹ ↔ dbar v (fun z => g' z / g z) z = 0 := by
    have n1 := g0 z
    have n2 := h0 z
    rw [e v z]
    constructor
    · intro h
      have h : g z * dbar v (fun z => g' z / g z) z * (g' z)⁻¹ = 0 := by
        have t : g' z / g z * dbar v g z * (g' z)⁻¹ = dbar v g z * (g z)⁻¹ := by
          field_simp
        linear_combination h - t
      simpa [n1, n2] using h
    · intro h
      rw [h]
      field_simp
      ring
  rw [cr dF]
  constructor
  · rintro ⟨_, _, b1, b2⟩ z
    exact ⟨(iff _ z).mp ((a1 z).symm.trans (b1 z)), (iff _ z).mp ((a2 z).symm.trans (b2 z))⟩
  · intro h
    exact ⟨hs, h0, fun z => (a1 z).trans ((iff _ z).mpr (h z).1),
      fun z => (a2 z).trans ((iff _ z).mpr (h z).2)⟩

/-- `b₁ z₁ + b₂ z₂ - c₁ z̄₁ - c₂ z̄₂`. -/
noncomputable def lin (b₁ b₂ c₁ c₂ : ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  (b₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + b₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).restrictScalars ℝ -
    (c₁ • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      c₂ • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem lin_apply (b₁ b₂ c₁ c₂ : ℂ) (z : ℂ × ℂ) : lin b₁ b₂ c₁ c₂ z =
    b₁ * z.1 + b₂ * z.2 - (c₁ * (starRingEnd ℂ) z.1 + c₂ * (starRingEnd ℂ) z.2) := by
  simp [lin]

theorem gauge_lin (b₁ b₂ c₁ c₂ : ℂ) :
    IsGauge (fun z => exp (lin b₁ b₂ c₁ c₂ z)) (fun _ => c₁) (fun _ => c₂) := by
  have d (z : ℂ × ℂ) := ((lin b₁ b₂ c₁ c₂).hasFDerivAt (x := z)).cexp.fderiv
  refine ⟨((lin b₁ b₂ c₁ c₂).contDiff).cexp, fun z => exp_ne_zero _, fun z => ?_, fun z => ?_⟩
  · unfold dbar
    rw [d z]
    have := exp_ne_zero (lin b₁ b₂ c₁ c₂ z)
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [lin_apply _ _ _ _ (1, 0), lin_apply _ _ _ _ (I • (1, 0))]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, map_one, map_zero, conj_I, add_zero]
    field_simp
    linear_combination (b₁ + c₁) * I_sq
  · unfold dbar
    rw [d z]
    have := exp_ne_zero (lin b₁ b₂ c₁ c₂ z)
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [lin_apply _ _ _ _ (0, 1), lin_apply _ _ _ _ (I • (0, 1))]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, map_one, map_zero, conj_I, zero_add]
    field_simp
    linear_combination (b₂ + c₂) * I_sq

/-- A nonvanishing entire function with constant multipliers along `1` and `i`. -/
theorem entire (φ : ℂ → ℂ) (c : ℂ) (hd : Differentiable ℂ φ) (h0 : ∀ z, φ z ≠ 0)
    (h1 : ∀ z, φ (z + 1) = exp c * φ z) (h2 : ∀ z, φ (z + I) = exp (-(c * I)) * φ z) :
    InLattice c := by
  let ψ : ℂ → ℂ := fun z => deriv φ z / φ z
  have dψ : Differentiable ℂ ψ := hd.deriv.div hd h0
  have per (w k : ℂ) (hk : k ≠ 0) (h : ∀ z, φ (z + w) = k * φ z) (z : ℂ) : ψ (z + w) = ψ z := by
    have e : deriv φ (z + w) = k * deriv φ z := by
      rw [← deriv_comp_add_const, ← deriv_const_mul_field]
      congr 1
      funext z
      exact h z
    change deriv φ (z + w) / φ (z + w) = deriv φ z / φ z
    rw [e, h, mul_div_mul_left _ _ hk]
  have p1 : Function.Periodic ψ 1 := per 1 _ (exp_ne_zero _) h1
  have p2 : Function.Periodic ψ I := per I _ (exp_ne_zero _) h2
  have bd : Bornology.IsBounded (Set.range ψ) := by
    have K : IsCompact (ψ '' (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1)) :=
      (isCompact_Icc.reProdIm isCompact_Icc).image dψ.continuous
    refine K.isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨z - ⌊z.re⌋ * 1 - ⌊z.im⌋ * I, ?_, ?_⟩
    · rw [mem_reProdIm]
      simp only [sub_re, sub_im, mul_re, mul_im, intCast_re, intCast_im, one_re, one_im, I_re, I_im]
      have a := Int.floor_le z.re
      have b := Int.lt_floor_add_one z.re
      have c := Int.floor_le z.im
      have d := Int.lt_floor_add_one z.im
      constructor <;> constructor <;> linarith
    · rw [p2.sub_int_mul_eq, p1.sub_int_mul_eq]
  let b := ψ 0
  have hb (z : ℂ) : deriv φ z = b * φ z := by
    have : ψ z = b := dψ.apply_eq_apply_of_bounded bd z 0
    rw [← this]
    exact (div_mul_cancel₀ _ (h0 z)).symm
  have form (z : ℂ) : φ z = φ 0 * exp (b * z) := by
    let χ : ℂ → ℂ := fun z => φ z * exp (-(b * z))
    have hχ (z : ℂ) : HasDerivAt χ 0 z := by
      have h1 := (hd z).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => -(b * z)) (-(b * 1)) z := ((hasDerivAt_id z).const_mul b).neg
      refine (h1.mul h2.cexp).congr_deriv ?_
      rw [hb]
      ring
    have e : χ z = χ 0 :=
      is_const_of_deriv_eq_zero (fun z => (hχ z).differentiableAt) (fun z => (hχ z).deriv) z 0
    have e : φ z * exp (-(b * z)) = φ 0 := by simpa [χ] using e
    rw [← e, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have e1 : exp b = exp c := by
    have := h1 0
    rw [form (0 + 1), zero_add, mul_one, mul_comm] at this
    exact mul_right_cancel₀ (h0 0) this
  have e2 : exp (b * I) = exp (-(c * I)) := by
    have := h2 0
    rw [form (0 + I), zero_add, mul_comm] at this
    exact mul_right_cancel₀ (h0 0) this
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp e1
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp e2
  refine ⟨m, -n, ?_⟩
  push_cast
  linear_combination (-1 / 2 : ℂ) * hn - (I / 2) * hm + ((b + c) / 2 - m * Real.pi) * I_mul_I

theorem conj_lat {c : ℂ} (h : InLattice c) :
    exp ((starRingEnd ℂ) c - c) = 1 ∧ exp ((starRingEnd ℂ) c * I + c * I) = 1 := by
  obtain ⟨m, n, rfl⟩ := h
  constructor
  · rw [exp_eq_one_iff]
    refine ⟨-n, ?_⟩
    simp only [map_mul, map_add, conj_ofReal, conj_I, map_intCast]
    push_cast
    ring
  · rw [exp_eq_one_iff]
    refine ⟨m, ?_⟩
    simp only [map_mul, map_add, conj_ofReal, conj_I, map_intCast]
    ring

end W4b354122

open W4b354122

theorem OMA.solution : type_of% @OMA.S_mo_354122_c2.main := by
  refine ⟨fun c₁ c₂ => ⟨fun z => ?_, _, gauge_lin 0 0 c₁ c₂⟩, fun c₁ c₂ => ⟨?_, ?_⟩, unique⟩
  · simp [dbar]
  · rintro ⟨g, hg, per⟩
    have hF := (unique _ g _ _ (gauge_lin 0 0 c₁ c₂) hg.1 hg.2.1).mp hg
    have nz (z : ℂ × ℂ) : g z / exp (lin 0 0 c₁ c₂ z) ≠ 0 := div_ne_zero (hg.2.1 z) (exp_ne_zero _)
    have shift (z w : ℂ × ℂ) (h : g (z + w) = g z) :
        g (z + w) / exp (lin 0 0 c₁ c₂ (z + w)) =
          exp (-(lin 0 0 c₁ c₂ w)) * (g z / exp (lin 0 0 c₁ c₂ z)) := by
      rw [h, map_add, exp_add, exp_neg]
      have := exp_ne_zero (lin 0 0 c₁ c₂ z)
      have := exp_ne_zero (lin 0 0 c₁ c₂ w)
      field_simp
    constructor
    · refine entire (fun z => g (z, 0) / exp (lin 0 0 c₁ c₂ (z, 0))) c₁
        (hF.comp (differentiable_id.prodMk (differentiable_const _))) (fun z => nz _) ?_ ?_
      · intro z
        have := shift (z, 0) (1, 0) (per _).1
        rw [lin_apply _ _ _ _ (1, 0)] at this
        simpa using this
      · intro z
        have := shift (z, 0) (I, 0) (per _).2.1
        rw [lin_apply _ _ _ _ (I, 0)] at this
        simpa using this
    · refine entire (fun z => g (0, z) / exp (lin 0 0 c₁ c₂ (0, z))) c₂
        (hF.comp ((differentiable_const _).prodMk differentiable_id)) (fun z => nz _) ?_ ?_
      · intro z
        have := shift (0, z) (0, 1) (per _).2.2.1
        rw [lin_apply _ _ _ _ (0, 1)] at this
        simpa using this
      · intro z
        have := shift (0, z) (0, I) (per _).2.2.2
        rw [lin_apply _ _ _ _ (0, I)] at this
        simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨_, gauge_lin ((starRingEnd ℂ) c₁) ((starRingEnd ℂ) c₂) c₁ c₂, fun z => ?_⟩
    have add (w : ℂ × ℂ) (h : exp (lin ((starRingEnd ℂ) c₁) ((starRingEnd ℂ) c₂) c₁ c₂ w) = 1) :
        exp (lin ((starRingEnd ℂ) c₁) ((starRingEnd ℂ) c₂) c₁ c₂ (z + w)) =
          exp (lin ((starRingEnd ℂ) c₁) ((starRingEnd ℂ) c₂) c₁ c₂ z) := by
      rw [map_add, exp_add, h, mul_one]
    refine ⟨add _ ?_, add _ ?_, add _ ?_, add _ ?_⟩
    · rw [lin_apply]; simpa using (conj_lat h1).1
    · rw [lin_apply]; simpa using (conj_lat h1).2
    · rw [lin_apply]; simpa using (conj_lat h2).1
    · rw [lin_apply]; simpa using (conj_lat h2).2

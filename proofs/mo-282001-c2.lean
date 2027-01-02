import OMAStatements.S_mo_282001_c2
import Mathlib

namespace Robin282001

open intervalIntegral MeasureTheory Set

/-- Integration by parts against a primitive `G` with derivative `r`. -/
theorem ibp (G r φ : ℝ → ℝ) (hG : ∀ x, HasDerivAt G (r x) x) (hr : Continuous r) (hφ : ContDiff ℝ 1 φ) :
    ∫ x in (0 : ℝ)..1, G x * deriv φ x = G 1 * φ 1 - G 0 * φ 0 - ∫ x in (0 : ℝ)..1, r x * φ x := by
  have hφd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable one_ne_zero) x).hasDerivAt
  exact integral_mul_deriv_eq_deriv_mul (fun x _ => hG x) (fun x _ => hφd x)
    (hr.intervalIntegrable (μ := volume) 0 1) ((hφ.continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 1)

/-- du Bois-Reymond: a continuous `h` orthogonal to all `φ'` with `φ 0 = φ 1 = 0` is constant on `[0,1]`. -/
theorem dbr (h : ℝ → ℝ) (hh : Continuous h)
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 → φ 1 = 0 → ∫ x in (0 : ℝ)..1, h x * deriv φ x = 0) :
    EqOn h (fun _ => ∫ t in (0 : ℝ)..1, h t) (Icc 0 1) := by
  set m := ∫ t in (0 : ℝ)..1, h t with hm
  set φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (h t - m) with hφ
  have hcont : Continuous (fun t => h t - m) := hh.sub continuous_const
  have hder : ∀ x, HasDerivAt φ (h x - m) x := fun x =>
    (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv φ = fun x => h x - m := funext fun x => (hder x).deriv
  have hφC : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hder x).differentiableAt, by rw [hderiv]; exact hcont⟩
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1 : φ 1 = 0 := by
    simp only [hφ]
    rw [integral_sub (hh.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const]
    simp [hm]
  have key := H φ hφC h0 h1
  rw [hderiv] at key
  -- ∫ (h - m)^2 = ∫ h (h - m) - m ∫ (h - m) = 0
  have hsq : ∫ x in (0 : ℝ)..1, (h x - m) ^ 2 = 0 := by
    have e : ∀ x, (h x - m) ^ 2 = h x * (h x - m) - m * (h x - m) := fun x => by ring
    simp_rw [e]
    rw [integral_sub (f := fun x => h x * (h x - m)) (g := fun x => m * (h x - m))
      ((hh.mul hcont).intervalIntegrable (μ := volume) 0 1) ((continuous_const.mul hcont).intervalIntegrable (μ := volume) 0 1),
      key, intervalIntegral.integral_const_mul, integral_sub (hh.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const]
    simp [hm]
  rw [integral_of_le zero_le_one] at hsq
  have hae : (fun x => (h x - m) ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      ((hcont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).1 hsq
  have hae' : (fun x => (h x - m) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
  have heq : EqOn (fun x => (h x - m) ^ 2) 0 (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo (hcont.pow 2).continuousOn continuousOn_const
  have heq' : EqOn h (fun _ => m) (Ioo 0 1) := fun x hx => by
    have := heq hx
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
    exact this
  have := heq'.closure hh continuous_const
  rwa [closure_Ioo zero_ne_one] at this

end Robin282001

open intervalIntegral MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_282001_c2.main := by
  intro u f a b c g₀ g₁ ha hu hf hweak
  have hud : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have huc : Continuous u := hu.continuous
  set r : ℝ → ℝ := fun x => c * u x - f x with hr
  have hrc : Continuous r := (continuous_const.mul huc).sub hf
  set F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, r t with hF
  have hFd : ∀ x, HasDerivAt F (r x) x := fun x => (hrc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  -- weak form rewritten
  have hw : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      (∫ x in (0 : ℝ)..1, deriv u x * deriv φ x) + ∫ x in (0 : ℝ)..1, r x * φ x =
        (g₁ - b * u 1) / a * φ 1 + (g₀ - b * u 0) / a * φ 0 := by
    intro φ hφ
    have hφc : Continuous φ := hφ.continuous
    have hφd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    rw [← hweak φ hφ, ← integral_add (f := fun x => deriv u x * deriv φ x) (g := fun x => r x * φ x)
      ((hud.mul hφd).intervalIntegrable (μ := volume) 0 1) ((hrc.mul hφc).intervalIntegrable (μ := volume) 0 1)]
    congr 1
    ext x
    simp only [hr]
    ring
  -- step 1: u' - F is constant on [0,1]
  have hconst := Robin282001.dbr (fun x => deriv u x - F x) (hud.sub hFc) (by
    intro φ hφ h0 h1
    have hφd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    have e1 := hw φ hφ
    have e2 := Robin282001.ibp F r φ hFd hrc hφ
    rw [h0, h1] at e1 e2
    simp only [mul_zero, add_zero, sub_zero] at e1 e2
    have : ∫ x in (0 : ℝ)..1, (deriv u x - F x) * deriv φ x =
        (∫ x in (0 : ℝ)..1, deriv u x * deriv φ x) - ∫ x in (0 : ℝ)..1, F x * deriv φ x := by
      rw [← integral_sub (f := fun x => deriv u x * deriv φ x) (g := fun x => F x * deriv φ x)
        ((hud.mul hφd).intervalIntegrable (μ := volume) 0 1) ((hFc.mul hφd).intervalIntegrable (μ := volume) 0 1)]
      congr 1; ext x; ring
    rw [this, e2]
    linarith)
  set m := ∫ t in (0 : ℝ)..1, (deriv u t - F t) with hm
  have hG : EqOn (deriv u) (fun x => F x + m) (Icc 0 1) := fun x hx => by
    have := hconst hx
    simp only at this
    linarith
  have hGd : ∀ x, HasDerivAt (fun y => F y + m) (r x) x := fun x => (hFd x).add_const m
  refine ⟨fun x hx => ((hGd x).hasDerivWithinAt).congr_of_mem hG hx, ?_⟩
  -- boundary conditions
  have bc : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      (F 1 + m) * φ 1 - (F 0 + m) * φ 0 = (g₁ - b * u 1) / a * φ 1 + (g₀ - b * u 0) / a * φ 0 := by
    intro φ hφ
    have e1 := hw φ hφ
    have e2 := Robin282001.ibp (fun y => F y + m) r φ hGd hrc hφ
    have e3 : ∫ x in (0 : ℝ)..1, deriv u x * deriv φ x = ∫ x in (0 : ℝ)..1, (F x + m) * deriv φ x := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      show deriv u x * deriv φ x = (F x + m) * deriv φ x
      rw [hG hx]
    rw [e3, e2] at e1
    linarith
  have hu0 : deriv u 0 = F 0 + m := hG ⟨le_rfl, zero_le_one⟩
  have hu1 : deriv u 1 = F 1 + m := hG ⟨zero_le_one, le_rfl⟩
  have b1 := bc id contDiff_id
  have b0 := bc (fun x => 1 - x) (contDiff_const.sub contDiff_id)
  simp only [id] at b1 b0
  norm_num at b1 b0
  rw [hu0, hu1]
  constructor
  · field_simp at b0
    linarith
  · field_simp at b1
    linarith

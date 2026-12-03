import OMAStatements.S_mo_458307
import Mathlib

namespace P458307
open MeasureTheory OMA.S_mo_458307
open scoped LineDeriv SchwartzMap FourierTransform

noncomputable def mult {d : ℕ} (ξ : Space d) : ℂ :=
  ∑ i : Fin d, (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I) *
    (((inner ℝ ξ (yDirection i) : ℝ) : ℂ) * ((inner ℝ ξ (xDirection i) : ℝ) : ℂ))

lemma integrable_schwartz_smul {d : ℕ} (φ : 𝓢(Space d, ℂ)) (H : Lp ℂ 2 (volume : Measure (Space d))) :
    Integrable (fun ξ => φ ξ • H ξ) := by
  have := (φ.memLp 2 (volume : Measure (Space d))).integrable_mul (Lp.memLp H)
  simp only [smul_eq_mul]; exact this

lemma key {d : ℕ} (f g : Lp ℂ 2 (volume : Measure (Space d)))
    (h : (g : 𝓢'(Space d, ℂ)) = mixed (f : 𝓢'(Space d, ℂ))) (φ : 𝓢(Space d, ℂ)) :
    ∫ ξ, φ ξ • (𝓕 g) ξ = ∫ ξ, (mult ξ * φ ξ) • (𝓕 f) ξ := by
  have hx : ∀ i : Fin d, (fun ξ : Space d => ((inner ℝ ξ (xDirection i) : ℝ) : ℂ)).HasTemperateGrowth := by
    intro i; fun_prop
  have hy : ∀ i : Fin d, (fun ξ : Space d => ((inner ℝ ξ (yDirection i) : ℝ) : ℂ)).HasTemperateGrowth := by
    intro i; fun_prop
  have hm : (mult (d := d)).HasTemperateGrowth := by
    unfold mult; fun_prop
  have e1 := Lp.fourier_toTemperedDistribution_eq g
  have e2 := Lp.fourier_toTemperedDistribution_eq f
  have hr : ∫ ξ, (mult ξ * φ ξ) • (𝓕 f) ξ =
      ∫ ξ, (SchwartzMap.smulLeftCLM ℂ mult φ) ξ • (𝓕 f) ξ := by
    congr 1; ext ξ; rw [SchwartzMap.smulLeftCLM_apply_apply hm]; rfl
  have hs : SchwartzMap.smulLeftCLM ℂ mult φ = ∑ i : Fin d,
      ((2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I)) •
        SchwartzMap.smulLeftCLM ℂ (fun ξ : Space d => ((inner ℝ ξ (yDirection i) : ℝ) : ℂ))
        (SchwartzMap.smulLeftCLM ℂ (fun ξ : Space d => ((inner ℝ ξ (xDirection i) : ℝ) : ℂ)) φ) := by
    ext ξ
    simp only [SchwartzMap.smulLeftCLM_apply_apply hm, SchwartzMap.sum_apply,
      SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply (hx _),
      SchwartzMap.smulLeftCLM_apply_apply (hy _), mult, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hr, ← Lp.toTemperedDistribution_apply, ← e1, h, ← Lp.toTemperedDistribution_apply, ← e2, hs]
  simp only [mixed, map_sum, map_smul]
  rw [FourierTransform.fourier_sum]
  simp [TemperedDistribution.fourier_lineDerivOp_eq, smul_smul]

lemma mult_star {d : ℕ} (ξ : Space d) : star (mult ξ) = mult ξ := by
  unfold mult
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_mul', Complex.star_def, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma mult_cont {d : ℕ} : Continuous (mult (d := d)) := by
  unfold mult; fun_prop

end P458307

open MeasureTheory OMA.S_mo_458307 P458307 in
open scoped LineDeriv SchwartzMap FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_458307.main := by
  intro d _ f g h
  have hae : ∀ᵐ ξ, (𝓕 g) ξ = mult ξ * (𝓕 f) ξ := by
    have hloc : LocallyIntegrable (fun ξ => (𝓕 g) ξ - mult ξ * (𝓕 f) ξ) volume := by
      have h1 : LocallyIntegrable (fun ξ => (𝓕 g) ξ) volume :=
        (Lp.memLp (𝓕 g)).locallyIntegrable (by norm_num)
      have h2 : LocallyIntegrable (fun ξ => mult ξ * (𝓕 f) ξ) volume := by
        rw [← locallyIntegrableOn_univ]
        exact ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ |>.continuousOn_mul
          mult_cont.continuousOn isClosed_univ.isLocallyClosed
      exact h1.sub h2
    have := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    · filter_upwards [this] with ξ hξ
      exact sub_eq_zero.mp hξ
    intro χ hχ hχc
    have hψc : HasCompactSupport (fun ξ => (χ ξ : ℂ)) := hχc.comp_left Complex.ofReal_zero
    have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ => (χ ξ : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
    set φ : 𝓢(Space d, ℂ) := hψc.toSchwartzMap hψd with hφ
    have hφx : ∀ ξ, φ ξ = (χ ξ : ℂ) := fun ξ => rfl
    have k := key f g h φ
    have i1 := integrable_schwartz_smul φ (𝓕 g)
    have i2 : Integrable (fun ξ => (mult ξ * φ ξ) • (𝓕 f) ξ) volume := by
      have hm : (mult (d := d)).HasTemperateGrowth := by unfold mult; fun_prop
      have := integrable_schwartz_smul (SchwartzMap.smulLeftCLM ℂ mult φ) (𝓕 f)
      refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
    calc ∫ ξ, χ ξ • ((𝓕 g) ξ - mult ξ * (𝓕 f) ξ)
        = ∫ ξ, (φ ξ • (𝓕 g) ξ - (mult ξ * φ ξ) • (𝓕 f) ξ) := by
          congr 1; ext ξ; rw [hφx]; simp only [Complex.real_smul, smul_eq_mul]; ring
      _ = 0 := by rw [integral_sub i1 i2, k, sub_self]
  calc ∫ z, star (f z) * g z = inner ℂ f g := by
        rw [L2.inner_def]; congr 1; ext z; simp [RCLike.inner_apply]; ring
    _ = inner ℂ (𝓕 f) (𝓕 g) := (Lp.inner_fourier_eq f g).symm
    _ = ∫ z, star ((𝓕 f) z) * (𝓕 g) z := by
        rw [L2.inner_def]; congr 1; ext z; simp [RCLike.inner_apply]; ring
    _ = ∫ z, star ((𝓕 g) z) * (𝓕 f) z := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with z hz
        rw [hz, star_mul', mult_star]; ring
    _ = inner ℂ (𝓕 g) (𝓕 f) := by
        rw [L2.inner_def]; congr 1; ext z; simp [RCLike.inner_apply]; ring
    _ = inner ℂ g f := Lp.inner_fourier_eq g f
    _ = ∫ z, f z * star (g z) := by
        rw [L2.inner_def]; congr 1


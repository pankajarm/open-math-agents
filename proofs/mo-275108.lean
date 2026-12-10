import OMAStatements.S_mo_275108
import Mathlib

namespace OMA.P275108

open MeasureTheory OMA.S_mo_275108

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_cont : Continuous phase := by
  unfold phase; fun_prop

theorem freq_cont : Continuous frequency := by
  unfold frequency
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem mem_slab (C K : ℝ) (hC : 0 < C) (hK : 1 ≤ K) (p : ℝ × ℝ) (hp : p ∈ strip C K) :
    frequency p ∈ slab (C ^ 2 / K) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hK0 : 0 < K := by linarith
  have e0 : (frequency p) 0 = p.1 := by simp [frequency]
  have e1 : (frequency p) 1 = p.1 ^ 2 + p.2 ^ 2 := by simp [frequency]
  refine ⟨by rw [e0]; exact h1, ?_⟩
  rw [e0, e1]
  refine ⟨by nlinarith, ?_⟩
  have hp2 : p.2 * K < C := by rwa [lt_div_iff₀ hK0] at h3
  rw [le_div_iff₀ hK0]
  have : 0 ≤ p.2 := h2.1
  have h0 : 0 ≤ p.2 * K := by positivity
  have := mul_self_lt_mul_self h0 hp2
  have : p.2 ^ 2 * K ^ 2 ≤ C ^ 2 := by nlinarith
  nlinarith

end OMA.P275108

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_275108.main := by
  intro C K y hC hK g hg φ hφ
  set ψ := FourierTransform.fourier φ with hψ
  set S := OMA.S_mo_275108.strip C K
  have hinv : ∀ w, ∫ q, OMA.S_mo_275108.phase (inner ℝ q w) * ψ q = φ w := by
    intro w
    have h1 : (FourierTransformInv.fourierInv ψ) w = φ w := by
      rw [hψ, FourierPair.fourierInv_fourier_eq]
    rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp [OMA.S_mo_275108.phase, smul_eq_mul]
  set F : OMA.S_mo_275108.Plane → ℝ × ℝ → ℂ := fun q p =>
    ψ q * (g p * OMA.S_mo_275108.phase (p.2 * y) *
      OMA.S_mo_275108.phase (inner ℝ q (OMA.S_mo_275108.frequency p)))
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict S)) := by
    have hb : Integrable (fun z : OMA.S_mo_275108.Plane × (ℝ × ℝ) => ‖ψ z.1‖ * ‖g z.2‖)
        (volume.prod (volume.restrict S)) :=
      Integrable.mul_prod ψ.integrable.norm hg.norm
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have c1 : Continuous fun z : OMA.S_mo_275108.Plane × (ℝ × ℝ) => ψ z.1 :=
        ψ.continuous.comp continuous_fst
      have c2 : Continuous fun z : OMA.S_mo_275108.Plane × (ℝ × ℝ) =>
          OMA.S_mo_275108.phase (z.2.2 * y) :=
        OMA.P275108.phase_cont.comp (by fun_prop)
      have c3 : Continuous fun z : OMA.S_mo_275108.Plane × (ℝ × ℝ) =>
          OMA.S_mo_275108.phase (inner ℝ z.1 (OMA.S_mo_275108.frequency z.2)) :=
        OMA.P275108.phase_cont.comp (continuous_fst.inner
          (OMA.P275108.freq_cont.comp continuous_snd))
      have m2 : AEStronglyMeasurable (fun z : OMA.S_mo_275108.Plane × (ℝ × ℝ) => g z.2)
          (volume.prod (volume.restrict S)) := hg.aestronglyMeasurable.comp_snd
      exact c1.aestronglyMeasurable.mul ((m2.mul c2.aestronglyMeasurable).mul
        c3.aestronglyMeasurable)
    · simp only [F, Function.uncurry, norm_mul, OMA.P275108.phase_norm, mul_one, le_refl]
  have step1 : ∀ q, ψ q * OMA.S_mo_275108.extension C K y g q = ∫ p in S, F q p := by
    intro q
    simp only [OMA.S_mo_275108.extension, F]
    rw [integral_const_mul]
  simp_rw [step1]
  rw [integral_integral_swap hF]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p hp
  have : ∀ q, F q p = (g p * OMA.S_mo_275108.phase (p.2 * y)) *
      (OMA.S_mo_275108.phase (inner ℝ q (OMA.S_mo_275108.frequency p)) * ψ q) := by
    intro q; simp only [F]; ring
  simp_rw [this]
  rw [integral_const_mul, hinv, hφ _ (OMA.P275108.mem_slab C K hC hK p hp), mul_zero]

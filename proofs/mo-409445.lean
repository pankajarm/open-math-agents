import OMAStatements.S_mo_409445
import Mathlib

namespace OMA.W221

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform ContDiff

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def ker (g : E1 → ℂ) (n : ℕ) (z : E1 × E1) : ℂ :=
  g z.1 * (Complex.exp (((-2 * Real.pi * inner ℝ z.2 (((n:ℝ)+1) • z.1) : ℝ) : ℂ) * Complex.I)
    * g z.2)

theorem norm_ker (g : E1 → ℂ) (n : ℕ) (z : E1 × E1) : ‖ker g n z‖ = ‖g z.1‖ * ‖g z.2‖ := by
  rw [ker, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem exists_g : ∃ g : 𝓢(E1, ℂ), g 0 ≠ 0 := by
  let φ : ContDiffBump (0 : E1) := default
  have h1 : HasCompactSupport (fun x : E1 => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ ∞ (fun x : E1 => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  refine ⟨h1.toSchwartzMap h2, ?_⟩
  have : φ 0 ≠ 0 := (φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)).ne'
  simpa using this

theorem sq_int (f : 𝓢(E1, ℂ)) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (f.memLp 2).1).1 (f.memLp 2)

theorem opbound (g f : 𝓢(E1, ℂ)) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) :
    (∫ x, ‖∫ y, (ker g n (x, y) - 0) * f y‖ ^ 2) ≤ B ^ 4 / ((n:ℝ) + 1) * ∫ y, ‖f y‖ ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hc : (0:ℝ) < (n:ℝ) + 1 := by positivity
  set h : 𝓢(E1, ℂ) := SchwartzMap.smulLeftCLM ℂ (g : E1 → ℂ) f with hdef
  have hh : ∀ y, h y = g y * f y := by
    intro y
    rw [hdef, SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]
  have hin : ∀ x, (∫ y, (ker g n (x, y) - 0) * f y) = g x * (𝓕 h) (((n:ℝ)+1) • x) := by
    intro x
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
    congr 1
    funext y
    simp only [ker, hh, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hFint : Integrable (fun x => ‖(𝓕 h) (((n:ℝ)+1) • x)‖ ^ 2) :=
    (integrable_comp_smul_iff volume (fun x => ‖(𝓕 h) x‖ ^ 2) hc.ne').2 (sq_int (𝓕 h))
  have h1 : (∫ x, ‖∫ y, (ker g n (x, y) - 0) * f y‖ ^ 2) ≤
      ∫ x, B ^ 2 * ‖(𝓕 h) (((n:ℝ)+1) • x)‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall (fun x => by positivity))
      (hFint.const_mul _) (Eventually.of_forall (fun x => ?_))
    change ‖∫ y, (ker g n (x, y) - 0) * f y‖ ^ 2 ≤ B ^ 2 * ‖(𝓕 h) (((n:ℝ)+1) • x)‖ ^ 2
    rw [hin x, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (by positivity)
  have h2 : (∫ x, ‖(𝓕 h) (((n:ℝ)+1) • x)‖ ^ 2) = ((n:ℝ)+1)⁻¹ * ∫ x, ‖h x‖ ^ 2 := by
    have e := Measure.integral_comp_smul volume (fun x : E1 => ‖(𝓕 h) x‖ ^ 2) ((n:ℝ)+1)
    beta_reduce at e
    rw [e, SchwartzMap.integral_norm_sq_fourier]
    simp [abs_of_pos hc]
  have h3 : (∫ x, ‖h x‖ ^ 2) ≤ ∫ x, B ^ 2 * ‖f x‖ ^ 2 := by
    refine integral_mono (sq_int h) ((sq_int f).const_mul _) (fun x => ?_)
    change ‖h x‖ ^ 2 ≤ B ^ 2 * ‖f x‖ ^ 2
    rw [hh, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (by positivity)
  rw [integral_const_mul] at h1 h3
  rw [h2] at h1
  have h4 : B ^ 2 * (((n:ℝ)+1)⁻¹ * ∫ x, ‖h x‖ ^ 2) ≤
      B ^ 2 * (((n:ℝ)+1)⁻¹ * (B ^ 2 * ∫ x, ‖f x‖ ^ 2)) := by
    gcongr
  refine h1.trans (h4.trans (le_of_eq ?_))
  field_simp

theorem main409 :
    ¬ ∀ (d : ℕ) (_ : 0 < d) (K : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ)
        (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ n, MemLp (K n) 2 volume) → MemLp L 2 volume →
      (∃ C : ℝ, ∀ n, (∫ z, ‖K n z‖ ^ 2) ≤ C) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        (∫ x, ‖∫ y, (K n (x, y) - L (x, y)) * f y‖ ^ 2) ≤ ε * ∫ y, ‖f y‖ ^ 2) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ᵐ z ∂volume, Tendsto (fun n => K (s n) z) atTop (𝓝 (L z)) := by
  intro H
  obtain ⟨g, hg0⟩ := exists_g
  obtain ⟨B, hBpos, hB'⟩ := g.decay 0 0
  have hB : ∀ x, ‖g x‖ ≤ B := by
    intro x
    have := hB' x
    simpa using this
  have hgc : Continuous (g : E1 → ℂ) := g.continuous
  have hkc : ∀ n, Continuous (ker g n) := by
    intro n
    unfold ker
    fun_prop
  have hsq : Integrable (fun z : E1 × E1 => ‖g z.1‖ ^ 2 * ‖g z.2‖ ^ 2)
      ((volume : Measure E1).prod (volume : Measure E1)) :=
    (sq_int g).mul_prod (sq_int g)
  have hnk : ∀ n, (fun z : E1 × E1 => ‖ker g n z‖ ^ 2) = fun z => ‖g z.1‖ ^ 2 * ‖g z.2‖ ^ 2 := by
    intro n; funext z; rw [norm_ker, mul_pow]
  have hmem : ∀ n, MemLp (ker g n) 2 volume := by
    intro n
    rw [memLp_two_iff_integrable_sq_norm (hkc n).aestronglyMeasurable, hnk]
    exact hsq
  obtain ⟨s, -, hae⟩ := H 1 one_pos (ker g) (fun _ => 0) hmem MemLp.zero
    ⟨∫ z : E1 × E1, ‖g z.1‖ ^ 2 * ‖g z.2‖ ^ 2, fun n => by rw [hnk]⟩
    (by
      intro ε hε
      filter_upwards [eventually_ge_atTop ⌈B ^ 4 / ε⌉₊] with n hn f
      refine (opbound g f B hB n).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun y => by positivity))
      have h1 : B ^ 4 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h1
      nlinarith)
  let U : Set (E1 × E1) := {z | g z.1 ≠ 0 ∧ g z.2 ≠ 0}
  have hU : IsOpen U :=
    (isOpen_ne_fun (hgc.comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun (hgc.comp continuous_snd) continuous_const)
  have hpos : 0 < (volume : Measure (E1 × E1)) U := hU.measure_pos volume ⟨(0, 0), hg0, hg0⟩
  have hnull : ∀ᵐ z : E1 × E1 ∂volume, z ∉ U := by
    filter_upwards [hae] with z hz
    have h1 := hz.norm
    simp only [norm_ker, norm_zero] at h1
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    intro hzU
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact hzU.1 (norm_eq_zero.1 h)
    · exact hzU.2 (norm_eq_zero.1 h)
  rw [ae_iff] at hnull
  simp only [not_not] at hnull
  exact hpos.ne' hnull

end OMA.W221

theorem OMA.solution : type_of% @OMA.S_mo_409445.main := OMA.W221.main409

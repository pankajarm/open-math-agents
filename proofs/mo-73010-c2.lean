import OMAStatements.S_mo_73010_c2
import Mathlib

namespace W73010

open Real MeasureTheory intervalIntegral

lemma memLp_of_cont {g : ℝ → ℂ} (hg : Continuous g) (L : ℝ) :
    MemLp g 2 (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x ?_
  exact Set.Ioc_subset_Icc_self hx

lemma coeff_bound (L : ℝ) (hL : 0 < L) (g g' : ℝ → ℂ) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') (hper : g L = g 0) (h0 : ∫ s in (0 : ℝ)..L, g s = 0) (n : ℤ) :
    ‖fourierCoeffOn (by simpa using hL : (0 : ℝ) < L) g n‖ ^ 2 ≤
      (L / (2 * π)) ^ 2 * ‖fourierCoeffOn (by simpa using hL : (0 : ℝ) < L) g' n‖ ^ 2 := by
  have hab : (0 : ℝ) < L := hL
  by_cases hn : n = 0
  · subst hn
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, h0, smul_zero, norm_zero]
    norm_num
    positivity
  · rw [fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hg x) (hg'.intervalIntegrable _ _)]
    rw [hper, sub_self, mul_zero, zero_sub, norm_mul, norm_neg, norm_mul, mul_pow, mul_pow]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have e1 : ‖(1 : ℂ) / (-2 * π * Complex.I * n)‖ = 1 / (2 * π * |(n : ℝ)|) := by
      rw [norm_div, norm_one]
      congr 1
      rw [norm_mul, norm_mul, norm_mul, norm_neg]
      simp [Complex.norm_real, abs_of_pos pi_pos]
    have e2 : ‖((L : ℂ) - ((0 : ℝ) : ℂ))‖ = L := by
      simp [Complex.norm_real, abs_of_pos hL]
    rw [e1]
    rw [e2]
    have hpos : 0 < 2 * π * |(n : ℝ)| := by positivity
    have : (1 / (2 * π * |(n : ℝ)|)) ^ 2 * L ^ 2 ≤ (L / (2 * π)) ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hq : (1 / (2 * π * |(n : ℝ)|)) ^ 2 * L ^ 2 = (L / (2 * π)) ^ 2 / |(n : ℝ)| ^ 2 := by
        field_simp
      rw [hq]
      apply div_le_self (by positivity)
      nlinarith
    nlinarith [sq_nonneg ‖fourierCoeffOn hab g' n‖]

lemma wirtinger (L : ℝ) (f f' : ℝ → ℝ) (hL : 0 < L) (hper : Function.Periodic f L)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') :
    (∫ s in (0 : ℝ)..L, (f s - OMA.S_mo_73010_c2.mean L f) ^ 2) ≤
      (L / (2 * π)) ^ 2 * ∫ s in (0 : ℝ)..L, f' s ^ 2 := by
  set m := OMA.S_mo_73010_c2.mean L f with hm
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  let g : ℝ → ℂ := fun s => ((f s - m : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun s => ((f' s : ℝ) : ℂ)
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s => ((hf s).sub_const m).ofReal_comp
  have hgc : Continuous g := Complex.continuous_ofReal.comp (hfc.sub continuous_const)
  have hg'c : Continuous g' := Complex.continuous_ofReal.comp hf'
  have hperg : g L = g 0 := by
    simp only [g]; have := hper 0; rw [zero_add] at this; rw [this]
  have hint : ∫ s in (0 : ℝ)..L, (f s - m) = 0 := by
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hm,
      OMA.S_mo_73010_c2.mean]
    field_simp
    ring
  have h0 : ∫ s in (0 : ℝ)..L, g s = 0 := by
    simp only [g]
    rw [intervalIntegral.integral_ofReal, hint, Complex.ofReal_zero]
  have hab : (0 : ℝ) < L := hL
  have P1 := hasSum_sq_fourierCoeffOn hab (memLp_of_cont hgc L)
  have P2 := (hasSum_sq_fourierCoeffOn hab (memLp_of_cont hg'c L)).mul_left ((L / (2 * π)) ^ 2)
  have key := hasSum_le (coeff_bound L hL g g' hg hg'c hperg h0) P1 P2
  have n1 : (fun x => ‖g x‖ ^ 2) = fun x => (f x - m) ^ 2 := by
    funext x; simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have n2 : (fun x => ‖g' x‖ ^ 2) = fun x => f' x ^ 2 := by
    funext x; simp only [g', Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [n1, n2, sub_zero, smul_eq_mul, smul_eq_mul] at key
  have hLi : 0 < L⁻¹ := inv_pos.2 hL
  have := mul_le_mul_of_nonneg_left key hL.le
  calc (∫ s in (0 : ℝ)..L, (f s - m) ^ 2) = L * (L⁻¹ * ∫ s in (0 : ℝ)..L, (f s - m) ^ 2) := by
        field_simp
    _ ≤ L * ((L / (2 * π)) ^ 2 * (L⁻¹ * ∫ s in (0 : ℝ)..L, f' s ^ 2)) := this
    _ = (L / (2 * π)) ^ 2 * ∫ s in (0 : ℝ)..L, f' s ^ 2 := by field_simp <;> ring

lemma cos_part (L : ℝ) (hL : 0 < L) :
    Function.Periodic (fun s => cos (2 * π * s / L)) L ∧
      (∫ s in (0 : ℝ)..L, (cos (2 * π * s / L) -
          OMA.S_mo_73010_c2.mean L (fun t => cos (2 * π * t / L))) ^ 2) =
        (L / (2 * π)) ^ 2 * ∫ s in (0 : ℝ)..L, (-(2 * π / L) * sin (2 * π * s / L)) ^ 2 := by
  have hc : (2 * π / L) ≠ 0 := by positivity
  have ex : ∀ s, 2 * π * s / L = (2 * π / L) * s := fun s => by ring
  refine ⟨fun s => ?_, ?_⟩
  · simp only
    rw [show 2 * π * (s + L) / L = 2 * π * s / L + 2 * π by field_simp <;> ring, cos_add_two_pi]
  have I0 : ∫ s in (0 : ℝ)..L, cos (2 * π * s / L) = 0 := by
    simp_rw [ex]
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos]
    rw [show 2 * π / L * L = 2 * π by field_simp]
    simp
  have hmean : OMA.S_mo_73010_c2.mean L (fun t => cos (2 * π * t / L)) = 0 := by
    simp [OMA.S_mo_73010_c2.mean, I0]
  rw [hmean]
  simp_rw [sub_zero, mul_pow, ex]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hc,
    intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hc,
    integral_cos_sq, integral_sin_sq]
  rw [show 2 * π / L * L = 2 * π by field_simp]
  simp
  field_simp <;> ring

end W73010

theorem OMA.solution : type_of% @OMA.S_mo_73010_c2.main :=
  ⟨fun L f f' hL hper hf hf' => W73010.wirtinger L f f' hL hper hf hf',
    fun L hL => W73010.cos_part L hL⟩

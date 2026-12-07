import OMAStatements.S_arxiv_2601_08195
import Mathlib

namespace OMA.W253

open Filter Topology OMA.S_arxiv_2601_08195

lemma np1_tend : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

lemma inv_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp np1_tend

lemma w1_tend : Tendsto firstWeight atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (inv_tend.pow 2)
    simpa using this
  rw [← Real.sqrt_one]
  exact (Real.continuous_sqrt.tendsto 1).comp h

lemma w2_tend : Tendsto secondWeight atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + 5 * ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add ((inv_tend.pow 2).const_mul 5)
    simpa using this
  rw [← Real.sqrt_one]
  exact (Real.continuous_sqrt.tendsto 1).comp h

lemma g_tend : Tendsto geometricWeight atTop (𝓝 1) := by
  have h := (w1_tend.mul w2_tend).rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
  rw [mul_one, Real.one_rpow] at h
  exact h

lemma diag_tend (i : Fin 3) : Tendsto (fun n => diagonal n i) atTop (𝓝 1) := by
  fin_cases i
  · simp [diagonal]
  · have := w1_tend.div g_tend one_ne_zero
    rw [div_one] at this
    refine this.congr (fun n => ?_)
    simp [diagonal]
  · have := (w1_tend.mul w2_tend).div (g_tend.pow 2) (by norm_num)
    rw [one_pow, mul_one, div_one] at this
    refine this.congr (fun n => ?_)
    simp [diagonal]

lemma rate_tend : Tendsto rate atTop atTop := by
  have h1 := np1_tend
  have h2 : Tendsto (fun n : ℕ => geometricWeight n / 2) atTop (𝓝 (1 / 2)) :=
    g_tend.div_const 2
  exact h1.atTop_mul_pos (by norm_num) h2

lemma exp_tend (z : ℂ) (hz : z.re < 0) :
    Tendsto (fun n => Complex.exp (z * (rate n : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n => z.re * rate n) atTop atBot :=
    rate_tend.const_mul_atTop_of_neg hz
  have := Real.tendsto_exp_atBot.comp h
  refine this.congr (fun n => ?_)
  simp [Complex.norm_exp]

lemma conj_tend (i j : Fin 3) :
    Tendsto (fun n => normalizedConjugator n i j) atTop (𝓝 1) := by
  have hd : Tendsto (fun n => ((diagonal n i / diagonal n j : ℝ) : ℂ)) atTop (𝓝 ((1 / 1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((diag_tend i).div (diag_tend j) one_ne_zero)
  have h1 : (ω - 1).re < 0 := by simp [ω]; norm_num
  have h2 : (ω ^ 2 - 1).re < 0 := by
    simp [ω, pow_two]
    nlinarith [mul_self_nonneg (Real.sqrt 3 / 2)]
  have e1 := exp_tend _ h1
  have e2 := exp_tend _ h2
  have := hd.mul ((tendsto_const_nhds (x := (1 : ℂ))).add
    ((e1.mul_const (ω ^ ((3 + j.val - i.val) % 3))).add
      (e2.mul_const (ω ^ (2 * ((3 + j.val - i.val) % 3))))))
  have := this
  simp only [zero_mul, add_zero, div_one, Complex.ofReal_one, one_mul] at this
  refine this.congr (fun n => ?_)
  simp only [normalizedConjugator]
  ring

end OMA.W253

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_08195.main) := by
  intro hmain
  obtain ⟨s, A, hlim, hA0, _, χ, _, hχ1, hrow⟩ := hmain
  have key : ∀ i j, A i j = A 0 j := by
    intro i j
    have hc0 := OMA.W253.conj_tend 0 j
    have hs : Tendsto (fun n => s n j) atTop (𝓝 (A 0 j)) := by
      have := (hlim 0 j).div hc0 one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [hc0.eventually_ne one_ne_zero] with n hn
      simp only [Pi.div_apply]
      field_simp
    have h2 := (OMA.W253.conj_tend i j).mul hs
    rw [one_mul] at h2
    exact tendsto_nhds_unique (hlim i j) h2
  have hz : ∀ j, A 0 j = 0 := by
    intro j
    have h := hrow 0 j
    have h1 : A (0 + 1) j = A 0 j := key _ j
    rw [h1] at h
    have : (1 - χ) * A 0 j = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (by linear_combination -h' : χ = 1) hχ1
    · exact h'
  apply hA0
  ext i j
  rw [key i j, hz j]
  rfl

import OMAStatements.S_arxiv_2601_09122_c2
import Mathlib

namespace W21_2601_09122

open OMA.S_arxiv_2601_09122_c2

lemma pdf_pos (μ v t : ℝ) (hv : 0 < v) : 0 < normalPdf μ v t := by
  unfold normalPdf
  have : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma log_pdf (μ v t : ℝ) (hv : 0 < v) :
    Real.log (normalPdf μ v t) = Real.log (Real.sqrt (2 * Real.pi * v))⁻¹ + -(t - μ) ^ 2 / (2 * v) := by
  unfold normalPdf
  have : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

lemma var_pos (τ2 s2 α : ℝ) (n : ℕ) (h1 : 0 < τ2) (h2 : 0 < s2) (h3 : 0 ≤ α) :
    0 < 1 / τ2 + α * n / s2 := by
  have : 0 ≤ α * n / s2 := by positivity
  have : 0 < 1 / τ2 := by positivity
  linarith

end W21_2601_09122

open OMA.S_arxiv_2601_09122_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ0 τ2 s2 α n x hτ hs hα
    set P := 1 / τ2 + α * n / s2 with hP
    have hPp : 0 < P := W21_2601_09122.var_pos τ2 s2 α n hτ hs hα.le
    set S := ∑ i, x i with hS
    set Q := ∑ i, x i ^ 2 with hQ
    set a := Real.log (Real.sqrt (2 * Real.pi * s2))⁻¹ with ha
    have hv : postVar τ2 s2 α n = 1 / P := rfl
    have hm : postMean μ0 τ2 s2 α n S = (μ0 / τ2 + α * S / s2) / P := by
      unfold postMean; rw [hv]; ring
    set m := (μ0 / τ2 + α * S / s2) / P with hmdef
    set K := -μ0 ^ 2 / (2 * τ2) - α * Q / (2 * s2) + m ^ 2 * P / 2 with hK
    have hvp : 0 < 1 / P := by positivity
    have hsq : 0 < Real.sqrt (2 * Real.pi * (1 / P)) := Real.sqrt_pos.2 (by positivity)
    have hsqτ : 0 < Real.sqrt (2 * Real.pi * τ2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨(Real.sqrt (2 * Real.pi * τ2))⁻¹ * Real.sqrt (2 * Real.pi * (1 / P)) *
      Real.exp (n * a * α + K), by positivity, fun θ => ?_⟩
    have hL : 0 < ∏ i, normalPdf θ s2 (x i) :=
      Finset.prod_pos fun i _ => W21_2601_09122.pdf_pos _ _ _ hs
    have hlog : Real.log (∏ i, normalPdf θ s2 (x i)) =
        n * a + -(Q - 2 * θ * S + n * θ ^ 2) / (2 * s2) := by
      rw [Real.log_prod (fun i _ => (W21_2601_09122.pdf_pos _ _ _ hs).ne')]
      simp only [W21_2601_09122.log_pdf _ _ _ hs]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hQ, hS, ← ha]
      have : ∀ i, -(x i - θ) ^ 2 / (2 * s2) = -(x i ^ 2) / (2 * s2) + (2 * θ) * x i / (2 * s2)
          - θ ^ 2 / (2 * s2) := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum,
        Finset.sum_neg_distrib]
      ring
    rw [Real.rpow_def_of_pos hL, hlog, hm, hv]
    unfold normalPdf
    have hE : -(θ - μ0) ^ 2 / (2 * τ2) + (n * a + -(Q - 2 * θ * S + n * θ ^ 2) / (2 * s2)) * α
        = (n * a * α + K) + -(θ - m) ^ 2 / (2 * (1 / P)) := by
      rw [hK, hmdef, hP]
      field_simp
      ring
    calc (Real.sqrt (2 * Real.pi * τ2))⁻¹ * Real.exp (-(θ - μ0) ^ 2 / (2 * τ2)) *
          Real.exp ((n * a + -(Q - 2 * θ * S + n * θ ^ 2) / (2 * s2)) * α)
        = (Real.sqrt (2 * Real.pi * τ2))⁻¹ * (Real.exp (n * a * α + K) *
            Real.exp (-(θ - m) ^ 2 / (2 * (1 / P)))) := by
          rw [mul_assoc, ← Real.exp_add, hE, Real.exp_add]
      _ = _ := by field_simp
  · intro μ0 τ2 s2 θ0 x α hτ hs hα hmean hnα
    have hden : Filter.Tendsto (fun n : ℕ => 1 / τ2 + α n * n / s2) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun n : ℕ => n * α n / s2) Filter.atTop Filter.atTop :=
        hnα.atTop_div_const hs
      have h2 := Filter.tendsto_atTop_add_const_left Filter.atTop (1 / τ2) h1
      refine h2.congr fun n => ?_
      ring
    have hvar : Filter.Tendsto (fun n : ℕ => postVar τ2 s2 (α n) n) Filter.atTop (nhds 0) := by
      have := hden.inv_tendsto_atTop
      refine this.congr fun n => ?_
      simp [postVar]
    refine ⟨?_, hvar⟩
    have hlim : Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, x i) / n +
        postVar τ2 s2 (α n) n * (μ0 - (∑ i ∈ Finset.range n, x i) / n) / τ2)
        Filter.atTop (nhds (θ0 + 0 * (μ0 - θ0) / τ2)) :=
      hmean.add ((hvar.mul (tendsto_const_nhds.sub hmean)).div_const τ2)
    rw [zero_mul, zero_div, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp := W21_2601_09122.var_pos τ2 s2 (α n) n hτ hs (hα n).le
    have hq : 0 < s2 + n * τ2 * α n := by have := hα n; positivity
    unfold postMean postVar
    field_simp
    ring
  · intro τ2 s2 α hτ hs h0
    have hden : Filter.Tendsto (fun n : ℕ => 1 / τ2 + α n * n / s2) Filter.atTop
        (nhds (1 / τ2 + 0 / s2)) := by
      have := (h0.div_const s2).const_add (1 / τ2)
      refine this.congr fun n => ?_
      ring
    rw [zero_div, add_zero] at hden
    have := hden.inv₀ (by positivity)
    rw [one_div, inv_inv] at this
    refine this.congr fun n => ?_
    simp [postVar]

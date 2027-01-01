import OMAStatements.S_arxiv_2502_17616_c2
import Mathlib

/-! Proof: the extremal properties of `T_n` in Mathlib (`leadingCoeff_le_of_forall_abs_le_one`,
`eval_iterate_derivative_le_of_forall_abs_le_one` with `k = 0`) give the lower bounds; scaled `T_n`
attains them; `T_n(cosh θ) = cosh (n θ)` gives the asymptotics. -/

namespace Cheb2502

open Polynomial Filter Topology OMA.S_arxiv_2502_17616_c2

lemma bdd (P : ℝ[X]) : BddAbove ((fun x => |P.eval x|) '' Set.Icc (-1) 1) :=
  (isCompact_Icc.image_of_continuousOn (by fun_prop)).bddAbove

lemma le_sup (P : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : |P.eval x| ≤ normK P :=
  le_csSup (bdd P) ⟨x, hx, rfl⟩

lemma sup_le (P : ℝ[X]) {c : ℝ} (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ c) : normK P ≤ c :=
  csSup_le ⟨_, ⟨1, by norm_num, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma sup_nonneg (P : ℝ[X]) : 0 ≤ normK P :=
  (abs_nonneg _).trans (le_sup P (x := 1) (by norm_num))

/-- scaling bound -/
lemma scaled (P : ℝ[X]) {t : ℝ} (ht : 0 ≤ t) (htc : t * normK P ≤ 1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C t * P).eval x| ≤ 1 := by
  intro x hx
  rw [eval_mul, eval_C, abs_mul, abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left (le_sup P hx) ht).trans htc

lemma degCle (t : ℝ) (P : ℝ[X]) : (C t * P).degree ≤ P.degree := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [degree_C_mul ht]

lemma T_deg (n : ℕ) : (Chebyshev.T ℝ n).natDegree = n := by
  rw [Chebyshev.natDegree_T]; simp

lemma T_bound (n : ℕ) : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Chebyshev.T ℝ n).eval x| ≤ 1 :=
  fun _ hx => Chebyshev.abs_eval_T_real_le_one n (abs_le.2 ⟨hx.1, hx.2⟩)

lemma sup_T (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : normK (C a * Chebyshev.T ℝ n) = a := by
  apply le_antisymm
  · apply sup_le
    intro x hx
    rw [eval_mul, eval_C, abs_mul, abs_of_nonneg ha]
    simpa using mul_le_mul_of_nonneg_left (T_bound n x hx) ha
  · have := le_sup (C a * Chebyshev.T ℝ n) (x := 1) (by norm_num)
    rwa [eval_mul, eval_C, Chebyshev.T_eval_one, mul_one, abs_of_nonneg ha] at this

lemma cheb (n : ℕ) (hn : 1 ≤ n) : chebValue n = 2 / 2 ^ n := by
  have hT : (Chebyshev.T ℝ n).leadingCoeff = 2 ^ (n - 1) := by
    rw [Chebyshev.leadingCoeff_T]; simp
  have h2n : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨C (2 / 2 ^ n) * Chebyshev.T ℝ n, ⟨?_, ?_⟩, sup_T n (by positivity)⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hT, h2n]; field_simp
    · rw [natDegree_C_mul (by positivity), T_deg]
  · rintro _ ⟨P, ⟨hmon, hdeg⟩, rfl⟩
    have hc := sup_nonneg P
    rcases hc.lt_or_eq with hc | hc
    · have key := Chebyshev.leadingCoeff_le_of_forall_abs_le_one (n := n) (P := C (1 / normK P) * P)
        ((degCle _ _).trans (by rw [degree_eq_natDegree hmon.ne_zero, hdeg]))
        (scaled P (by positivity) (by field_simp; rfl))
      rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one] at key
      rw [h2n, div_le_iff₀ (by positivity : (0:ℝ) < 2 * 2 ^ (n - 1))] at *
      rw [div_le_iff₀ hc] at key
      nlinarith
    · exfalso
      have key := Chebyshev.leadingCoeff_le_of_forall_abs_le_one (n := n)
        (P := C (2 ^ (n - 1) + 1) * P)
        ((degCle _ _).trans (by rw [degree_eq_natDegree hmon.ne_zero, hdeg]))
        (scaled P (by positivity) (by rw [← hc]; simp))
      rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one] at key
      linarith

lemma resid (z₀ : ℝ) (hz : 1 < z₀) (n : ℕ) :
    residualValue z₀ n = 1 / (Chebyshev.T ℝ n).eval z₀ := by
  have hT1 : 1 ≤ (Chebyshev.T ℝ n).eval z₀ := Chebyshev.one_le_eval_T_real n hz.le
  have hTpos : 0 < (Chebyshev.T ℝ n).eval z₀ := by linarith
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨C (1 / (Chebyshev.T ℝ n).eval z₀) * Chebyshev.T ℝ n, ⟨?_, ?_⟩,
      sup_T n (by positivity)⟩
    · rw [natDegree_C_mul (by positivity), T_deg]
    · rw [eval_mul, eval_C]; field_simp
  · rintro _ ⟨P, ⟨hdeg, hval⟩, rfl⟩
    have hPdeg : P.degree ≤ n := (degree_le_natDegree).trans (by exact_mod_cast hdeg)
    have hc := sup_nonneg P
    rcases hc.lt_or_eq with hc | hc
    · have key := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hz.le
        ((degCle _ _).trans hPdeg) (scaled P (t := 1 / normK P) (by positivity)
          (by field_simp; rfl))
      simp only [Function.iterate_zero, id, eval_mul, eval_C, hval, mul_one] at key
      rw [div_le_iff₀ hTpos]
      rw [div_le_iff₀ hc] at key
      nlinarith
    · exfalso
      have key := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hz.le
        ((degCle _ _).trans hPdeg)
        (scaled P (t := (Chebyshev.T ℝ n).eval z₀ + 1) (by positivity) (by rw [← hc]; simp))
      simp only [Function.iterate_zero, id, eval_mul, eval_C, hval, mul_one] at key
      linarith

lemma T_eval_closed (z₀ : ℝ) (hz : 1 < z₀) (n : ℕ) :
    (Chebyshev.T ℝ n).eval z₀ = ((z₀ + √(z₀ ^ 2 - 1)) ^ n + ((z₀ + √(z₀ ^ 2 - 1)) ^ n)⁻¹) / 2 := by
  set s := √(z₀ ^ 2 - 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = z₀ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hΦ : 0 < z₀ + s := by linarith
  have hinv : (z₀ + s)⁻¹ = z₀ - s := by
    rw [inv_eq_one_div, div_eq_iff hΦ.ne']; nlinarith
  have hcosh : Real.cosh (Real.log (z₀ + s)) = z₀ := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hΦ, hinv]; ring
  have := Chebyshev.T_real_cosh (Real.log (z₀ + s)) (n : ℤ)
  rw [hcosh] at this
  rw [this, Real.cosh_eq]
  push_cast
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hΦ]

lemma limit (z₀ : ℝ) (hz : 1 < z₀) :
    Tendsto (fun n : ℕ => residualValue z₀ n * (z₀ + √(z₀ ^ 2 - 1)) ^ n) atTop (𝓝 2) := by
  set Φ := z₀ + √(z₀ ^ 2 - 1) with hΦdef
  have hΦ : 1 < Φ := by have := Real.sqrt_nonneg (z₀ ^ 2 - 1); linarith
  have hq0 : 0 ≤ (Φ ^ 2)⁻¹ := by positivity
  have hq1 : (Φ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h1 : Tendsto (fun n : ℕ => 2 / (1 + ((Φ ^ 2)⁻¹) ^ n)) atTop (𝓝 (2 / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add h0) (by norm_num)
  simp only [add_zero, div_one] at h1
  refine h1.congr' (Eventually.of_forall fun n => ?_)
  show _ = residualValue z₀ n * Φ ^ n
  rw [resid z₀ hz n, T_eval_closed z₀ hz n, ← hΦdef]
  have hΦn : 0 < Φ ^ n := by positivity
  rw [inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  field_simp

end Cheb2502

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616_c2.main :=
  ⟨Cheb2502.cheb, Cheb2502.resid, Cheb2502.limit⟩

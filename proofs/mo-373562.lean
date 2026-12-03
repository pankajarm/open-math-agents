import OMAStatements.S_mo_373562
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  set c : ℕ → ℝ := OMA.S_mo_373562.coefficient with hcdef
  have hcnn : ∀ n, 0 ≤ c n := fun n => by
    simp only [hcdef, OMA.S_mo_373562.coefficient]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  have hcle : ∀ n, c n ≤ (n : ℝ)⁻¹ := fun n => by
    simp only [hcdef, OMA.S_mo_373562.coefficient]
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h]; simp
    · have hn : (0:ℝ) < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp at h
        · exact_mod_cast h0
      rw [div_le_iff₀ (by positivity)]
      have := ArithmeticFunction.vonMangoldt_le_log (n := n)
      calc _ ≤ Real.log n := this
        _ = (n : ℝ)⁻¹ * ((n : ℝ) * Real.log n) := by field_simp
  set r : ℝ := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, c k) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ r := by
    apply Asymptotics.IsBigO.of_bound (1 + 1 / r)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hpow : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow hn' hr0.le
    have hsum_nn : 0 ≤ ∑ k ∈ Icc 1 n, c k := sum_nonneg fun k _ => hcnn k
    rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg (by positivity)]
    have h1 : ∑ k ∈ Icc 1 n, c k ≤ ∑ k ∈ Icc 1 n, ((k : ℝ))⁻¹ := sum_le_sum fun k _ => hcle k
    have h2 : ∑ k ∈ Icc 1 n, ((k : ℝ))⁻¹ = (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    have h3 := harmonic_le_one_add_log n
    have h4 := Real.log_le_rpow_div (x := (n : ℝ)) (by positivity) hr0
    have h5 : (n : ℝ) ^ r / r = 1 / r * (n : ℝ) ^ r := by ring
    nlinarith
  have key := LSeries_eq_mul_integral_of_nonneg c (r := r) hr0.le (s := (δ : ℂ))
    (by simp [hr]; linarith) hO hcnn
  -- the integral side
  have hint : (∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (c k : ℂ)) * (t : ℂ) ^ (-((δ : ℂ) + 1)))
      = ((∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * t ^ (-(δ + 1)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : (0:ℝ) ≤ t := le_of_lt (lt_trans zero_lt_one ht)
    simp only
    push_cast
    rw [Complex.ofReal_cpow ht0]
    push_cast
    rfl
  -- the series side
  set a : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n)
    with hadef
  have hterm : ∀ n, LSeries.term (fun n => (c n : ℂ)) (δ : ℂ) n = (a n : ℂ) := by
    intro n
    rw [LSeries.term_def]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [hadef]
    · rw [if_neg h0.ne']
      have hn : (0:ℝ) < n := by exact_mod_cast h0
      rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hn.le,
        ← Complex.ofReal_div]
      congr 1
      simp only [hcdef, hadef, OMA.S_mo_373562.coefficient]
      rw [Real.rpow_add hn, Real.rpow_one]
      ring
  have hL : LSeries (fun n => (c n : ℂ)) (δ : ℂ) = ((∑' n, a n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hL, hint, ← Complex.ofReal_mul] at key
  have key' := Complex.ofReal_injective key
  refine ⟨key'.symm, ?_⟩
  rw [log_riemannZeta_eq (by linarith : (1:ℝ) < 1 + δ)]

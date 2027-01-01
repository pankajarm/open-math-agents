import OMAStatements.S_mo_72255_c2
import Mathlib

namespace WilsonC2
open Real MeasureTheory Set OMA.S_mo_72255_c2

noncomputable def hom (s : ℝ) (hs : 1 < s) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by simp [Real.zero_rpow (by linarith : -s ≠ 0)]
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow m.cast_nonneg n.cast_nonneg

lemma euler (s : ℝ) (hs : 1 < s) :
    ∏' p : Nat.Primes, (1 - (p : ℝ) ^ (-s))⁻¹ = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hsum : Summable (fun n : ℕ => ‖hom s hs n‖) := by
    have := Real.summable_nat_rpow.2 (by linarith : -s < -1)
    refine this.congr fun n => ?_
    exact (Real.norm_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)).symm
  exact EulerProduct.eulerProduct_completely_multiplicative_tprod hsum

lemma zeta_real (s : ℝ) (hs : 1 < s) :
    riemannZeta s = ((∑' n : ℕ, (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_cpow n.cast_nonneg, one_div, ← Complex.cpow_neg]
  simp

lemma mellin_eq (s : ℝ) (hs : 1 < s) :
    (riemannZeta s).re * Gamma s = ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (exp x - 1) := by
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i : ℕ => (1 : ℂ) * (rexp (-((i : ℝ) + 1) * t) : ℂ))
      ((1 / (exp t - 1) : ℝ) : ℂ) := by
    intro t ht
    have ht : 0 < t := ht
    have h1 : exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have h2 := (hasSum_geometric_of_lt_one (exp_pos (-t)).le h1).mul_left (exp (-t))
    have h3 : exp (-t) * (1 - exp (-t))⁻¹ = 1 / (exp t - 1) := by
      have : exp t - 1 ≠ 0 := by have := Real.one_lt_exp_iff.2 ht; linarith
      have h4 : 1 - exp (-t) ≠ 0 := by linarith
      rw [Real.exp_neg] at h4 ⊢
      field_simp
    rw [h3] at h2
    have h5 := Complex.hasSum_ofReal.2 h2
    refine h5.congr_fun fun i => ?_
    rw [one_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; ring
  have h := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ)) (p := fun i : ℕ => (i : ℝ) + 1)
    (F := fun t => ((1 / (exp t - 1) : ℝ) : ℂ)) (s := (s : ℂ))
    (fun i => Or.inr (by positivity)) (by simp; linarith) hF (by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs)
      simpa using this)
  have h1 := h.tsum_eq
  have h2 : ∑' i : ℕ, Complex.Gamma s * 1 / (((i : ℝ) + 1 : ℝ) : ℂ) ^ (s : ℂ)
      = Complex.Gamma s * riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    push_cast
    rw [mul_div_assoc]
  rw [h2] at h1
  have h3 : mellin (fun t => ((1 / (exp t - 1) : ℝ) : ℂ)) (s : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (exp x - 1) : ℝ) : ℂ) := by
    rw [mellin]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [smul_eq_mul]
    rw [show t ^ (s - 1) / (exp t - 1) = t ^ (s - 1) * (1 / (exp t - 1)) by ring]
    have h6 : (t : ℂ) ^ ((s : ℂ) - 1) = ((t ^ (s - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; simp
    rw [h6, ← Complex.ofReal_mul]
    rfl
  rw [h3, zeta_real s hs, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  rw [zeta_real s hs, Complex.ofReal_re, mul_comm, h1]

lemma Q_eq (s : ℝ) (hs : 1 < s) : Q (riemannZeta s).re s = P s := by
  have hz : (riemannZeta s).re ≠ 0 := by
    have h := riemannZeta_ne_zero_of_one_lt_re (s := (s : ℂ)) (by simpa using hs)
    rw [zeta_real s hs] at h ⊢
    simpa using h
  have hs0 : s ≠ 0 := by linarith
  unfold Q P
  rw [← mellin_eq s hs]
  congr 2
  field_simp

lemma P_zero_iff (s : ℝ) : P s = 0 ↔ ∃ k : ℤ, (Gamma s + 1) / s = 2 * k + 1 := by
  unfold P
  rw [Real.cos_eq_zero_iff]
  refine exists_congr fun k => ?_
  have := Real.pi_pos.ne'
  constructor
  · intro h
    have h' : π / 2 * ((Gamma s + 1) / s) = π / 2 * (2 * k + 1) := by rw [h]; ring
    exact mul_left_cancel₀ (by positivity) h'
  · intro h; rw [h]; ring

lemma P_nat (n : ℕ) (hn : 2 ≤ n) : P n = 0 ↔ n.Prime := by
  have hG : Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    push_cast
    simpa using Real.Gamma_nat_eq_factorial m
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [P_zero_iff, hG, Nat.prime_iff_fac_equiv_neg_one (by omega)]
  have key : ((n - 1).factorial : ZMod n) = -1 ↔ n ∣ (n - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact eq_neg_iff_add_eq_zero
  rw [key]
  constructor
  · rintro ⟨k, hk⟩
    rw [div_eq_iff hn0] at hk
    have hk' : (((n - 1).factorial + 1 : ℕ) : ℤ) = n * (2 * k + 1) := by
      have : (((n - 1).factorial : ℝ) + 1) = n * (2 * k + 1) := by rw [hk]; ring
      exact_mod_cast this
    exact Int.natCast_dvd_natCast.1 ⟨_, hk'⟩
  · rintro ⟨q, hq⟩
    have hodd : Odd q := by
      rcases Nat.lt_or_ge 2 n with h | h
      · have h2 : 2 ∣ (n - 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
        by_contra he
        rw [Nat.not_odd_iff_even] at he
        have : 2 ∣ n * q := he.two_dvd.mul_left n
        omega
      · have : n = 2 := by omega
        subst this
        simp at hq
        have : q = 1 := by omega
        subst this; exact odd_one
    obtain ⟨k, rfl⟩ := hodd
    refine ⟨k, ?_⟩
    rw [div_eq_iff hn0]
    have : (((n - 1).factorial + 1 : ℕ) : ℝ) = ((n * (2 * k + 1) : ℕ) : ℝ) := by rw [hq]
    push_cast at this ⊢
    rw [this]; ring

lemma between (n : ℕ) (hn : 5 ≤ n) : ∃ s ∈ Ioo (n : ℝ) (n + 1), P s = 0 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hf : (24 : ℝ) ≤ (m.factorial : ℝ) := by
    have : Nat.factorial 4 ≤ m.factorial := Nat.factorial_le (by omega)
    exact_mod_cast this
  have h1 : Gamma ((m + 1 : ℕ) : ℝ) = m.factorial := by
    push_cast; exact Real.Gamma_nat_eq_factorial m
  have h2 : Gamma (((m + 1 : ℕ) : ℝ) + 1) = (m + 1 : ℕ) * m.factorial := by
    rw [Real.Gamma_add_one (by positivity), h1]
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  set F : ℝ := (m.factorial : ℝ)
  let g : ℝ → ℝ := fun s => (Gamma s + 1) / s
  have hg : ContinuousOn g (Icc N (N + 1)) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have : ContinuousAt Gamma x := (Real.differentiableAt_Gamma fun k => by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith).continuousAt
    exact ((this.add continuousAt_const).div continuousAt_id hx0.ne').continuousWithinAt
  have ha : g N = (F + 1) / N := by simp only [g, h1]
  have hb : g (N + 1) = (N * F + 1) / (N + 1) := by simp only [g, h2]
  have hlt : g N + 2 < g (N + 1) := by
    rw [ha, hb, lt_div_iff₀ (by linarith)]
    have : ((F + 1) / N + 2) * (N + 1) * N < (N * F + 1) * N := by
      have e : ((F + 1) / N + 2) * (N + 1) * N = (F + 1 + 2 * N) * (N + 1) := by
        have : N ≠ 0 := by linarith
        field_simp
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 hn'),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 hn')) (sub_nonneg.2 hn'),
        mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn')]
    exact lt_of_mul_lt_mul_right this (by linarith)
  let k : ℤ := ⌊(g N - 1) / 2⌋ + 1
  have hk1 : (g N - 1) / 2 < k := by push_cast [k]; exact Int.lt_floor_add_one _
  have hk2 : (k : ℝ) ≤ (g N - 1) / 2 + 1 := by
    push_cast [k]; linarith [Int.floor_le ((g N - 1) / 2)]
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Ioo (by linarith : N ≤ N + 1) hg
    (show (2 * (k : ℝ) + 1) ∈ Ioo (g N) (g (N + 1)) from ⟨by linarith, by linarith⟩)
  exact ⟨s, hs, (P_zero_iff s).2 ⟨k, hgs⟩⟩

end WilsonC2

open Real MeasureTheory Set OMA.S_mo_72255_c2 WilsonC2 in
theorem OMA.solution : type_of% @OMA.S_mo_72255_c2.main := by
  refine ⟨fun s hs => ⟨Q_eq s hs, ?_⟩, fun n hn => ?_, between, ?_⟩
  · have h := Q_eq s hs
    rwa [zeta_real s hs, Complex.ofReal_re, ← euler s hs] at h
  · have h := Q_eq n (by exact_mod_cast (by omega : 1 < n))
    rw [← P_nat n hn, ← h]
    simp
  · refine infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    obtain ⟨s, hs, h0⟩ := between (n + 5) (by omega)
    have h1 : s ∈ {s : ℝ | P s = 0 ∧ ∀ m : ℤ, s ≠ m} := by
      refine ⟨h0, ?_⟩
      rintro m rfl
      have h1 : ((n + 5 : ℕ) : ℤ) < m := by exact_mod_cast hs.1
      have h2 : m < ((n + 5 : ℕ) : ℤ) + 1 := by exact_mod_cast hs.2
      omega
    have h2 := hB h1
    have h3 := hs.1
    push_cast at h3
    linarith

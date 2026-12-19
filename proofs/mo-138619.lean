import OMAStatements.S_mo_138619
import Mathlib

open scoped Real

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

theorem weight_ge_one (j : ℤ) : 1 ≤ weight j := by
  unfold weight
  have h : 0 ≤ Real.log (1 + (j.natAbs : ℝ)) := Real.log_nonneg (by have := j.natAbs.cast_nonneg (α := ℝ); linarith)
  calc (1:ℝ) = Real.sqrt 1 := by simp
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

theorem weight_pos (j : ℤ) : 0 < weight j := lt_of_lt_of_le one_pos (weight_ge_one j)

theorem weight_sq (j : ℤ) : weight j ^ 2 = 1 + Real.log (1 + (j.natAbs : ℝ)) := by
  unfold weight
  rw [Real.sq_sqrt]
  have := Real.log_nonneg (show (1:ℝ) ≤ 1 + (j.natAbs : ℝ) by have := j.natAbs.cast_nonneg (α := ℝ); linarith)
  linarith

theorem weight_nat (m : ℕ) : weight (m : ℤ) ^ 2 = 1 + Real.log (1 + (m : ℝ)) := by
  rw [weight_sq]; simp

theorem log_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + (x + y)) ≤ Real.log (1 + x) + Real.log (1 + y) := by
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem weight_add_le (j k : ℤ) : weight (j + k) ≤ weight j + weight k := by
  have h1 : weight (j + k) ^ 2 ≤ (weight j + weight k) ^ 2 := by
    rw [weight_sq, add_sq, weight_sq, weight_sq]
    have hjk : ((j + k).natAbs : ℝ) ≤ (j.natAbs : ℝ) + (k.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_add_le j k
    have h2 : Real.log (1 + ((j + k).natAbs : ℝ)) ≤ Real.log (1 + (j.natAbs : ℝ)) +
        Real.log (1 + (k.natAbs : ℝ)) := by
      calc _ ≤ Real.log (1 + ((j.natAbs : ℝ) + (k.natAbs : ℝ))) :=
            Real.log_le_log (by positivity) (by linarith)
        _ ≤ _ := log_add_le _ _ (by positivity) (by positivity)
    have h3 := weight_pos j
    have h4 := weight_pos k
    nlinarith [mul_pos h3 h4]
  have h5 : 0 ≤ weight j + weight k := by have := weight_pos j; have := weight_pos k; linarith
  exact (pow_le_pow_iff_left₀ (weight_pos _).le h5 two_ne_zero).1 h1

theorem weight_two_mul (s : ℕ) : weight ((2 * s : ℕ) : ℤ) ^ 2 ≤ 2 * weight (s : ℤ) ^ 2 := by
  rw [weight_nat, weight_nat]
  have h1 : Real.log (1 + ((2 * s : ℕ) : ℝ)) ≤ Real.log 2 + Real.log (1 + (s : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h3 : 0 ≤ Real.log (1 + (s : ℝ)) := Real.log_nonneg (by have := s.cast_nonneg (α := ℝ); linarith)
  linarith

theorem weight_mono (m n : ℕ) (h : m ≤ n) : weight (m : ℤ) ≤ weight (n : ℤ) := by
  unfold weight
  apply Real.sqrt_le_sqrt
  have : ((m : ℤ).natAbs : ℝ) ≤ ((n : ℤ).natAbs : ℝ) := by simp; exact_mod_cast h
  have h0 : (0:ℝ) < 1 + ((m : ℤ).natAbs : ℝ) := by positivity
  linarith [Real.log_le_log h0 (by linarith : 1 + ((m : ℤ).natAbs : ℝ) ≤ 1 + ((n : ℤ).natAbs : ℝ))]

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

noncomputable def Mv (a : ℕ → ℝ) (N : ℕ) (j k : ℤ) : ℝ :=
  (∑ n ∈ Finset.range N, coeff a (n + j) * coeff a (n + k)) / N

theorem coeff_nat (a : ℕ → ℝ) (m : ℕ) : coeff a (m : ℤ) = a m := by
  simp [coeff]

theorem coeff_neg (a : ℕ → ℝ) (j : ℤ) (h : j < 0) : coeff a j = 0 := by
  simp [coeff, not_le.2 h]

theorem Mv_symm (a : ℕ → ℝ) (N : ℕ) (j k : ℤ) : Mv a N j k = Mv a N k j := by
  unfold Mv; congr 1; apply Finset.sum_congr rfl; intro n _; ring

noncomputable def delta (h : ℕ) : ℝ := if h = 0 then 1 else 0

section det
variable (a : ℕ → ℝ)
  (havg : ∀ h : ℕ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m * a (m + h)) / N) atTop
    (𝓝 (delta h)))

include havg in
theorem Mconv_nonneg (s h : ℕ) :
    Tendsto (fun N => Mv a N (s : ℤ) ((s : ℤ) + h)) atTop (𝓝 (delta h)) := by
  set T : ℕ → ℝ := fun K => ∑ m ∈ Finset.range K, a m * a (m + h) with hT
  have e : ∀ N : ℕ, 1 ≤ N → Mv a N (s : ℤ) ((s : ℤ) + h) =
      ((s + N : ℕ) : ℝ) / N * (T (s + N) / ((s + N : ℕ) : ℝ)) - T s / N := by
    intro N hN
    have hsN : (0:ℝ) < ((s + N : ℕ) : ℝ) := by positivity
    have hN' : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
    unfold Mv
    have e1 : ∑ n ∈ Finset.range N, coeff a (↑n + ↑s) * coeff a (↑n + (↑s + ↑h)) =
        T (s + N) - T s := by
      simp only [hT]
      rw [Finset.sum_range_add]
      have : ∀ n : ℕ, coeff a (↑n + ↑s) * coeff a (↑n + (↑s + ↑h)) = a (s + n) * a (s + n + h) := by
        intro n
        rw [show (n : ℤ) + s = ((s + n : ℕ) : ℤ) by push_cast; ring,
          show (n : ℤ) + (s + h) = ((s + n + h : ℕ) : ℤ) by push_cast; ring, coeff_nat, coeff_nat]
      simp_rw [this]
      ring
    rw [e1]
    field_simp
  have h1 : Tendsto (fun N : ℕ => T (s + N) / ((s + N : ℕ) : ℝ)) atTop (𝓝 (delta h)) :=
    (havg h).comp (tendsto_atTop_atTop.2 (fun b => ⟨b, fun N hN => by omega⟩))
  have h2 : Tendsto (fun N : ℕ => ((s + N : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => 1 + (s : ℝ) / N) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
    push_cast; field_simp; ring
  have h3 : Tendsto (fun N : ℕ => T s / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h4 := (h2.mul h1).sub h3
  rw [one_mul, sub_zero] at h4
  exact h4.congr' (eventually_atTop.2 ⟨1, fun N hN => (e N hN).symm⟩)

include havg in
theorem Mconv_neg (s h : ℕ) :
    Tendsto (fun N => Mv a N (-(s : ℤ)) (-(s : ℤ) + h)) atTop (𝓝 (delta h)) := by
  set T : ℕ → ℝ := fun K => ∑ m ∈ Finset.range K, a m * a (m + h) with hT
  rw [← tendsto_add_atTop_iff_nat s]
  have e : ∀ N : ℕ, 1 ≤ N → Mv a (N + s) (-(s : ℤ)) (-(s : ℤ) + h) =
      (N : ℝ) / ((N + s : ℕ) : ℝ) * (T N / N) := by
    intro N hN
    have hN' : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsN : (0:ℝ) < ((N + s : ℕ) : ℝ) := by positivity
    unfold Mv
    have e1 : ∑ n ∈ Finset.range (N + s), coeff a (↑n + -↑s) * coeff a (↑n + (-↑s + ↑h)) =
        T N := by
      rw [add_comm N s, Finset.sum_range_add]
      have z : ∀ n ∈ Finset.range s, coeff a (↑n + -↑s) * coeff a (↑n + (-↑s + ↑h)) = 0 := by
        intro n hn
        rw [coeff_neg a _ (by have := Finset.mem_range.1 hn; omega)]; ring
      rw [Finset.sum_eq_zero z, zero_add]
      apply Finset.sum_congr rfl
      intro n _
      rw [show ((s + n : ℕ) : ℤ) + -↑s = ((n : ℕ) : ℤ) by push_cast; ring,
        show ((s + n : ℕ) : ℤ) + (-↑s + ↑h) = ((n + h : ℕ) : ℤ) by push_cast; ring,
        coeff_nat, coeff_nat]
    rw [e1]
    field_simp
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) / ((N + s : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h5 : Tendsto (fun N : ℕ => ((N + s : ℕ) : ℝ) / N) atTop (𝓝 1) := by
      have : Tendsto (fun N : ℕ => 1 + (s : ℝ) / N) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at this
      refine this.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
      have hN' : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
      push_cast; field_simp
    have := h5.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    simp only [Pi.inv_apply, inv_div]
  have h4 := h2.mul (havg h)
  rw [one_mul] at h4
  exact h4.congr' (eventually_atTop.2 ⟨1, fun N hN => (e N hN).symm⟩)

include havg in
theorem Mconv (j k : ℤ) :
    Tendsto (fun N => Mv a N j k) atTop (𝓝 (if j = k then 1 else 0)) := by
  wlog hjk : j ≤ k generalizing j k
  · have := this k j (le_of_lt (not_le.1 hjk))
    simp_rw [Mv_symm a _ k j] at this
    rwa [if_congr eq_comm rfl rfl] at this
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, k = j + h := ⟨(k - j).toNat, by omega⟩
  have hd : (if j = j + (h : ℤ) then (1:ℝ) else 0) = delta h := by
    unfold delta
    by_cases hh : h = 0
    · simp [hh]
    · rw [if_neg (by omega), if_neg hh]
  rw [hd]
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = s := ⟨j.toNat, by omega⟩
    exact Mconv_nonneg a havg s h
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = -(s : ℤ) := ⟨(-j).toNat, by omega⟩
    exact Mconv_neg a havg s h

end det

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

section det2
variable (a : ℕ → ℝ)
  (havg : ∀ h : ℕ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m * a (m + h)) / N) atTop
    (𝓝 (delta h)))
  (C : ℝ) (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ))

include havg in
theorem K0_bound : ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ N : ℕ, ∑ m ∈ Finset.range N, a m ^ 2 ≤ K0 * N := by
  have h0 := havg 0
  simp only [delta, if_pos rfl, Nat.add_zero] at h0
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_order.1 h0).2 2 (by norm_num))
  set S1 := ∑ m ∈ Finset.range N1, a m ^ 2
  refine ⟨max 2 S1, le_trans (by norm_num) (le_max_left _ _), fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  by_cases hNN : N1 ≤ N
  · have := hN1 N hNN
    rw [div_lt_iff₀ hN'] at this
    have e : ∑ m ∈ Finset.range N, a m ^ 2 = ∑ m ∈ Finset.range N, a m * a m := by
      apply Finset.sum_congr rfl; intro m _; ring
    rw [e]
    nlinarith [le_max_left 2 S1]
  · have h1 : ∑ m ∈ Finset.range N, a m ^ 2 ≤ S1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => sq_nonneg _)
    have h2 : S1 ≤ max 2 S1 * N := by
      have hS : 0 ≤ S1 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [le_max_right 2 S1]
    linarith

include hC in
theorem C_nonneg : 0 ≤ C := by
  have h := hC 0
  have hw := weight_pos ((0:ℕ) : ℤ)
  by_contra hc
  push Not at hc
  have : C * weight ((0:ℕ):ℤ) < 0 := mul_neg_of_neg_of_pos hc hw
  linarith [abs_nonneg (a 0)]

include hC in
theorem diag_sum (K0 : ℝ) (hK0 : 0 ≤ K0) (hK : ∀ N : ℕ, ∑ m ∈ Finset.range N, a m ^ 2 ≤ K0 * N)
    (N : ℕ) (j : ℤ) :
    ∑ n ∈ Finset.range N, coeff a (n + j) ^ 2 ≤ (2 * K0 + 2 * C ^ 2) * weight j ^ 2 * N := by
  have hC0 := C_nonneg a C hC
  have hw1 := weight_ge_one j
  have hw2 : 1 ≤ weight j ^ 2 := by nlinarith
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = s := ⟨j.toNat, by omega⟩
    have e : ∀ n : ℕ, coeff a (n + (s : ℤ)) = a (s + n) := by
      intro n; rw [show (n : ℤ) + s = ((s + n : ℕ) : ℤ) by push_cast; ring, coeff_nat]
    simp_rw [e]
    by_cases hsN : s ≤ N
    · have h1 : ∑ n ∈ Finset.range N, a (s + n) ^ 2 ≤ ∑ m ∈ Finset.range (s + N), a m ^ 2 := by
        rw [Finset.sum_range_add]
        have : 0 ≤ ∑ m ∈ Finset.range s, a m ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        linarith
      have h2 := hK (s + N)
      have hsN' : (s:ℝ) ≤ N := by exact_mod_cast hsN
      have h3 : ((s + N : ℕ) : ℝ) ≤ 2 * N := by push_cast; linarith
      have hNn : (0:ℝ) ≤ N := N.cast_nonneg
      have h4 : K0 * ((s + N : ℕ) : ℝ) ≤ K0 * (2 * N) := mul_le_mul_of_nonneg_left h3 hK0
      have h5 : 0 ≤ 2 * K0 * N * (weight (s:ℤ) ^ 2 - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have h6 : 0 ≤ 2 * C ^ 2 * weight (s:ℤ) ^ 2 * N := by positivity
      nlinarith
    · push Not at hsN
      have hb : ∀ n ∈ Finset.range N, a (s + n) ^ 2 ≤ 2 * C ^ 2 * weight (s : ℤ) ^ 2 := by
        intro n hn
        have hn' := Finset.mem_range.1 hn
        have h1 := hC (s + n)
        have h2 : weight ((s + n : ℕ) : ℤ) ≤ weight ((2 * s : ℕ) : ℤ) := weight_mono _ _ (by omega)
        have h3 := weight_two_mul s
        have h4 : |a (s + n)| ≤ C * weight ((2 * s : ℕ) : ℤ) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 hC0)
        have h5 : a (s + n) ^ 2 ≤ (C * weight ((2 * s : ℕ) : ℤ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [mul_pow] at h5
        nlinarith [sq_nonneg C]
      have := Finset.sum_le_sum hb
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have hNn : (0:ℝ) ≤ N := N.cast_nonneg
      have : 0 ≤ K0 * weight (s:ℤ) ^ 2 * N := by positivity
      nlinarith
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = -(s : ℤ) := ⟨(-j).toNat, by omega⟩
    by_cases hsN : N ≤ s
    · have : ∑ n ∈ Finset.range N, coeff a (↑n + -↑s) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [coeff_neg a _ (by have := Finset.mem_range.1 hn; omega)]; ring
      rw [this]
      positivity
    · push Not at hsN
      obtain ⟨N', rfl⟩ : ∃ N', N = s + N' := ⟨N - s, by omega⟩
      rw [Finset.sum_range_add]
      have z : ∑ n ∈ Finset.range s, coeff a (↑n + -↑s) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [coeff_neg a _ (by have := Finset.mem_range.1 hn; omega)]; ring
      have e : ∀ n : ℕ, coeff a (((s + n : ℕ) : ℤ) + -↑s) = a n := by
        intro n; rw [show ((s + n : ℕ) : ℤ) + -↑s = ((n : ℕ) : ℤ) by push_cast; ring, coeff_nat]
      rw [z, zero_add]
      simp_rw [e]
      have h2 := hK N'
      have h3 : (N' : ℝ) ≤ ((s + N' : ℕ) : ℝ) := by push_cast; linarith [s.cast_nonneg (α := ℝ)]
      have hNn : (0:ℝ) ≤ ((s + N' : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg (sq_nonneg C) hNn, mul_nonneg hK0 hNn]

include hC in
theorem Mbound (K0 : ℝ) (hK0 : 0 ≤ K0) (hK : ∀ N : ℕ, ∑ m ∈ Finset.range N, a m ^ 2 ≤ K0 * N)
    (N : ℕ) (j k : ℤ) :
    |Mv a N j k| ≤ (2 * K0 + 2 * C ^ 2) * weight j * weight k := by
  set K := 2 * K0 + 2 * C ^ 2
  have hK0' : 0 ≤ K := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Mv]; have := weight_pos j; have := weight_pos k; positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun n => coeff a (n + j))
    (fun n => coeff a (n + k))
  have dj := diag_sum a C hC K0 hK0 hK N j
  have dk := diag_sum a C hC K0 hK0 hK N k
  have h1 : (∑ n ∈ Finset.range N, coeff a (n + j) * coeff a (n + k)) ^ 2 ≤
      (K * weight j * weight k * N) ^ 2 := by
    calc _ ≤ _ := cs
      _ ≤ (K * weight j ^ 2 * N) * (K * weight k ^ 2 * N) := by
          apply mul_le_mul dj dk (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have h2 : |∑ n ∈ Finset.range N, coeff a (n + j) * coeff a (n + k)| ≤
      K * weight j * weight k * N := by
    have hpos : 0 ≤ K * weight j * weight k * N := by
      have := weight_pos j; have := weight_pos k; positivity
    rw [← sq_abs] at h1
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hpos two_ne_zero).1 h1
  unfold Mv
  rw [abs_div, abs_of_pos hN', div_le_iff₀ hN']
  exact h2

end det2

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619 ComplexConjugate

section det3
variable (a : ℕ → ℝ) (C : ℝ) (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ))

include hC in
theorem coeff_bound (m : ℤ) : |coeff a m| ≤ C * weight m := by
  unfold coeff
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
    simpa using hC k
  · simp only [abs_zero]
    exact mul_nonneg (C_nonneg a C hC) (weight_pos m).le

theorem good_norm (b : Test) (hb : Good b) : Summable (fun j : ℤ => ‖b j‖) :=
  Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one j)) hb

include hC in
theorem loc_summable (b : Test) (hb : Good b) (n : ℕ) :
    Summable (fun j : ℤ => ‖b j * (coeff a (n + j) : ℂ)‖) := by
  have hC0 := C_nonneg a C hC
  have hsum : Summable (fun j : ℤ => C * weight n * ‖b j‖ + C * (weight j * ‖b j‖)) :=
    ((good_norm b hb).mul_left (C * weight n)).add (hb.mul_left C)
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hsum
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖b j‖ * |coeff a (n + j)| ≤ ‖b j‖ * (C * (weight n + weight j)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact le_trans (coeff_bound a C hC _) (mul_le_mul_of_nonneg_left (weight_add_le _ _) hC0)
    _ = C * weight n * ‖b j‖ + C * (weight j * ‖b j‖) := by ring

variable (havg : ∀ h : ℕ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m * a (m + h)) / N) atTop
    (𝓝 (delta h)))

theorem normsq_loc (b : Test) (hb : Good b) (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ)) (n : ℕ) :
    ((‖localized a b n‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℤ × ℤ, b p.1 * conj (b p.2) *
      ((coeff a (n + p.1) * coeff a (n + p.2) : ℝ) : ℂ) := by
  have hs := loc_summable a C hC b hb n
  have hs' : Summable (fun k : ℤ => ‖conj (b k) * (coeff a (n + k) : ℂ)‖) := by
    refine hs.congr (fun k => ?_)
    simp [norm_mul]
  have e1 : ((‖localized a b n‖ ^ 2 : ℝ) : ℂ) = localized a b n * conj (localized a b n) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : conj (localized a b n) = ∑' k : ℤ, conj (b k) * (coeff a (n + k) : ℂ) := by
    unfold localized
    rw [Complex.conj_tsum]
    congr 1; funext k
    rw [map_mul, Complex.conj_ofReal]
  rw [e1, e2]
  unfold localized
  rw [tsum_mul_tsum_of_summable_norm hs hs']
  congr 1; funext p
  push_cast; ring

theorem ergodic (b : Test) (hb : Good b) (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ))
    (havg : ∀ h : ℕ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m * a (m + h)) / N) atTop
      (𝓝 (delta h))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, ‖localized a b n‖ ^ 2) / (N : ℝ)) atTop
      (𝓝 (∑' j, ‖b j‖ ^ 2)) := by
  obtain ⟨K0, hK0, hK⟩ := K0_bound a havg
  set K := 2 * K0 + 2 * C ^ 2 with hKdef
  have hKnn : 0 ≤ K := by positivity
  have hsF : ∀ n : ℕ, Summable (fun p : ℤ × ℤ => b p.1 * conj (b p.2) *
      ((coeff a (n + p.1) * coeff a (n + p.2) : ℝ) : ℂ)) := by
    intro n
    have hs := loc_summable a C hC b hb n
    have hs' : Summable (fun k : ℤ => ‖conj (b k) * (coeff a (n + k) : ℂ)‖) := by
      refine hs.congr (fun k => ?_)
      simp [norm_mul]
    refine (summable_mul_of_summable_norm hs hs').congr (fun p => ?_)
    push_cast; ring
  have key : ∀ N : ℕ, (((∑ n ∈ Finset.range N, ‖localized a b n‖ ^ 2) / (N : ℝ) : ℝ) : ℂ) =
      ∑' p : ℤ × ℤ, b p.1 * conj (b p.2) * (Mv a N p.1 p.2 : ℂ) := by
    intro N
    rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [normsq_loc a C b hb hC]
    rw [← Summable.tsum_finsetSum (fun n _ => hsF n), ← tsum_div_const]
    congr 1; funext p
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    unfold Mv
    push_cast
    rfl
  have hdc := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (N : ℕ) (p : ℤ × ℤ) => b p.1 * conj (b p.2) * (Mv a N p.1 p.2 : ℂ))
    (g := fun p : ℤ × ℤ => b p.1 * conj (b p.2) * ((if p.1 = p.2 then 1 else 0 : ℝ) : ℂ))
    (bound := fun p : ℤ × ℤ => K * ((weight p.1 * ‖b p.1‖) * (weight p.2 * ‖b p.2‖)))
    ((hb.mul_of_nonneg hb (fun j => mul_nonneg (weight_pos j).le (norm_nonneg _))
      (fun j => mul_nonneg (weight_pos j).le (norm_nonneg _))).mul_left K)
    (fun p => ((Complex.continuous_ofReal.tendsto _).comp (Mconv a havg p.1 p.2)).const_mul _)
    (Eventually.of_forall (fun N p => by
      have hM := Mbound a C hC K0 hK0 hK N p.1 p.2
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      calc ‖b p.1‖ * ‖b p.2‖ * |Mv a N p.1 p.2| ≤
          ‖b p.1‖ * ‖b p.2‖ * (K * weight p.1 * weight p.2) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = _ := by ring))
  have hlim : ∑' p : ℤ × ℤ, b p.1 * conj (b p.2) * ((if p.1 = p.2 then 1 else 0 : ℝ) : ℂ) =
      ((∑' j, ‖b j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    have hinj : Function.Injective (fun j : ℤ => (j, j)) := fun x y h => by simpa using h
    rw [← hinj.tsum_eq]
    · congr 1; funext j
      show b j * conj (b j) * ((if j = j then 1 else 0 : ℝ) : ℂ) = ((‖b j‖ ^ 2 : ℝ) : ℂ)
      rw [if_pos rfl, Complex.ofReal_one, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro p hp
      by_cases h : p.1 = p.2
      · exact ⟨p.1, by ext <;> simp [h]⟩
      · exfalso; apply hp; simp [h]
  rw [hlim] at hdc
  have hdc' : Tendsto (fun N : ℕ => (((∑ n ∈ Finset.range N, ‖localized a b n‖ ^ 2) /
      (N : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((∑' j, ‖b j‖ ^ 2 : ℝ) : ℂ)) := by
    refine hdc.congr (fun N => (key N).symm)
  have := (Complex.continuous_re.tendsto _).comp hdc'
  rw [Complex.ofReal_re] at this
  exact this.congr (fun N => Complex.ofReal_re _)

end det3

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619 ComplexConjugate

theorem weight_le_lin (m : ℕ) : weight (m : ℤ) ≤ 1 + m := by
  have h1 : weight (m : ℤ) ^ 2 ≤ (1 + (m : ℝ)) ^ 2 := by
    rw [weight_nat]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + m by positivity)
    nlinarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  exact (pow_le_pow_iff_left₀ (weight_pos _).le (by positivity) two_ne_zero).mp h1

theorem geom_lin (C r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => C * (1 + n) * r ^ n) := by
  have h1 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr
  have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr)
  refine ((h1.add h2).mul_left C).congr (fun n => ?_)
  ring

section det4
variable (a : ℕ → ℝ) (C : ℝ)

theorem term_bound (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ)) (n : ℕ) (z : ℂ) :
    ‖(a n : ℂ) * z ^ n‖ ≤ C * (1 + n) * ‖z‖ ^ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hC0 := C_nonneg a C hC
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (hC n) (mul_le_mul_of_nonneg_left (weight_le_lin n) hC0)

theorem part1 (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ)) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n => (a n : ℂ) * z ^ n) :=
  Summable.of_norm_bounded (geom_lin C ‖z‖ (norm_nonneg _) hz) (fun n => term_bound a C hC n z)

theorem part2 (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ)) :
    DifferentiableOn ℂ (powerSeries a) (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r := (‖z‖ + 1) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hD : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, (a n : ℂ) * w ^ n) (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (geom_lin C r hr0 hr1)
    · intro n
      exact ((differentiable_const _).mul (differentiable_pow n)).differentiableOn
    · exact Metric.isOpen_ball
    · intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      refine le_trans (term_bound a C hC n w) ?_
      have hC0 := C_nonneg a C hC
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hw.le n
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; rw [hr]; linarith
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds hzr)).differentiableWithinAt

theorem circle_norm (t : ℝ) (n : ℕ) : ‖circleTerm a t n‖ = |a n| := by
  unfold circleTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have : (2 * (π : ℂ) * Complex.I * n * t).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero, mul_one]

theorem part3 (havg : ∀ h : ℕ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m * a (m + h)) / N)
    atTop (𝓝 (delta h))) (t : ℝ) :
    ¬ ∃ z : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, circleTerm a t n) atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), circleTerm a t n) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).mpr hz
  have h2 := h1.sub hz
  rw [sub_self] at h2
  have h3 : Tendsto (fun N => circleTerm a t N) atTop (𝓝 0) := by
    refine h2.congr (fun N => ?_)
    rw [Finset.sum_range_succ]; ring
  have h4 : Tendsto (fun N => a N ^ 2) atTop (𝓝 0) := by
    have := h3.norm
    rw [norm_zero] at this
    have h5 : Tendsto (fun N => ‖circleTerm a t N‖ ^ 2) atTop (𝓝 (0 ^ 2)) := this.pow 2
    rw [zero_pow two_ne_zero] at h5
    refine h5.congr (fun N => ?_)
    rw [circle_norm, sq_abs]
  have h6 := h4.cesaro
  have h7 := havg 0
  simp only [delta, if_pos rfl, add_zero] at h7
  have h8 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, a i ^ 2) atTop (𝓝 1) := by
    refine h7.congr (fun N => ?_)
    rw [div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have := tendsto_nhds_unique h6 h8
  norm_num at this

theorem part4a (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ)) (b : Test) (hb : Good b) :
    Summable (fun n : ℕ => (a n : ℂ) * b n) := by
  have hs : Summable (fun n : ℕ => weight (n : ℤ) * ‖b (n : ℤ)‖) :=
    hb.comp_injective Nat.cast_injective
  refine Summable.of_norm_bounded (hs.mul_left C) (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)

theorem part4b (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ)) (b : Test) (hb : Good b) :
    Tendsto (pairingAt a b) (𝓝[<] 1) (𝓝 (action a b)) := by
  have hs := (part4a a C hC b hb).norm
  unfold pairingAt action
  apply tendsto_tsum_of_dominated_convergence hs
  · intro n
    have hc : Continuous (fun r : ℝ => (r : ℂ) ^ n * ((a n : ℂ) * b n)) :=
      (Complex.continuous_ofReal.pow n).mul continuous_const
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

theorem boundary_of (hC : ∀ m : ℕ, |a m| ≤ C * weight (m : ℤ))
    (havg : ∀ h : ℕ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, a m * a (m + h)) / N) atTop
      (𝓝 (delta h))) : Boundary a := by
  refine ⟨part1 a C hC, part2 a C hC, part3 a havg, fun b hb => ⟨part4a a C hC b hb,
    part4b a C hC b hb, fun n => (loc_summable a C hC b hb n).of_norm, ergodic a C b hb hC havg⟩⟩

end det4

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

theorem gauss_tail (ε : ℝ) (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {x | ε ≤ x} ≤ Real.exp (-(ε ^ 2) / 2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) ε hε
    (integrable_exp_mul_gaussianReal ε)
  calc _ = (gaussianReal 0 1).real {ω | ε ≤ id ω} := rfl
    _ ≤ _ := h
    _ = _ := by
      rw [mgf_id_gaussianReal, ← Real.exp_add]
      congr 1; push_cast; ring

theorem neg_law : HasLaw (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨measurable_neg.aemeasurable, by rw [gaussianReal_map_neg, neg_zero]⟩

theorem exp_weight (n : ℕ) :
    Real.exp (-((2 * weight (n : ℤ)) ^ 2) / 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have hw := weight_nat n
  have hpos : (0 : ℝ) < 1 + n := by positivity
  have e1 : -((2 * weight (n : ℤ)) ^ 2) / 2 = -2 - (Real.log (1 + n) + Real.log (1 + n)) := by
    have : (2 * weight (n : ℤ)) ^ 2 = 4 * weight (n : ℤ) ^ 2 := by ring
    rw [this, hw]; ring
  rw [e1]
  calc Real.exp (-2 - (Real.log (1 + n) + Real.log (1 + n))) ≤
      Real.exp (-(Real.log (1 + n) + Real.log (1 + n))) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = 1 / ((n : ℝ) + 1) ^ 2 := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hpos, one_div, sq, add_comm (n : ℝ) 1]

theorem summable_inv_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.congr (fun n => ?_)
  push_cast; ring

section prob1
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem bc_sum (Y : ℕ → Ω → ℝ) (hY : ∀ n, HasLaw (Y n) (gaussianReal 0 1) μ) :
    (∑' n : ℕ, μ {ω | 2 * weight (n : ℤ) ≤ Y n ω}) ≠ ⊤ := by
  have hle : ∀ n : ℕ, μ {ω | 2 * weight (n : ℤ) ≤ Y n ω} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have hm : MeasurableSet {x : ℝ | 2 * weight (n : ℤ) ≤ x} := measurableSet_le measurable_const measurable_id
    rw [(hY n).measureReal_eq hm]
    exact le_trans (gauss_tail _ (by have := weight_pos (n : ℤ); positivity)) (exp_weight n)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2)) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_inv_sq]
  exact ENNReal.tsum_le_tsum hle

theorem growth (X : ℕ → Ω → ℝ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ m : ℕ, |X m ω| ≤ C * weight (m : ℤ) := by
  have h1 := ae_eventually_notMem (bc_sum μ X hlaw)
  have h2 := ae_eventually_notMem (bc_sum μ (fun n ω => -X n ω) (fun n => neg_law.comp (hlaw n)))
  filter_upwards [h1, h2] with ω hω1 hω2
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hω1.and hω2)
  refine ⟨2 + ∑ m ∈ Finset.range N0, |X m ω|, fun m => ?_⟩
  have hS : 0 ≤ ∑ m ∈ Finset.range N0, |X m ω| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hw1 := weight_ge_one (m : ℤ)
  by_cases hm : m < N0
  · have : |X m ω| ≤ ∑ m ∈ Finset.range N0, |X m ω| :=
      Finset.single_le_sum (f := fun i => |X i ω|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hm)
    nlinarith
  · obtain ⟨ha, hb⟩ := hN0 m (by omega)
    simp only [Set.mem_ofPred_eq, not_le] at ha hb
    have : |X m ω| < 2 * weight (m : ℤ) := abs_lt.mpr ⟨by linarith, ha⟩
    nlinarith

end prob1

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

theorem block_sum (q : ℕ) (Z : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range (q * K), Z m =
      ∑ r ∈ Finset.range q, ∑ k ∈ Finset.range K, Z (r + q * k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show q * (K + 1) = q * K + q by ring, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun r _ => by rw [add_comm (q * K) r])

theorem cesaro_split (q : ℕ) (hq : 0 < q) (Z : ℕ → ℝ)
    (h : ∀ r < q, Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, Z (r + q * k)) / K) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, Z m) / N) atTop (𝓝 0) := by
  set A : ℕ → ℕ → ℝ := fun r K => (∑ k ∈ Finset.range K, Z (r + q * k)) / K with hA
  set D : ℕ → ℕ → ℝ := fun r K => Z (r + q * K) / (K + 1) with hD
  have hSA : ∀ r K, ∑ k ∈ Finset.range K, Z (r + q * k) = K * A r K := by
    intro r K
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp
    · simp only [hA]
      have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      field_simp
  have hDlim : ∀ r < q, Tendsto (D r) atTop (𝓝 0) := by
    intro r hr
    have h1 : Tendsto (fun K : ℕ => A r (K + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (h r hr)
    have h2 : Tendsto (fun K : ℕ => ((K : ℝ) / (K + 1)) * A r K) atTop (𝓝 0) := by
      have h0 : Tendsto (fun K : ℕ => ‖A r K‖) atTop (𝓝 0) := by
        have := (h r hr).norm
        rw [norm_zero] at this
        exact this
      apply squeeze_zero_norm _ h0
      intro K
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      linarith
    have e : ∀ K : ℕ, D r K = A r (K + 1) - ((K : ℝ) / (K + 1)) * A r K := by
      intro K
      have h3 := hSA r (K + 1)
      rw [Finset.sum_range_succ, hSA r K] at h3
      push_cast at h3
      simp only [hD]
      have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      linarith
    have := h1.sub h2
    rw [sub_zero] at this
    exact this.congr (fun K => (e K).symm)
  have hbound : ∀ N : ℕ, 1 ≤ N → ‖(∑ m ∈ Finset.range N, Z m) / N‖ ≤
      ∑ r ∈ Finset.range q, |A r (N / q)| + 2 * ∑ i ∈ Finset.range q, |D i (N / q)| := by
    intro N hN
    set K := N / q with hKdef
    have hNK : q * K + N % q = N := Nat.div_add_mod N q
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N q
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hsplit : ∑ m ∈ Finset.range N, Z m = ∑ r ∈ Finset.range q, (K : ℝ) * A r K +
        ∑ i ∈ Finset.range (N % q), Z (i + q * K) := by
      conv_lhs => rw [← hNK]
      rw [Finset.sum_range_add, block_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun r _ => hSA r K)
      · exact Finset.sum_congr rfl (fun i _ => by rw [add_comm])
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ hNpos, hsplit]
    have hρ : N % q ≤ q := (Nat.mod_lt N hq).le
    calc |∑ r ∈ Finset.range q, (K : ℝ) * A r K + ∑ i ∈ Finset.range (N % q), Z (i + q * K)|
        ≤ ∑ r ∈ Finset.range q, |(K : ℝ) * A r K| + ∑ i ∈ Finset.range (N % q), |Z (i + q * K)| :=
          (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
            (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ r ∈ Finset.range q, (N : ℝ) * |A r K| + ∑ i ∈ Finset.range q, |Z (i + q * K)| := by
          apply add_le_add
          · apply Finset.sum_le_sum; intro r _
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_right hKN (abs_nonneg _)
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hρ)
              (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ r ∈ Finset.range q, (N : ℝ) * |A r K| + ∑ i ∈ Finset.range q, 2 * N * |D i K| := by
          apply add_le_add le_rfl
          apply Finset.sum_le_sum; intro i _
          have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
          have e : Z (i + q * K) = (K + 1) * D i K := by simp only [hD]; field_simp
          rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < K + 1)]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.mul_sum]; simp_rw [mul_assoc]; rw [← Finset.mul_sum]; ring
  have hdiv : Tendsto (fun N : ℕ => N / q) atTop atTop := Nat.tendsto_div_const_atTop hq.ne'
  have t1 : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range q, |A r (N / q)|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range q)
      (fun r hr => ((h r (Finset.mem_range.mp hr)).abs).comp hdiv)
    simpa using this
  have t2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range q, |D i (N / q)|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range q)
      (fun r hr => ((hDlim r (Finset.mem_range.mp hr)).abs).comp hdiv)
    simpa using this
  have hlim := t1.add (t2.const_mul 2)
  rw [mul_zero, add_zero] at hlim
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨1, hbound⟩) hlim

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

theorem gint : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl

theorem gint2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

theorem gmean : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal

theorem gsecond : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    integral_id_gaussianReal
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

theorem identDistrib_of_hasLaw {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    {Y Y' : Ω → ℝ} (hY : HasLaw Y ν μ) (hY' : HasLaw Y' ν μ) : IdentDistrib Y Y' μ μ :=
  ⟨hY.aemeasurable, hY'.aemeasurable, by rw [hY.map_eq, hY'.map_eq]⟩

theorem key_ne (h a b r : ℕ) (hh : 0 < h) (hab : a ≠ b) : r + h * a ≠ r + h * b := by
  intro e
  exact hab (Nat.eq_of_mul_eq_mul_left hh (by omega))

section prob2
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ)

include hind hlaw in
theorem pair_law (i j : ℕ) (hij : i ≠ j) :
    HasLaw (fun ω => (X i ω, X j ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ := by
  refine ⟨(hlaw i).aemeasurable.prodMk (hlaw j).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hlaw i).aemeasurable (hlaw j).aemeasurable).mp
    (hind.indepFun hij), (hlaw i).map_eq, (hlaw j).map_eq]

theorem mul_law : HasLaw (fun p : ℝ × ℝ => p.1 * p.2)
    (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 * p.2))
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ⟨(measurable_fst.mul measurable_snd).aemeasurable, rfl⟩

include hind hlaw in
theorem prod_facts (i j : ℕ) (hij : i ≠ j) :
    Integrable (fun ω => X i ω * X j ω) μ ∧ ∫ ω, X i ω * X j ω ∂μ = 0 := by
  have hp := pair_law μ X hind hlaw i j hij
  have hg : Integrable (fun p : ℝ × ℝ => p.1 * p.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    gint.mul_prod gint
  constructor
  · have := (integrable_map_measure (f := fun ω => (X i ω, X j ω))
      (g := fun p : ℝ × ℝ => p.1 * p.2) (by rw [hp.map_eq]; exact hg.aestronglyMeasurable)
      hp.aemeasurable).mp (by rw [hp.map_eq]; exact hg)
    exact this
  · have := hp.integral_comp (f := fun p : ℝ × ℝ => p.1 * p.2) hg.aestronglyMeasurable
    rw [integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), gmean, mul_zero] at this
    exact this

include hind hlaw in
theorem slln_sq : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, X m ω * X (m + 0) ω) / N)
    atTop (𝓝 (delta 0)) := by
  have hlaw2 : ∀ n, HasLaw (fun ω => X n ω ^ 2) ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2)) μ :=
    fun n => (show HasLaw (fun x : ℝ => x ^ 2) ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2))
      (gaussianReal 0 1) from ⟨(measurable_id.pow_const 2).aemeasurable, rfl⟩).comp (hlaw n)
  have hint : Integrable (fun ω => X 0 ω ^ 2) μ := by
    have := (integrable_map_measure (f := X 0) (g := fun x : ℝ => x ^ 2)
      (by rw [(hlaw 0).map_eq]; exact gint2.aestronglyMeasurable) (hlaw 0).aemeasurable).mp
      (by rw [(hlaw 0).map_eq]; exact gint2)
    exact this
  have hmean : ∫ ω, X 0 ω ^ 2 ∂μ = 1 := by
    have := (hlaw 0).integral_comp (f := fun x : ℝ => x ^ 2) gint2.aestronglyMeasurable
    rw [gsecond] at this
    exact this
  have hs := strong_law_ae_real (μ := μ) (fun m ω => X m ω ^ 2) hint
    (fun i j hij => (hind.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
    (fun i => identDistrib_of_hasLaw (hlaw2 i) (hlaw2 0))
  filter_upwards [hs] with ω hω
  rw [hmean] at hω
  simp only [delta, if_pos rfl, add_zero]
  refine hω.congr (fun N => ?_)
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

include hind hlaw in
theorem slln_class (h r : ℕ) (hh : 0 < h) :
    ∀ᵐ ω ∂μ, Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K,
      X (r + 2 * h * k) ω * X (r + 2 * h * k + h) ω) / K) atTop (𝓝 0) := by
  set Y : ℕ → Ω → ℝ := fun k ω => X (r + 2 * h * k) ω * X (r + 2 * h * k + h) ω with hY
  have hne : ∀ k, r + 2 * h * k ≠ r + 2 * h * k + h := fun k => by omega
  have hlawY : ∀ k, HasLaw (Y k)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 * p.2)) μ :=
    fun k => mul_law.comp (pair_law μ X hind hlaw _ _ (hne k))
  have hfacts := prod_facts μ X hind hlaw _ _ (hne 0)
  have hindY : Pairwise (fun k k' => Y k ⟂ᵢ[μ] Y k') := by
    intro k k' hkk
    have e1 : r + 2 * h * k ≠ r + 2 * h * k' := by
      intro e; exact key_ne h (2 * k) (2 * k') r hh (by omega) (by linarith)
    have e2 : r + 2 * h * k ≠ r + 2 * h * k' + h := by
      intro e; exact key_ne h (2 * k) (2 * k' + 1) r hh (by omega) (by linarith)
    have e3 : r + 2 * h * k + h ≠ r + 2 * h * k' := by
      intro e; exact key_ne h (2 * k + 1) (2 * k') r hh (by omega) (by linarith)
    have e4 : r + 2 * h * k + h ≠ r + 2 * h * k' + h := by
      intro e; exact key_ne h (2 * k) (2 * k') r hh (by omega) (by linarith)
    have := (hind.indepFun_prodMk_prodMk₀ (fun i => (hlaw i).aemeasurable) _ _ _ _ e1 e2 e3 e4).comp
      (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd)
    exact this
  have hs := strong_law_ae_real (μ := μ) Y hfacts.1 hindY
    (fun k => identDistrib_of_hasLaw (hlawY k) (hlawY 0))
  filter_upwards [hs] with ω hω
  have h0 : μ[Y 0] = 0 := hfacts.2
  rw [h0] at hω
  exact hω

include hind hlaw in
theorem slln_all : ∀ᵐ ω ∂μ, ∀ h : ℕ, Tendsto (fun N : ℕ =>
    (∑ m ∈ Finset.range N, X m ω * X (m + h) ω) / N) atTop (𝓝 (delta h)) := by
  rw [ae_all_iff]
  intro h
  rcases Nat.eq_zero_or_pos h with hh | hh
  · subst hh; exact slln_sq μ X hind hlaw
  · have hc : ∀ᵐ ω ∂μ, ∀ r : ℕ, Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K,
        X (r + 2 * h * k) ω * X (r + 2 * h * k + h) ω) / K) atTop (𝓝 0) :=
      ae_all_iff.mpr (fun r => slln_class μ X hind hlaw h r hh)
    filter_upwards [hc] with ω hω
    have hd : delta h = 0 := by simp [delta, hh.ne']
    rw [hd]
    apply cesaro_split (2 * h) (by omega) (fun m => X m ω * X (m + h) ω)
    intro r _
    exact hω r

end prob2

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619
open scoped NNReal

section prob3
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem law_lim (S : ℕ → Ω → ℝ) (Y : Ω → ℝ) (v : ℕ → ℝ) (v0 : ℝ)
    (hS : ∀ N, HasLaw (S N) (gaussianReal 0 (v N).toNNReal) μ) (hv : Tendsto v atTop (𝓝 v0))
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun N => S N ω) atTop (𝓝 (Y ω))) :
    HasLaw Y (gaussianReal 0 v0.toNNReal) μ := by
  have hcf : ∀ θ : ℝ, Tendsto (fun N => charFun (gaussianReal 0 (v N).toNNReal) θ) atTop
      (𝓝 (charFun (gaussianReal 0 v0.toNNReal) θ)) := by
    intro θ
    simp only [charFun_gaussianReal]
    apply Tendsto.cexp
    apply Tendsto.sub tendsto_const_nhds
    apply Tendsto.div_const
    apply Tendsto.mul_const
    have hc : Continuous (fun w : ℝ => ((w.toNNReal : ℝ≥0) : ℂ)) := by fun_prop
    exact (hc.tendsto v0).comp hv
  let μN : ℕ → ProbabilityMeasure ℝ := fun N => ⟨gaussianReal 0 (v N).toNNReal, inferInstance⟩
  let μ0 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v0.toNNReal, inferInstance⟩
  have h1 : Tendsto μN atTop (𝓝 μ0) := ProbabilityMeasure.tendsto_of_tendsto_charFun hcf
  have hmeas : ∀ N, AEMeasurable (S N) μ := fun N => (hS N).aemeasurable
  have hY := tendstoInMeasure_of_tendsto_ae (fun N => (hmeas N).aestronglyMeasurable) hconv
  have hdist := hY.tendstoInDistribution hmeas
  have h2 := hdist.tendsto
  have h3 : (fun n => (⟨μ.map (S n),
      Measure.isProbabilityMeasure_map (hdist.forall_aemeasurable n)⟩ : ProbabilityMeasure ℝ))
      = μN := funext (fun n => Subtype.ext ((hS n).map_eq))
  rw [h3] at h2
  have h4 := tendsto_nhds_unique h2 h1
  exact ⟨hdist.aemeasurable_limit, congrArg Subtype.val h4⟩

theorem const_mul_law (c : ℝ) : HasLaw (fun x : ℝ => c * x) (gaussianReal 0 (c ^ 2).toNNReal)
    (gaussianReal 0 1) := by
  refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg c)]

variable (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ)

include hind hlaw in
theorem psum_law (β : ℕ → ℝ) (N : ℕ) :
    HasLaw (fun ω => ∑ n ∈ Finset.range N, β n * X n ω)
      (gaussianReal 0 (∑ n ∈ Finset.range N, β n ^ 2).toNNReal) μ := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  | succ N ih =>
    have hY : HasLaw (fun ω => β N * X N ω) (gaussianReal 0 (β N ^ 2).toNNReal) μ :=
      (const_mul_law (β N)).comp (hlaw N)
    have hdisj : Disjoint (Finset.range N) {N} := by simp
    have hi := (hind.indepFun_finset₀ (Finset.range N) {N} hdisj (fun i => (hlaw i).aemeasurable)).comp
      (φ := fun x : Finset.range N → ℝ => ∑ i : Finset.range N, β i * x i)
      (ψ := fun y : ({N} : Finset ℕ) → ℝ => β N * y ⟨N, Finset.mem_singleton_self N⟩)
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply _)))
      (measurable_const.mul (measurable_pi_apply _))
    have e1 : (fun x : Finset.range N → ℝ => ∑ i : Finset.range N, β i * x i) ∘
        (fun ω (i : Finset.range N) => X i ω) = fun ω => ∑ n ∈ Finset.range N, β n * X n ω := by
      funext ω
      simp only [Function.comp_apply]
      exact Finset.sum_coe_sort (Finset.range N) (fun i => β i * X i ω)
    have e2 : (fun y : ({N} : Finset ℕ) → ℝ => β N * y ⟨N, Finset.mem_singleton_self N⟩) ∘
        (fun ω (i : ({N} : Finset ℕ)) => X i ω) = fun ω => β N * X N ω := rfl
    rw [e1, e2] at hi
    have hadd := hi.hasLaw_add ih hY
    rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
    have e3 : (fun ω => ∑ n ∈ Finset.range (N + 1), β n * X n ω) =
        (fun ω => ∑ n ∈ Finset.range N, β n * X n ω) + (fun ω => β N * X N ω) := by
      funext ω; simp [Finset.sum_range_succ]
    have e4 : (∑ n ∈ Finset.range (N + 1), β n ^ 2).toNNReal =
        (∑ n ∈ Finset.range N, β n ^ 2).toNNReal + (β N ^ 2).toNNReal := by
      rw [Finset.sum_range_succ, Real.toNNReal_add (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        (sq_nonneg _)]
    rw [e3, e4]
    exact hadd

end prob3

end OMA.W3041c

namespace OMA.W3041c
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_138619

theorem re_sq_summable (b : Test) (hb : Good b) : Summable (fun n : ℕ => (b n).re ^ 2) := by
  have hg : Summable (fun n : ℕ => weight (n : ℤ) * ‖b (n : ℤ)‖) :=
    hb.comp_injective Nat.cast_injective
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (hg.mul_left (∑' n : ℕ, weight (n : ℤ) * ‖b (n : ℤ)‖))
  have h0 : 0 ≤ weight (n : ℤ) * ‖b (n : ℤ)‖ := mul_nonneg (weight_pos _).le (norm_nonneg _)
  have h1 : |(b n).re| ≤ weight (n : ℤ) * ‖b (n : ℤ)‖ :=
    (Complex.abs_re_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one _))
  have h2 : weight (n : ℤ) * ‖b (n : ℤ)‖ ≤ ∑' n : ℕ, weight (n : ℤ) * ‖b (n : ℤ)‖ :=
    hg.le_tsum n (fun j _ => mul_nonneg (weight_pos _).le (norm_nonneg _))
  rw [← sq_abs]
  nlinarith [abs_nonneg (b n).re]

theorem aux : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ n, HasLaw (X n) (gaussianReal 0 1) μ) →
      (∀ᵐ ω ∂μ, Boundary (fun n => X n ω)) ∧
      ∀ b : Test, Good b →
        HasLaw (fun ω => (action (fun n => X n ω) b).re)
          (gaussianReal 0 (∑' n : ℕ, (b n).re ^ 2).toNNReal) μ := by
  intro Ω _ μ _ X hind hlaw
  have hg := growth μ X hlaw
  have hs := slln_all μ X hind hlaw
  constructor
  · filter_upwards [hg, hs] with ω hω1 hω2
    obtain ⟨C, hC⟩ := hω1
    exact boundary_of (fun n => X n ω) C hC hω2
  · intro b hb
    apply law_lim μ (fun N ω => ∑ n ∈ Finset.range N, (b n).re * X n ω) _
      (fun N => ∑ n ∈ Finset.range N, (b n).re ^ 2) _
      (fun N => psum_law μ X hind hlaw (fun n => (b n).re) N)
      (re_sq_summable b hb).hasSum.tendsto_sum_nat
    filter_upwards [hg] with ω hω
    obtain ⟨C, hC⟩ := hω
    have hsum := part4a (fun n => X n ω) C hC b hb
    have := (Complex.hasSum_re hsum.hasSum).tendsto_sum_nat
    refine this.congr (fun N => ?_)
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.re_ofReal_mul, mul_comm]

end OMA.W3041c

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := OMA.W3041c.aux

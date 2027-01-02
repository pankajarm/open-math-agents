import OMAStatements.S_oeis_a082031_c2
import Mathlib
open Finset Nat

/-! Part (i): the proof now on upstream main (PR #191521 by Pascallisch), with the namespaces renamed.
Parts (ii) to (ix) are added here. -/

namespace A082031C2Aux

open OMA.S_oeis_a082031_c2

def u (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ) * 2 ^ (n - k)

def v (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ((k : ℤ) + 1) * (n.descFactorial k : ℤ) * 2 ^ (n - k)

def w (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ((k + 2).choose 2 : ℤ) * (n.descFactorial k : ℤ) * 2 ^ (n - k)

theorem a_eq (n : ℕ) : a n = w n := by
  unfold a w
  apply sum_congr rfl
  intro k _
  rw [descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

theorem u_succ (n : ℕ) : u (n + 1) = 2 ^ (n + 1) + ((n : ℤ) + 1) * u n := by
  unfold u
  rw [sum_range_succ' (fun k => ((n + 1).descFactorial k : ℤ) * 2 ^ (n + 1 - k)),
    mul_sum]
  simp only [descFactorial_zero, cast_one, one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
  push_cast
  ring

theorem v_succ (n : ℕ) : v (n + 1) = 2 ^ (n + 1) + ((n : ℤ) + 1) * (v n + u n) := by
  unfold u v
  rw [sum_range_succ' (fun k => ((k : ℤ) + 1) * ((n + 1).descFactorial k : ℤ) *
    2 ^ (n + 1 - k)), ← sum_add_distrib, mul_sum]
  simp only [descFactorial_zero, cast_one, cast_zero, zero_add, one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
  push_cast
  ring

theorem w_succ (n : ℕ) : w (n + 1) = 2 ^ (n + 1) + ((n : ℤ) + 1) * (w n + v n + u n) := by
  unfold u v w
  rw [sum_range_succ' (fun k => ((k + 2).choose 2 : ℤ) * ((n + 1).descFactorial k : ℤ) *
    2 ^ (n + 1 - k)), ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  simp only [descFactorial_zero, cast_one, zero_add, choose_self,
    one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  have hc : ((k + 1 + 2).choose 2 : ℤ) = ((k + 2).choose 2 : ℤ) + ((k : ℤ) + 2) := by
    have h : (k + 1 + 2).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 from by ring, choose_succ_succ]
    rw [h, choose_one_right]
    push_cast
    ring
  rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right, hc]
  push_cast
  ring

theorem v_closed (n : ℕ) : v n = ((n : ℤ) - 1) * u n + 2 ^ (n + 1) := by
  induction n with
  | zero => simp [u, v]
  | succ n ih =>
    rw [v_succ, u_succ, ih]
    push_cast
    ring

theorem w_closed (n : ℕ) : 2 * w n = ((n : ℤ) ^ 2 - n + 2) * u n + n * 2 ^ (n + 1) := by
  induction n with
  | zero => simp [u, w]
  | succ n ih =>
    have e : 2 * w (n + 1) = 2 * 2 ^ (n + 1) + ((n : ℤ) + 1) * (2 * w n + 2 * v n + 2 * u n) := by
      rw [w_succ]
      ring
    rw [e, ih, v_closed, u_succ]
    push_cast
    ring

theorem rec (m : ℕ) :
    w (m + 2) + (-((m : ℤ) + 2) - 4) * w (m + 1) + 2 * (((m : ℤ) + 2) - 1) * w m = 0 := by
  have h2 := w_closed (m + 2)
  have h1 := w_closed (m + 1)
  have h0 := w_closed m
  have hu2 := u_succ (m + 1)
  have hu1 := u_succ m
  push_cast at h2 h1 hu2
  have key : 2 * (w (m + 2) + (-((m : ℤ) + 2) - 4) * w (m + 1) +
      2 * (((m : ℤ) + 2) - 1) * w m) = 0 := by
    have e : 2 * (w (m + 2) + (-((m : ℤ) + 2) - 4) * w (m + 1) +
        2 * (((m : ℤ) + 2) - 1) * w m) =
        2 * w (m + 2) + (-((m : ℤ) + 2) - 4) * (2 * w (m + 1)) +
          2 * (((m : ℤ) + 2) - 1) * (2 * w m) := by ring
    rw [e, h2, h1, h0, hu2, hu1]
    ring
  exact (mul_eq_zero.mp key).resolve_left (by norm_num)

end A082031C2Aux

namespace A082031C2Aux

open OMA.S_oeis_a082031_c2 PowerSeries

/-- Bala's first-order recurrence, shifted: n = m + 1. -/
theorem first_order (m : ℕ) :
    (((m + 1 : ℕ) : ℤ) ^ 2 - 3 * ((m + 1 : ℕ) : ℤ) + 4) * a (m + 1) =
      2 ^ (m + 1 + 2) + ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) + 2) * a m := by
  rw [a_eq, a_eq]
  have h1 := w_closed (m + 1)
  have h0 := w_closed m
  have hu := u_succ m
  push_cast at h1 ⊢
  have key : 2 * ((((m : ℤ) + 1) ^ 2 - 3 * ((m : ℤ) + 1) + 4) * w (m + 1)) =
      2 * (2 ^ (m + 1 + 2) + ((m : ℤ) + 1) * (((m : ℤ) + 1) ^ 2 - ((m : ℤ) + 1) + 2) * w m) := by
    linear_combination ((m : ℤ) ^ 2 - m + 2) * h1 - ((m : ℤ) + 1) * ((m : ℤ) ^ 2 + m + 2) * h0 +
      ((m : ℤ) ^ 2 - m + 2) * ((m : ℤ) ^ 2 + m + 2) * hu
  linarith

theorem egf : PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) =
    PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) * ((1 - PowerSeries.X) ^ 3)⁻¹ := by
  have hG : ((1 - X : PowerSeries ℚ) ^ 3)⁻¹ = PowerSeries.mk fun n => (((2 + n).choose 2 : ℕ) : ℚ) := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    exact mk_add_choose_mul_one_sub_pow_eq_one (S := ℚ) (d := 2)
  rw [hG, mul_comm]
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (PowerSeries.mk fun n => (((2 + n).choose 2 : ℕ) : ℚ)) *
      coeff j (rescale (2 : ℚ) (exp ℚ)))]
  simp only [coeff_mk, coeff_rescale, coeff_exp]
  unfold a
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
  have hf := Nat.choose_mul_factorial_mul_factorial hk'
  have hq : ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) = (n.factorial : ℚ) := by
    exact_mod_cast hf
  have hnz : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hnz2 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hc : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [add_comm 2 k, ← hq]
  field_simp

theorem b_rec (n : ℕ) (hn : 2 ≤ n) :
    b n + (-(n : ℚ) - 4) * b (n - 1) + 2 * ((n : ℚ) - 1) * b (n - 2) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
  simp only [b, Nat.factorial_succ]
  push_cast
  ring

theorem step (m : ℕ) : (a (m + 1) : ℚ) / b (m + 1) - (a m : ℚ) / b m =
    16 * ((2 : ℚ) ^ m / (((m + 1).factorial : ℚ) * ((m : ℚ) ^ 4 + 3 * (m : ℚ) ^ 2 + 4))) := by
  have h := first_order m
  have hq : (((m : ℚ) + 1) ^ 2 - 3 * ((m : ℚ) + 1) + 4) * (a (m + 1) : ℚ) =
      2 ^ (m + 1 + 2) + ((m : ℚ) + 1) * (((m : ℚ) + 1) ^ 2 - ((m : ℚ) + 1) + 2) * (a m : ℚ) := by
    exact_mod_cast h
  have hP0 : (0 : ℚ) < (m : ℚ) ^ 2 - m + 2 := by nlinarith
  have hP1 : (0 : ℚ) < (m : ℚ) ^ 2 + m + 2 := by positivity
  have hb0 : b m = (m.factorial : ℚ) * ((m : ℚ) ^ 2 - m + 2) / 2 := by unfold b; ring
  have hb1 : b (m + 1) = ((m.factorial : ℚ) * ((m : ℚ) + 1)) * ((m : ℚ) ^ 2 + m + 2) / 2 := by
    unfold b; rw [Nat.factorial_succ]; push_cast; ring
  have hfa : (0 : ℚ) < (m.factorial : ℚ) := by positivity
  rw [hb0, hb1, Nat.factorial_succ]
  push_cast
  have e4 : (m : ℚ) ^ 4 + 3 * (m : ℚ) ^ 2 + 4 = ((m : ℚ) ^ 2 - m + 2) * ((m : ℚ) ^ 2 + m + 2) := by ring
  rw [e4]
  have : (m : ℚ) * ((m : ℚ) - 1) + 2 ≠ 0 := by nlinarith
  have := hP1.ne'
  have := hfa.ne'
  field_simp
  linear_combination 2 * hq

theorem finite_sum (n : ℕ) : (a (n + 1) : ℚ) / b (n + 1) =
    1 + 16 * ∑ k ∈ Finset.range (n + 1),
      (2 : ℚ) ^ k / (((k + 1).factorial : ℚ) * ((k : ℚ) ^ 4 + 3 * (k : ℚ) ^ 2 + 4)) := by
  induction n with
  | zero =>
    have h := step 0
    have ha : (a 0 : ℚ) / b 0 = 1 := by simp [a, b]
    rw [Finset.sum_range_one]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih]
    have h := step (n + 1)
    push_cast at h ⊢
    linarith

end A082031C2Aux


namespace A082031C2Aux

open OMA.S_oeis_a082031_c2 Filter Topology

theorem mathar (n : ℕ) (hn : 2 ≤ n) :
    a n + (-(n : ℤ) - 4) * a (n - 1) + 2 * ((n : ℤ) - 1) * a (n - 2) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1, Nat.add_sub_cancel, a_eq, a_eq, a_eq]
  have h := rec m
  push_cast
  exact h

theorem a_rec (j : ℕ) : (a (j + 2) : ℚ) = ((j : ℚ) + 6) * a (j + 1) - 2 * ((j : ℚ) + 1) * a j := by
  have h := mathar (j + 2) (by omega)
  rw [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel] at h
  have hq : ((a (j + 2) + (-((j + 2 : ℕ) : ℤ) - 4) * a (j + 1) +
      2 * (((j + 2 : ℕ) : ℤ) - 1) * a j : ℤ) : ℚ) = 0 := by rw [h]; simp
  push_cast at hq
  linarith

theorem b_rec' (j : ℕ) : b (j + 2) = ((j : ℚ) + 6) * b (j + 1) - 2 * ((j : ℚ) + 1) * b j := by
  have h := b_rec (j + 2) (by omega)
  rw [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel] at h
  push_cast at h
  linarith

theorem cf_ge (m : ℕ) : ∀ k : ℕ, (k : ℚ) + 2 ≤ cf k m := by
  induction m with
  | zero => intro k; simp only [cf]; linarith
  | succ m ih =>
    intro k
    have h := ih (k + 1)
    push_cast at h
    have hpos : (0 : ℚ) < cf (k + 1) m := by
      have : (0 : ℚ) ≤ k := by positivity
      linarith
    have hle : 2 * (k : ℚ) / cf (k + 1) m ≤ 2 := by
      rw [div_le_iff₀ hpos]; nlinarith
    simp only [cf]
    linarith

theorem cf_key (m : ℕ) : ∀ j : ℕ,
    (cf (j + 2) m * a (j + 1) - 2 * ((j : ℚ) + 1) * a j) /
      (cf (j + 2) m * b (j + 1) - 2 * ((j : ℚ) + 1) * b j) = (a (j + 2 + m) : ℚ) / b (j + 2 + m) := by
  induction m with
  | zero =>
    intro j
    simp only [cf, Nat.add_zero]
    rw [a_rec, b_rec']
    push_cast
    ring_nf
  | succ m ih =>
    intro j
    have h := ih (j + 1)
    rw [show j + 1 + 2 + m = j + 2 + (m + 1) by ring] at h
    rw [← h]
    set E := cf (j + 1 + 2) m with hE
    have hEp : (0 : ℚ) < E := by
      have := cf_ge m (j + 1 + 2)
      have : (0 : ℚ) ≤ j := by positivity
      push_cast at *
      linarith
    have hc : cf (j + 2) (m + 1) = ((j : ℚ) + 2 + 4) - 2 * ((j : ℚ) + 2) / E := by
      simp only [cf, hE]; push_cast; ring_nf
    rw [hc]
    have hn : (((j : ℚ) + 2 + 4) - 2 * ((j : ℚ) + 2) / E) * a (j + 1) - 2 * ((j : ℚ) + 1) * a j =
        (E * a (j + 1 + 1) - 2 * (((j + 1 : ℕ) : ℚ) + 1) * a (j + 1)) / E := by
      rw [show j + 1 + 1 = j + 2 by ring, a_rec]
      push_cast
      field_simp
      ring
    have hd : (((j : ℚ) + 2 + 4) - 2 * ((j : ℚ) + 2) / E) * b (j + 1) - 2 * ((j : ℚ) + 1) * b j =
        (E * b (j + 1 + 1) - 2 * (((j + 1 : ℕ) : ℚ) + 1) * b (j + 1)) / E := by
      rw [show j + 1 + 1 = j + 2 by ring, b_rec']
      push_cast
      field_simp
      ring
    rw [hn, hd, div_div_div_cancel_right₀ hEp.ne']

theorem finite_cf (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) / b n = 1 / (1 - 4 / (5 - 2 / cf 2 (n - 2))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := cf_key m 0
  rw [show 0 + 2 + m = m + 2 by ring] at h
  rw [← h]
  have hE : (4 : ℚ) ≤ cf 2 m := by have := cf_ge m 2; push_cast at this; linarith
  have ha1 : (a 1 : ℚ) = 5 := by norm_num [a, Finset.sum_range_succ]
  have ha0 : (a 0 : ℚ) = 1 := by simp [a]
  have hb1 : b 1 = 1 := by simp [b]
  have hb0 : b 0 = 1 := by simp [b]
  simp only [Nat.cast_zero, zero_add, ha1, ha0, hb1, hb0]
  have h1 : cf 2 m ≠ 0 := by linarith
  have h2 : 5 * cf 2 m - 2 ≠ 0 := by linarith
  have h3 : cf 2 m - 2 ≠ 0 := by linarith
  set E := cf 2 m
  rw [show (5 : ℚ) - 2 / E = (5 * E - 2) / E by field_simp]
  rw [show (1 : ℚ) - 4 / ((5 * E - 2) / E) = (E - 2) / (5 * E - 2) by
    rw [div_div_eq_mul_div, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]; ring]
  rw [one_div_div]
  ring_nf

/-- u(n) = n! * Sum_{i ≤ n} 2^i/i!. -/
theorem u_real (n : ℕ) : (u n : ℝ) =
    (n.factorial : ℝ) * ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [u_succ, Finset.sum_range_succ]
    push_cast
    rw [ih, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem ratio_eq (n : ℕ) : ((a n : ℚ) / b n : ℝ) =
    ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i / (i.factorial : ℝ) +
      2 * (2 : ℝ) ^ n / (n.factorial : ℝ) * ((n : ℝ) / ((n : ℝ) ^ 2 - n + 2)) := by
  have hw := w_closed n
  have hw' : (2 * (w n : ℝ)) = ((n : ℝ) ^ 2 - n + 2) * (u n : ℝ) + n * 2 ^ (n + 1) := by
    exact_mod_cast hw
  rw [u_real] at hw'
  have hab : ((a n : ℤ) : ℝ) = (w n : ℝ) := by rw [a_eq]
  have hb : ((b n : ℚ) : ℝ) = (n.factorial : ℝ) * (((n : ℝ) ^ 2 - n + 2) / 2) := by
    unfold b; push_cast; ring
  push_cast
  rw [hab, hb]
  have hP : (0 : ℝ) < (n : ℝ) ^ 2 - n + 2 := by nlinarith
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hw2 : (w n : ℝ) = (((n : ℝ) ^ 2 - n + 2) * ((n.factorial : ℝ) *
      ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i / (i.factorial : ℝ)) + n * 2 ^ (n + 1)) / 2 := by
    linarith
  rw [hw2]
  generalize (∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i / (i.factorial : ℝ)) = S
  generalize hPd : (n : ℝ) ^ 2 - n + 2 = P at hP ⊢
  have := hP.ne'
  have := hf.ne'
  rw [pow_succ]
  field_simp

theorem limit : Tendsto (fun n : ℕ => ((a n : ℚ) / b n : ℝ)) atTop (𝓝 (Real.exp 2)) := by
  have hS : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (2 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (h.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun n : ℕ => 2 * (2 : ℝ) ^ n / (n.factorial : ℝ) *
      ((n : ℝ) / ((n : ℝ) ^ 2 - n + 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 2 * ((2 : ℝ) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 : ℝ)).const_mul 2
    apply squeeze_zero (fun n => ?_) (fun n => ?_) h0
    · have hP : (0 : ℝ) < (n : ℝ) ^ 2 - n + 2 := by nlinarith
      positivity
    · have hP : (0 : ℝ) < (n : ℝ) ^ 2 - n + 2 := by nlinarith
      have hq : (n : ℝ) / ((n : ℝ) ^ 2 - n + 2) ≤ 1 := by
        rw [div_le_one hP]; nlinarith
      have hx : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ n / (n.factorial : ℝ) := by positivity
      calc 2 * (2 : ℝ) ^ n / (n.factorial : ℝ) * ((n : ℝ) / ((n : ℝ) ^ 2 - n + 2))
          ≤ 2 * (2 : ℝ) ^ n / (n.factorial : ℝ) * 1 := by gcongr
        _ = 2 * ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by ring
  have := hS.add hT
  rw [add_zero] at this
  refine this.congr (fun n => ?_)
  rw [ratio_eq]

theorem limit_cf : Tendsto (fun n : ℕ => ((1 / (1 - 4 / (5 - 2 / cf 2 (n - 2))) : ℚ) : ℝ))
    atTop (𝓝 (Real.exp 2)) := by
  refine limit.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [← finite_cf n hn]
  push_cast
  rfl

theorem series :
    Summable (fun k : ℕ =>
        (2 : ℝ) ^ k / (((k + 1).factorial : ℝ) * ((k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 2 + 4))) ∧
      Real.exp 2 = 1 + 16 * ∑' k : ℕ,
        (2 : ℝ) ^ k / (((k + 1).factorial : ℝ) * ((k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 2 + 4)) := by
  set c : ℕ → ℝ := fun k =>
    (2 : ℝ) ^ k / (((k + 1).factorial : ℝ) * ((k : ℝ) ^ 4 + 3 * (k : ℝ) ^ 2 + 4)) with hc
  have hnn : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  have hP : Tendsto (fun n : ℕ => 1 + 16 * ∑ k ∈ Finset.range (n + 1), c k) atTop
      (𝓝 (Real.exp 2)) := by
    refine (limit.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    have hr : (((a (n + 1) : ℚ) / b (n + 1) : ℚ) : ℝ) = ((1 + 16 * ∑ k ∈ Finset.range (n + 1),
        (2 : ℚ) ^ k / (((k + 1).factorial : ℚ) * ((k : ℚ) ^ 4 + 3 * (k : ℚ) ^ 2 + 4)) : ℚ) : ℝ) := by
      rw [finite_sum n]
    simp only [Function.comp, hc]
    push_cast at hr ⊢
    exact hr
  have hP2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), c k) atTop
      (𝓝 ((Real.exp 2 - 1) / 16)) := by
    have := (hP.sub_const 1).div_const 16
    refine this.congr (fun n => ?_)
    ring
  have hs : HasSum c ((Real.exp 2 - 1) / 16) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    exact (tendsto_add_atTop_iff_nat 1).mp hP2
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  ring

theorem bala_sum (n : ℕ) : (a n : ℚ) = (1 / 2) * ∑ k ∈ Finset.range (n + 1),
    ((k + 2).factorial : ℚ) * (n.choose k : ℚ) * 2 ^ (n - k) := by
  unfold a
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : ((k + 2).factorial : ℚ) = (k.factorial : ℚ) * ((k + 2).choose 2 : ℕ) * 2 := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ k + 2 by omega)
    rw [Nat.add_sub_cancel] at this
    have hq : (((k + 2).choose 2 : ℕ) : ℚ) * (2 : ℕ).factorial * (k.factorial : ℚ) =
        ((k + 2).factorial : ℚ) := by exact_mod_cast this
    rw [← hq]; simp; ring
  rw [h]
  ring

end A082031C2Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a082031_c2.main := by
  refine ⟨A082031C2Aux.mathar, A082031C2Aux.egf, A082031C2Aux.bala_sum, ?_,
    ⟨A082031C2Aux.b_rec, by simp [OMA.S_oeis_a082031_c2.b],
      by simp [OMA.S_oeis_a082031_c2.b]⟩, A082031C2Aux.finite_cf,
    ⟨A082031C2Aux.limit, A082031C2Aux.limit_cf⟩, A082031C2Aux.finite_sum,
    A082031C2Aux.series⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact A082031C2Aux.first_order m

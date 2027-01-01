import OMAStatements.S_oeis_a256625_c2
import Mathlib

namespace K3B

open OMA.S_oeis_a256625_c2

theorem s_mono : ∀ k, Monotone (s k)
  | 0 => fun i j h => by simp only [s]; omega
  | k + 1 => fun i j h => by
    simp only [s]
    apply s_mono k
    have := Nat.div_le_div_right (c := s k (k + 1) - 1) h
    omega

theorem s_le_succ (k i : ℕ) : s k i ≤ s (k + 1) i := by
  rw [s]; apply s_mono k; exact Nat.le_add_right _ _

theorem s_pos : ∀ k i, 1 ≤ s k i
  | 0, i => by simp [s]
  | k + 1, i => by rw [s]; exact s_pos k _

theorem s_one (i : ℕ) : 3 * i ≤ s 1 i := by
  simp only [s]; omega

theorem lucky_ge (n : ℕ) : 3 * n ≤ lucky n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : ∀ k, s 1 n ≤ s (k + 1) n := by
      intro k; induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (s_le_succ _ _)
    have h := this (n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact (s_one n).trans h

theorem a_pos (n : ℕ) : 0 < a n := Finset.prod_pos fun i _ => s_pos i i

theorem fact_lt_primorial (n : ℕ) (hn : 1 < n) : n.factorial < primorialA n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · rw [Nat.factorial_succ, primorialA, Finset.prod_range_succ]
      have h1 := ih h
      have h2 : n + 1 ≤ Nat.nth Nat.Prime n := by
        have := Nat.add_two_le_nth_prime n
        omega
      unfold primorialA at h1
      calc (n + 1) * n.factorial < (n + 1) * ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
            Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ ≤ (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) * Nat.nth Nat.Prime n := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ h2
    · interval_cases n
      · omega
      · simp [primorialA, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
          Nat.factorial]

theorem pow_succ_le (n : ℕ) (hn : 0 < n) :
    ((n : ℝ) + 1) ^ n ≤ (n : ℝ) ^ n * Real.exp 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) + 1 ≤ n * Real.exp (1 / n) := by
    have := Real.add_one_le_exp (1 / (n : ℝ))
    calc (n : ℝ) + 1 = n * (1 / n + 1) := by rw [mul_add, mul_one_div_cancel hn'.ne', mul_one, add_comm]
      _ ≤ n * Real.exp (1 / n) := by gcongr
  calc ((n : ℝ) + 1) ^ n ≤ (n * Real.exp (1 / n)) ^ n := by gcongr
    _ = (n : ℝ) ^ n * Real.exp 1 := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hn'.ne']

theorem step (n : ℕ) (hn : 20 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (a (n + 1) : ℝ) ≤ (24 / 25) * ((n : ℝ) ^ n / (a n : ℝ)) := by
  have hA : (0 : ℝ) < a n := by exact_mod_cast a_pos n
  have hL : (3 * n : ℝ) ≤ lucky n := by exact_mod_cast lucky_ge n
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (a (n + 1) : ℝ) = a n * lucky n := by
    simp [a, Finset.prod_range_succ]
  have he := Real.exp_one_lt_d9
  have hp := pow_succ_le n (by omega)
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hLp : (0 : ℝ) < lucky n := by exact_mod_cast s_pos n n
  rw [ha, div_le_iff₀ (mul_pos hA hLp)]
  push_cast
  have key : ((n : ℝ) + 1) ^ (n + 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) ^ n * Real.exp 1) := by
    rw [pow_succ, mul_comm]; gcongr
  have h3 : ((n : ℝ) + 1) * Real.exp 1 ≤ (24 / 25) * (3 * n) := by nlinarith
  calc ((n : ℝ) + 1) ^ (n + 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) ^ n * Real.exp 1) := key
    _ = (n : ℝ) ^ n * (((n : ℝ) + 1) * Real.exp 1) := by ring
    _ ≤ (n : ℝ) ^ n * ((24 / 25) * (3 * n)) := by gcongr
    _ ≤ (n : ℝ) ^ n * ((24 / 25) * lucky n) := by gcongr
    _ = 24 / 25 * ((n : ℝ) ^ n / a n) * (a n * lucky n) := by field_simp

end K3B

open OMA.S_oeis_a256625_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256625_c2.main := by
  refine ⟨K3B.fact_lt_primorial, ?_⟩
  rw [Asymptotics.isLittleO_iff_tendsto']
  swap
  · exact Filter.Eventually.of_forall fun n h => absurd h (by exact_mod_cast (K3B.a_pos n).ne')
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ n / (a n : ℝ) with hr
  have hgeo : ∀ k, r (k + 20) ≤ (24 / 25) ^ k * r 20 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := K3B.step (k + 20) (by omega)
      simp only [hr] at ih ⊢
      rw [show k + 1 + 20 = k + 20 + 1 by omega, pow_succ]
      calc _ ≤ (24 / 25) * (((k + 20 : ℕ) : ℝ) ^ (k + 20) / (a (k + 20) : ℝ)) := this
        _ ≤ (24 / 25) * ((24 / 25) ^ k * ((20 : ℕ) ^ 20 / (a 20 : ℝ))) := by gcongr
        _ = _ := by ring
  show Filter.Tendsto r Filter.atTop (nhds 0)
  rw [← Filter.tendsto_add_atTop_iff_nat 20]
  have hlim : Filter.Tendsto (fun k : ℕ => (24 / 25 : ℝ) ^ k * r 20) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25)
      (by norm_num)).mul_const (r 20)
  refine squeeze_zero (fun k => ?_) hgeo hlim
  simp only [hr]
  have := K3B.a_pos (k + 20)
  positivity

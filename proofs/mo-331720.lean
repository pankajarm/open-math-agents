import OMAStatements.S_mo_331720
import Mathlib
-- Credit: @pankajarm

open ArithmeticFunction

lemma x206w4_sum_eq (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) =
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  rfl

lemma x206w4_term (N p : ℕ) (hN : 1 ≤ N) (hp : p ∈ Nat.primesLE N) :
    (p.log N : ℝ) * Real.log p - Real.log p ≤
      if p * p ≤ N then Real.log N else 0 := by
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
  split_ifs with h
  · have hk : (p.log N : ℝ) * Real.log p ≤ Real.log N := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by have := hpp.pos; positivity)
      exact_mod_cast Nat.pow_log_le_self p (by omega)
    linarith
  · push Not at h
    have hk : p.log N < 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [pow_two]; exact h)
    have hk' : (p.log N : ℝ) ≤ 1 := by exact_mod_cast (by omega : p.log N ≤ 1)
    nlinarith

lemma x206w4_card (N : ℕ) :
    (((Nat.primesLE N).filter (fun p => p * p ≤ N)).card : ℝ) ≤ Real.sqrt N := by
  have hsub : (Nat.primesLE N).filter (fun p => p * p ≤ N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primesLE hp.1).one_le, Nat.le_sqrt.2 hp.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have h3 : (((Nat.primesLE N).filter (fun p => p * p ≤ N)).card : ℝ) ≤ (Nat.sqrt N : ℕ) := by
    exact_mod_cast (by omega : ((Nat.primesLE N).filter (fun p => p * p ≤ N)).card ≤ Nat.sqrt N)
  linarith

lemma x206w4_part2 (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  rw [x206w4_sum_eq, Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sub_distrib]
  calc (∑ p ∈ Nat.primesLE N, ((p.log N : ℝ) * Real.log p - Real.log p))
      ≤ ∑ p ∈ Nat.primesLE N, (if p * p ≤ N then Real.log N else 0) :=
        Finset.sum_le_sum fun p hp => x206w4_term N p hN hp
    _ = (((Nat.primesLE N).filter (fun p => p * p ≤ N)).card : ℝ) * Real.log N := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt N * Real.log N := by
        apply mul_le_mul_of_nonneg_right (x206w4_card N)
        exact Real.log_nonneg (by exact_mod_cast hN)

lemma x206w4_part1 (N : ℕ) (t : ℝ) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
  have hn1 : 0 < n := by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1]
  have hre : (-(2 * t : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_331720.main := by
  refine ⟨x206w4_part1, x206w4_part2, fun N t hN => ?_⟩
  exact (x206w4_part1 N t).trans (x206w4_part2 N hN)

import OMAStatements.S_oeis_a093454_c2

/-!
Proof outline. For n >= 14 the power 2^(n/2) divides n! (it divides (2*(n/2))!) and exceeds
n*(n+1)/2, the largest member of the n-th block. A power of 2 that divides the least common
multiple of a finite set of positive integers divides one of them, so it cannot divide the
least common multiple of the block. Hence every n in the set is below 14.
-/

namespace OMA.P_oeis_a093454_c2

open OMA.S_oeis_a093454_c2

theorem two_pow_dvd_fact (k : ℕ) : 2 ^ k ∣ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h : 2 ^ k * 2 ∣ (2 * k).factorial * (2 * k + 1 + 1) :=
      mul_dvd_mul ih ⟨k + 1, by ring⟩
    have e2 : (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial)
        = (2 * k).factorial * (2 * k + 1 + 1) * (2 * k + 1) := by ring
    rw [e2]
    exact Dvd.dvd.mul_right h _

theorem bound_k (k : ℕ) (hk : 7 ≤ k) : (2 * k + 1) * (2 * k + 2) < 2 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

theorem bound (n : ℕ) (hn : 14 ≤ n) : n * (n + 1) / 2 < 2 ^ (n / 2) := by
  have hk := bound_k (n / 2) (by omega)
  have h1 : n ≤ 2 * (n / 2) + 1 := by omega
  have h2 : n * (n + 1) ≤ (2 * (n / 2) + 1) * (2 * (n / 2) + 2) :=
    Nat.mul_le_mul h1 (by omega)
  generalize 2 ^ (n / 2) = P at hk ⊢
  generalize n * (n + 1) = Q at h2 ⊢
  omega

theorem pow_dvd_lcm (S : Finset ℕ) (e : ℕ) (hS : ∀ x ∈ S, 0 < x) (he : 0 < e)
    (h : 2 ^ e ∣ S.lcm id) : ∃ x ∈ S, 2 ^ e ∣ x := by
  induction S using Finset.induction_on with
  | empty =>
    simp at h
    omega
  | insert a S ha ih =>
    rw [Finset.lcm_insert] at h
    have ha0 : a ≠ 0 := by
      have := hS a (Finset.mem_insert_self a S)
      omega
    have hS' : ∀ x ∈ S, 0 < x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hl0 : S.lcm id ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      simp at h0
      have := hS' 0 h0
      omega
    have hlcm : (Nat.lcm a (S.lcm id)) ≠ 0 := Nat.lcm_ne_zero ha0 hl0
    have h' : 2 ^ e ∣ Nat.lcm a (S.lcm id) := h
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hlcm, Nat.factorization_lcm ha0 hl0] at h'
    rcases le_sup_iff.mp (by simpa using h') with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a S,
        (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · obtain ⟨x, hx, hd⟩ := ih hS' ((Nat.prime_two.pow_dvd_iff_le_factorization hl0).mpr h2)
      exact ⟨x, Finset.mem_insert_of_mem hx, hd⟩

theorem small (n : ℕ) (h : Nat.factorial n ∣ blockLcm n) : n < 14 := by
  by_contra hge
  have hn : 14 ≤ n := by omega
  have h1 : 2 ^ (n / 2) ∣ n.factorial :=
    dvd_trans (two_pow_dvd_fact (n / 2)) (Nat.factorial_dvd_factorial (by omega))
  have h2 : 2 ^ (n / 2) ∣ (block n).lcm id := dvd_trans h1 h
  have hpos : ∀ x ∈ block n, 0 < x := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    omega
  obtain ⟨x, hx, hd⟩ := pow_dvd_lcm (block n) (n / 2) hpos (by omega) h2
  have hx1 := hpos x hx
  have hx2 := (Finset.mem_Icc.mp hx).2
  have hle := Nat.le_of_dvd hx1 hd
  have hb := bound n hn
  omega

theorem main' :
    {n : ℕ | 1 ≤ n ∧ Nat.factorial n ∣ blockLcm n}.Finite := by
  apply Set.Finite.subset (Set.finite_Iio 14)
  intro n hn
  exact small n hn.2

end OMA.P_oeis_a093454_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a093454_c2.main := OMA.P_oeis_a093454_c2.main'

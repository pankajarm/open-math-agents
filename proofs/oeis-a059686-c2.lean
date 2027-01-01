import OMAStatements.S_oeis_a059686_c2
import Mathlib

namespace WG59686
open OMA.S_oeis_a059686_c2

lemma half {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : (p-1)/2 = (q-1)/2) : p = q := by
  have := hp.two_le
  have := hq.two_le
  rcases hp.eq_two_or_odd with e | e <;> rcases hq.eq_two_or_odd with e' | e' <;> omega

lemma bound {n k : ℕ} (hn : 1 ≤ n) (h : HasChoice n k) : k ≤ n + 1 := by
  obtain ⟨f, h1, h2⟩ := h
  have : (Finset.Icc 1 k).card ≤ (Finset.range ((n+k+1)/2)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (f i - 1)/2) ?_ ?_
    · intro i hi
      have hi := Finset.mem_coe.1 hi
      have a := (h1 i hi).1.two_le
      have b := Nat.le_of_dvd (by omega) (h1 i hi).2
      have c := Finset.mem_Icc.1 hi
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro i hi j hj hij
      exact h2 hi hj (half (h1 i (Finset.mem_coe.1 hi)).1 (h1 j (Finset.mem_coe.1 hj)).1 hij)
  simp only [Nat.card_Icc, Finset.card_range] at this
  omega

lemma great {n : ℕ} (hn : 1 ≤ n) : IsGreatest {k | HasChoice n k} (a n) := by
  have hb : BddAbove {k | HasChoice n k} := ⟨n+1, fun k hk => bound hn hk⟩
  have h0 : ({k | HasChoice n k} : Set ℕ).Nonempty := ⟨0, fun _ => 2, by simp, by simp⟩
  exact ⟨Nat.sSup_mem h0 hb, fun k hk => le_csSup hb hk⟩

lemma big (N k : ℕ) (hN : 2 ≤ N) (h : (k-1) ^ Nat.primeCounting (k-1) < N) :
    ∃ p, p.Prime ∧ p ∣ N ∧ k ≤ p ^ N.factorization p := by
  by_contra hc
  push Not at hc
  have hk : ∀ p ∈ N.primeFactors, p ^ N.factorization p ≤ k - 1 := by
    intro p hp
    have := hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hm := Nat.minFac_prime (show N ≠ 1 by omega)
  have h1 : 1 ≤ k - 1 := le_trans (Nat.one_le_pow _ _ hm.pos)
    (hk N.minFac (Nat.mem_primeFactors.2 ⟨hm, N.minFac_dvd, by omega⟩))
  have h2 : N ≤ (k-1) ^ N.primeFactors.card := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (show N ≠ 0 by omega)]
    rw [Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_le_pow_card _ _ _ hk
  have h3 : N.primeFactors.card ≤ Nat.primeCounting (k-1) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun p hp => ?_
    have pp := Nat.prime_of_mem_primeFactors hp
    have := hk p hp
    have hv : 1 ≤ N.factorization p := (pp.dvd_iff_one_le_factorization (by omega)).1 (Nat.dvd_of_mem_primeFactors hp)
    have := Nat.le_self_pow (show N.factorization p ≠ 0 by omega) p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, pp⟩
  have := Nat.pow_le_pow_right h1 h3
  omega

lemma short {n k : ℕ} (hn : 1 ≤ n) (h : (k-1) ^ Nat.primeCounting (k-1) ≤ n) : HasChoice n k := by
  have H : ∀ i, ∃ p, 1 ≤ i → p.Prime ∧ p ∣ n + i ∧ k ≤ p ^ (n+i).factorization p := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨p, hp⟩ := big (n+i) k (by omega) (by omega)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using H
  have key : ∀ i j, 1 ≤ i → i < j → j ≤ k → f i ≠ f j := by
    intro i j h1 h2 h3 e
    obtain ⟨-, -, a3⟩ := hf i h1
    obtain ⟨-, -, b3⟩ := hf j (by omega)
    rw [← e] at b3
    have d1 := Nat.ordProj_dvd (n+i) (f i)
    have d2 := Nat.ordProj_dvd (n+j) (f i)
    have : ∃ q, k ≤ q ∧ q ∣ n + i ∧ q ∣ n + j := by
      rcases le_total ((n+i).factorization (f i)) ((n+j).factorization (f i)) with h | h
      · exact ⟨_, a3, d1, (pow_dvd_pow _ h).trans d2⟩
      · exact ⟨_, b3, (pow_dvd_pow _ h).trans d1, d2⟩
    obtain ⟨q, q1, q2, q3⟩ := this
    have := Nat.dvd_sub q3 q2
    have := Nat.le_of_dvd (by omega) this
    omega
  refine ⟨f, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · have := hf i (Finset.mem_Icc.1 hi).1
    exact ⟨this.1, this.2.1⟩
  · have hi := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (key i j hi.1 h hj.2)
    · exact h
    · exact absurd e.symm (key j i hj.1 h hi.2)

lemma c2 (n k : ℕ) (hn : 1 ≤ n) (h : (k-1) ^ Nat.primeCounting (k-1) ≤ n) : k ≤ a n :=
  (great hn).2 (short hn h)

lemma up {n m : ℕ} (hn : 1 ≤ n) (h : ¬ HasChoice n (m+1)) : a n ≤ m := by
  by_contra hc
  obtain ⟨f, h1, h2⟩ := (great hn).1
  apply h
  have hs : Finset.Icc 1 (m+1) ⊆ Finset.Icc 1 (a n) := Finset.Icc_subset_Icc le_rfl (by omega)
  exact ⟨f, fun i hi => h1 i (hs hi), h2.mono (Finset.coe_subset.2 hs)⟩

lemma ex4 : HasChoice 3 4 := by
  refine ⟨fun i => if i = 1 then 2 else if i = 2 then 5 else if i = 3 then 3 else 7, ?_, ?_⟩
  · intro i hi
    fin_cases hi <;> norm_num
  · intro i hi j hj e
    have hi := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    simp only at e
    split_ifs at e <;> omega

lemma ex1 : HasChoice 1 2 := by
  refine ⟨fun i => if i = 1 then 2 else 3, ?_, ?_⟩
  · intro i hi
    fin_cases hi <;> norm_num
  · intro i hi j hj e
    have hi := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    simp only at e
    split_ifs at e <;> omega

lemma ex2 : HasChoice 2 3 := by
  refine ⟨fun i => if i = 1 then 3 else if i = 2 then 2 else 5, ?_, ?_⟩
  · intro i hi
    fin_cases hi <;> norm_num
  · intro i hi j hj e
    have hi := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    simp only at e
    split_ifs at e <;> omega

lemma ex44 : HasChoice 4 4 := by
  refine ⟨fun i => if i = 1 then 5 else if i = 2 then 3 else if i = 3 then 7 else 2, ?_, ?_⟩
  · intro i hi
    fin_cases hi <;> norm_num
  · intro i hi j hj e
    have hi := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    simp only at e
    split_ifs at e <;> omega

lemma no45 : ¬ HasChoice 4 5 := by
  rintro ⟨f, h1, h2⟩
  have h6 := h1 2 (by simp)
  have h8 := h1 4 (by simp)
  have h9 := h1 5 (by simp)
  have e8 : f 4 = 2 := (Nat.prime_dvd_prime_iff_eq h8.1 Nat.prime_two).1
    (h8.1.dvd_of_dvd_pow (show f 4 ∣ 2 ^ 3 from h8.2))
  have e9 : f 5 = 3 := (Nat.prime_dvd_prime_iff_eq h9.1 Nat.prime_three).1
    (h9.1.dvd_of_dvd_pow (show f 5 ∣ 3 ^ 2 from h9.2))
  have e6 : f 2 = 2 ∨ f 2 = 3 := by
    rcases (h6.1.dvd_mul (m := 2) (n := 3)).1 h6.2 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq h6.1 Nat.prime_two).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq h6.1 Nat.prime_three).1 h)
  rcases e6 with e | e
  · have := h2 (by simp) (by simp) (e.trans e8.symm); omega
  · have := h2 (by simp) (by simp) (e.trans e9.symm); omega

end WG59686

theorem OMA.solution : type_of% @OMA.S_oeis_a059686_c2.main := by
  refine ⟨fun n hn => ⟨WG59686.great hn, WG59686.bound hn (WG59686.great hn).1⟩, fun n k hn _ h => WG59686.c2 n k hn h,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine Filter.tendsto_atTop.2 fun k => ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((k-1) ^ Nat.primeCounting (k-1)))] with n hn
    exact WG59686.c2 n k (le_of_max_le_left hn) (le_of_max_le_right hn)
  · exact le_antisymm (WG59686.bound le_rfl (WG59686.great le_rfl).1) ((WG59686.great le_rfl).2 WG59686.ex1)
  · exact le_antisymm (WG59686.bound (by norm_num) (WG59686.great (by norm_num)).1) ((WG59686.great (by norm_num)).2 WG59686.ex2)
  · exact le_antisymm (WG59686.bound (by norm_num) (WG59686.great (by norm_num)).1) ((WG59686.great (by norm_num)).2 WG59686.ex4)
  · exact le_antisymm (WG59686.up (by norm_num) WG59686.no45) ((WG59686.great (by norm_num)).2 WG59686.ex44)

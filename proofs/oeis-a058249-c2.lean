import OMAStatements.S_oeis_a058249_c2
import Mathlib

namespace A58249
open OMA.S_oeis_a058249_c2

lemma val {n p q : ℕ} (hp : IsLeast {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} p)
    (hq : IsGreatest {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} q) : a n = p - q := by
  rw [a, hp.csInf_eq, hq.csSup_eq]

lemma ex (n : ℕ) (hn : 1 ≤ n) : ∃ p q : ℕ, IsLeast {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} p ∧
      IsGreatest {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} q ∧ a n = p - q := by
  have h1 : {p : ℕ | p.Prime ∧ 2 ^ n ≤ p}.Nonempty := by
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (2 ^ n)
    exact ⟨p, hp, h⟩
  have h2 : {q : ℕ | q.Prime ∧ q ≤ 2 ^ n}.Nonempty :=
    ⟨2, Nat.prime_two, by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hn⟩
  have h3 : BddAbove {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} := ⟨2 ^ n, fun q hq => hq.2⟩
  have hp : IsLeast {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} (sInf _) := ⟨Nat.sInf_mem h1, fun q hq => Nat.sInf_le hq⟩
  have hq : IsGreatest {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} (sSup _) :=
    ⟨Nat.sSup_mem h2 h3, fun q hq => le_csSup h3 hq⟩
  exact ⟨_, _, hp, hq, val hp hq⟩

lemma v1 : a 1 = 0 :=
  val (p := 2) (q := 2) ⟨⟨by norm_num, by norm_num⟩, fun _ h => h.2⟩
    ⟨⟨by norm_num, by norm_num⟩, fun _ h => h.2⟩

lemma v2 : a 2 = 2 := by
  refine val (p := 5) (q := 3) ⟨⟨by norm_num, by norm_num⟩, ?_⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  · rintro r ⟨hr, h⟩
    by_contra hc
    push Not at hc
    interval_cases r <;> (revert hr; norm_num)
  · rintro r ⟨hr, h⟩
    by_contra hc
    push Not at hc
    interval_cases r <;> (revert hr; norm_num)

lemma v3 : a 3 = 4 := by
  refine val (p := 11) (q := 7) ⟨⟨by norm_num, by norm_num⟩, ?_⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  · rintro r ⟨hr, h⟩
    by_contra hc
    push Not at hc
    interval_cases r <;> (revert hr; norm_num)
  · rintro r ⟨hr, h⟩
    by_contra hc
    push Not at hc
    interval_cases r <;> (revert hr; norm_num)

lemma v9 : a 9 = 12 := by
  refine val (p := 521) (q := 509) ⟨⟨by norm_num, by norm_num⟩, ?_⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  · rintro r ⟨hr, h⟩
    by_contra hc
    push Not at hc
    interval_cases r <;> (revert hr; norm_num)
  · rintro r ⟨hr, h⟩
    by_contra hc
    push Not at hc
    interval_cases r <;> (revert hr; norm_num)

lemma free (K N : ℕ) : ∃ n, N < n ∧ 1 ≤ n ∧ ∀ r : ℕ, r.Prime → 2 ^ n ≤ r + K → r ≤ 2 ^ n + K → False := by
  set n₀ := N + K + 2 with hn₀
  have h0 : K + 2 < 2 ^ n₀ := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := n₀))
  set M := ∏ i ∈ Finset.range (2 * K + 1), Nat.totient (2 ^ n₀ - K + i) with hM
  have hMpos : 0 < M := Finset.prod_pos fun i _ => Nat.totient_pos.mpr (by omega)
  refine ⟨n₀ + M, by omega, by omega, ?_⟩
  intro r hr h1 h2
  have hlt : 2 ^ n₀ < 2 ^ (n₀ + M) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨i, hi⟩ : ∃ i, r + K = 2 ^ (n₀ + M) + i := ⟨r + K - 2 ^ (n₀ + M), by omega⟩
  have hiK : i ∈ Finset.range (2 * K + 1) := by rw [Finset.mem_range]; omega
  have hev1 : 2 ∣ 2 ^ n₀ := dvd_pow_self 2 (by omega)
  have hev2 : 2 ∣ 2 ^ (n₀ + M) := dvd_pow_self 2 (by omega)
  set x := 2 ^ n₀ - K + i with hx
  rcases Nat.even_or_odd x with he | ho
  · have : 2 ∣ r := by have := he.two_dvd; omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp this
    omega
  · have hc : Nat.Coprime 2 x := (Nat.coprime_two_left).mpr ho
    obtain ⟨c, hc'⟩ : Nat.totient x ∣ M := Finset.dvd_prod_of_mem (fun i => Nat.totient (2 ^ n₀ - K + i)) hiK
    have h3 : 2 ^ M ≡ 1 [MOD x] := by
      rw [hc', pow_mul]
      simpa using (Nat.ModEq.pow_totient hc).pow c
    have h4 : 2 ^ n₀ ≡ 2 ^ (n₀ + M) [MOD x] := by
      have h6 := (h3.mul_left (2 ^ n₀)).symm
      rwa [mul_one, ← pow_add] at h6
    have h5 : x ∣ 2 ^ (n₀ + M) - 2 ^ n₀ := (Nat.modEq_iff_dvd' hlt.le).mp h4
    have h6 : x ∣ r := by
      have : r = (2 ^ (n₀ + M) - 2 ^ n₀) + x := by omega
      rw [this]
      exact h5.add (dvd_refl x)
    rcases (Nat.dvd_prime hr).mp h6 with h | h <;> omega

lemma unb (K : ℕ) : {n : ℕ | K < a n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hN, hn, hf⟩ := free K N
  obtain ⟨p, q, hp, hq, e⟩ := ex n hn
  refine ⟨n, ?_, hN⟩
  show K < a n
  have h1 := hf p hp.1.1 (by have := hp.1.2; omega)
  have h2 := hf q hq.1.1
  have h3 := hq.1.2
  have h4 := hp.1.2
  rw [e]
  by_contra hc
  exact h1 (by omega)

lemma four (n : ℕ) (hn : 3 ≤ n) : Even (a n) ∧ 4 ≤ a n := by
  obtain ⟨p, q, hp, hq, e⟩ := ex n (by omega)
  have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h3 : ¬ 3 ∣ 2 ^ n := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hq7 : 7 ≤ q := hq.2 ⟨by norm_num, by omega⟩
  have hp1 := hp.1.2
  have hq1 := hq.1.2
  have hpo := hp.1.1.eq_two_or_odd.resolve_left (by omega)
  have hqo := hq.1.1.eq_two_or_odd.resolve_left (by omega)
  have p3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1.1).mp h; omega
  have q3 : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1.1).mp h; omega
  rw [e, Nat.even_iff]
  refine ⟨by omega, ?_⟩
  by_contra hc
  have h5 : p = 2 ^ n + 1 := by omega
  have h6 : q + 1 = 2 ^ n := by omega
  rw [Nat.dvd_iff_mod_eq_zero] at h3 p3 q3
  rcases (show 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 by omega) with h7 | h7
  · exact q3 (by omega)
  · exact p3 (by omega)

lemma upper (n : ℕ) (hn : 2 ≤ n) : a n < 3 * 2 ^ (n - 1) := by
  obtain ⟨p, q, hp, hq, e⟩ := ex n (by omega)
  have h : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (by positivity)
  obtain ⟨s, hs, h3, h4⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1)) (by positivity)
  have h5 : p ≤ r := hp.2 ⟨hr, h1.le⟩
  have h6 : s ≤ q := hq.2 ⟨hs, by omega⟩
  omega

end A58249

theorem OMA.solution : type_of% @OMA.S_oeis_a058249_c2.main :=
  ⟨A58249.ex, ⟨A58249.v1, A58249.v2, A58249.v3, A58249.v9⟩, A58249.unb, A58249.four, A58249.upper⟩

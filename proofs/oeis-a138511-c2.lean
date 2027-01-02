import OMAStatements.S_oeis_a138511_c2
import Mathlib

/-!
# Proof of `oeis-a138511-c2` (Minimal-base characterization and Karttunen's Sieve-of-Eratosthenes theorem)

- Part 1 (`part1`): Word-for-word parent equivalence `inSeq m ↔ ∃ p q, ... ∧ sInf (S p q) = q + 1`,
  preserved from the parent proofs of `oeis-a138511` by `@ivillar` (PR 62466), `@derekross`
  (PR 129313), and `@vavo` (PR 208107).
- Part 2 (`part2`): Exact rough-number decomposition for every `r ≥ 1`, yielding
  `A250474 r = A054272 r + 2`, `A083221 r (A250474 r) = (nthPrime r) ^ 3`, and the row-wise
  separation of `A138511` and `A251728` semiprimes across column `A250474 r`.
- Part 3 (`part3`): Unconditional unboundedness of `A250474` via Bertrand's postulate, and
  monotonicity of `A054272` from either Legendre's conjecture or Brocard's conjecture.
- Part 4 (`part4`): Karttunen's conditional Sieve-array theorem characterizing `A138511`
  (`r < A251719 c`) and `A251728` (`A251719 c ≤ r`) both cell-wise and globally.

Credit: `@pankajarm`; extending `@ishaanko` (PR 61793), `@ivillar` (PR 62466), `@derekross`
(PR 129313), and `@vavo` (PR 208107).
-/

namespace A138511C2

open OMA.S_oeis_a138511_c2

private lemma part1 : ∀ m : ℕ, inSeq m ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧ sInf (S p q) = q + 1 := by
  intro m
  constructor
  · rintro ⟨p, q, hp, hq, -, rfl, hs⟩
    have hp2 := hp.two_le
    refine ⟨p, q, hp, hq, by nlinarith, rfl,
      IsLeast.csInf_eq ⟨⟨0, by rw [pow_zero]; omega, by simp⟩, ?_⟩⟩
    rintro r ⟨k, ha, hb⟩
    cases k with
    | zero => rwa [pow_one] at hb
    | succ k =>
      have hr := (Nat.le_self_pow k.succ_ne_zero r).trans ha
      nlinarith [Nat.mul_le_mul ha hr, pow_succ r (k + 1)]
  · rintro ⟨p, q, hp, hq, hl, rfl, h⟩
    refine ⟨p, q, hp, hq, hl.le, rfl, ?_⟩
    by_contra! hle
    have hp2 := hp.two_le
    have hn : q ≠ p ^ 2 := fun e => by
      have := hq.eq_one_or_self_of_dvd p (e ▸ dvd_pow_self p two_ne_zero)
      omega
    have hm : p ∈ S p q := ⟨1, by simp, by simpa using hle.lt_of_ne hn⟩
    have := Nat.sInf_le hm
    omega

private lemma nthPrime_prime (r : ℕ) : (nthPrime r).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (r - 1)

private lemma nthPrime_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    nthPrime i < nthPrime j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma nthPrime_count (p : ℕ) (hp : p.Prime) :
    nthPrime (Nat.count Nat.Prime p + 1) = p := by
  unfold nthPrime
  simpa using Nat.nth_count hp

private lemma nthPrime_one : nthPrime 1 = 2 := by
  simp [nthPrime, Nat.nth_prime_zero_eq_two]

private lemma nthPrime_two : nthPrime 2 = 3 := by
  simp [nthPrime, Nat.nth_prime_one_eq_three]

private lemma nthPrime_succ_le_of_lt {r q : ℕ} (hr : 1 ≤ r) (hq : q.Prime)
    (hlt : nthPrime r < q) : nthPrime (r + 1) ≤ q := by
  have hcount : r - 1 < Nat.count Nat.Prime q := by
    by_contra! hle
    have h1 : nthPrime (Nat.count Nat.Prime q + 1) ≤ nthPrime r := by
      unfold nthPrime
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    rw [nthPrime_count q hq] at h1
    omega
  have h2 : Nat.nth Nat.Prime r ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  rw [Nat.nth_count hq] at h2
  simpa [nthPrime] using h2

private lemma minFac_mul_eq_iff {p k : ℕ} (hp : p.Prime) :
    (2 ≤ p * k ∧ (p * k).minFac = p) ↔
      (1 ≤ k ∧ ∀ q ≤ k, q.Prime → q ∣ k → p ≤ q) := by
  have hp2 := hp.two_le
  constructor
  · rintro ⟨h2, hmin⟩
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h2
      · exact hk
    refine ⟨hk1, fun q _ hq hqk => ?_⟩
    have hd : q ∣ p * k := dvd_mul_of_dvd_right hqk p
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hq.two_le hd
  · rintro ⟨hk1, hrough⟩
    have h2 : 2 ≤ p * k := by nlinarith
    refine ⟨h2, le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_mul_right p k)) ?_⟩
    set q := (p * k).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ p * k := Nat.minFac_dvd (p * k)
    rcases hq.dvd_mul.mp hqdvd with hqp | hqk
    · exact le_of_eq ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one).symm
    · exact hrough q (Nat.le_of_dvd (by omega) hqk) hq hqk

private lemma rough_finset_eq {p : ℕ} (hp : p.Prime) :
    (Finset.Icc 1 (p ^ 2)).filter (fun k => ∀ q ≤ k, q.Prime → q ∣ k → p ≤ q) =
      insert 1 (insert (p ^ 2) ((Finset.Icc p (p ^ 2)).filter Nat.Prime)) := by
  have hp2 := hp.two_le
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hk1, hkp2⟩, hrough⟩
    by_cases h1 : k = 1
    · exact Or.inl h1
    · by_cases hkp : k.Prime
      · exact Or.inr (Or.inr ⟨⟨hrough k le_rfl hkp dvd_rfl, hkp2⟩, hkp⟩)
      · right; left
        have hk2 : 2 ≤ k := by omega
        set q₁ := k.minFac
        have hq₁p : q₁.Prime := Nat.minFac_prime (by omega)
        have hq₁d : q₁ ∣ k := Nat.minFac_dvd k
        have hpq₁ : p ≤ q₁ := hrough q₁ (Nat.le_of_dvd (by omega) hq₁d) hq₁p hq₁d
        set k' := k / q₁
        have hkk' : q₁ * k' = k := Nat.mul_div_cancel' hq₁d
        have hk'2 : 2 ≤ k' := by
          rcases lt_trichotomy k' 1 with h0 | h1' | hgt
          · have hk'0 : k' = 0 := Nat.lt_one_iff.mp h0
            rw [hk'0, mul_zero] at hkk'
            omega
          · rw [h1', mul_one] at hkk'
            exact absurd (hkk' ▸ hq₁p) hkp
          · omega
        set q₂ := k'.minFac
        have hq₂p : q₂.Prime := Nat.minFac_prime (by omega)
        have hq₂d : q₂ ∣ k' := Nat.minFac_dvd k'
        have hq₂dk : q₂ ∣ k := hkk' ▸ dvd_mul_of_dvd_right hq₂d q₁
        have hpq₂ : p ≤ q₂ := hrough q₂ (Nat.le_of_dvd (by omega) hq₂dk) hq₂p hq₂dk
        have hq₂le : q₂ ≤ k' := Nat.le_of_dvd (by omega) hq₂d
        nlinarith
  · rintro (rfl | rfl | ⟨⟨hpk, hkp2⟩, hkp⟩)
    · refine ⟨⟨le_rfl, by nlinarith⟩, fun q _ hq hq1 => ?_⟩
      exact absurd (Nat.dvd_one.mp hq1) hq.ne_one
    · refine ⟨⟨by nlinarith, le_rfl⟩, fun q _ hq hqp2 => ?_⟩
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqp2
      exact le_of_eq ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one).symm
    · refine ⟨⟨by omega, hkp2⟩, fun q _ hq hqk => ?_⟩
      have hqe : q = k := (hkp.eq_one_or_self_of_dvd q hqk).resolve_left hq.ne_one
      omega

private lemma A250474_eq_A054272_add_two (r : ℕ) :
    A250474 r = A054272 r + 2 := by
  set p := nthPrime r
  have hp : p.Prime := nthPrime_prime r
  have hp2 := hp.two_le
  set R := (Finset.Icc 1 (p ^ 2)).filter (fun k => ∀ q ≤ k, q.Prime → q ∣ k → p ≤ q)
  set M := (Finset.Icc 2 (p ^ 3)).filter (fun m => m.minFac = p)
  have hbij : M.card = R.card := by
    symm
    refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
    · intro k hk
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [M, Finset.mem_filter, Finset.mem_Icc]
      have hmf := (minFac_mul_eq_iff hp).mpr ⟨hk.1.1, hk.2⟩
      exact ⟨⟨hmf.1, by nlinarith [hk.1.2, pow_succ p 2]⟩, hmf.2⟩
    · intro k₁ _ k₂ _ heq
      exact mul_left_cancel₀ hp.ne_zero heq
    · intro m hm
      simp only [M, Finset.mem_filter, Finset.mem_Icc] at hm
      have hpd : p ∣ m := hm.2 ▸ Nat.minFac_dvd m
      refine ⟨m / p, ?_, Nat.mul_div_cancel' hpd⟩
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpd
      have hmf : 2 ≤ p * (m / p) ∧ (p * (m / p)).minFac = p := by rw [hmul]; exact ⟨hm.1.1, hm.2⟩
      have hrough := (minFac_mul_eq_iff hp).mp hmf
      simp only [R, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hrough.1, ?_⟩, hrough.2⟩
      have hle : p * (m / p) ≤ p * (p ^ 2) := by
        rw [hmul]; nlinarith [hm.1.2, pow_succ p 2]
      exact Nat.le_of_mul_le_mul_left hle hp.pos
  have hR : R = insert 1 (insert (p ^ 2) ((Finset.Icc p (p ^ 2)).filter Nat.Prime)) :=
    rough_finset_eq hp
  have h1_not : (1 : ℕ) ∉ insert (p ^ 2) ((Finset.Icc p (p ^ 2)).filter Nat.Prime) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rintro (h | ⟨_, h1p⟩)
    · nlinarith
    · exact Nat.not_prime_one h1p
  have hp2_not : p ^ 2 ∉ (Finset.Icc p (p ^ 2)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rintro ⟨_, hp2p⟩
    have h := hp2p.eq_one_or_self_of_dvd p (dvd_pow_self p two_ne_zero)
    rcases h with h | h <;> nlinarith
  calc A250474 r = M.card := rfl
    _ = R.card := hbij
    _ = (insert 1 (insert (p ^ 2) ((Finset.Icc p (p ^ 2)).filter Nat.Prime))).card := by rw [hR]
    _ = ((Finset.Icc p (p ^ 2)).filter Nat.Prime).card + 2 := by
      rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem hp2_not]
    _ = A054272 r + 2 := rfl

private lemma minFac_pow_succ {p n : ℕ} (hp : p.Prime) :
    (p ^ (n + 1)).minFac = p := by
  have hp2 := hp.two_le
  have h2 : 2 ≤ p ^ (n + 1) := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  refine le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_pow_self p (by omega))) ?_
  set q := (p ^ (n + 1)).minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ p := hqp.dvd_of_dvd_pow (Nat.minFac_dvd _)
  exact le_of_eq ((hp.eq_one_or_self_of_dvd q hqd).resolve_left hqp.ne_one).symm

private lemma row_infinite (r : ℕ) :
    Set.Infinite {m : ℕ | 2 ≤ m ∧ m.minFac = nthPrime r} := by
  set p := nthPrime r
  have hp : p.Prime := nthPrime_prime r
  have hp2 := hp.two_le
  refine Set.infinite_of_forall_exists_gt fun N => ⟨p ^ (N + 1), ?_, ?_⟩
  · refine ⟨?_, minFac_pow_succ hp⟩
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (N + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  · calc N < 2 ^ (N + 1) := by
          have := Nat.lt_two_pow_self (n := N + 1); omega
      _ ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp2 (N + 1)

private lemma A083221_mem (r c : ℕ) :
    2 ≤ A083221 r c ∧ (A083221 r c).minFac = nthPrime r :=
  Nat.nth_mem_of_infinite (row_infinite r) (c - 1)

private lemma A083221_strictMono (r : ℕ) {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (h : c₁ < c₂) :
    A083221 r c₁ < A083221 r c₂ :=
  Nat.nth_strictMono (row_infinite r) (by omega)

private lemma A083221_lt_iff (r : ℕ) {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    A083221 r c₁ < A083221 r c₂ ↔ c₁ < c₂ := by
  constructor
  · intro hlt
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (A083221_strictMono r hc₂ hgt)
  · exact A083221_strictMono r hc₁

private lemma A083221_at_A250474 (r : ℕ) :
    A083221 r (A250474 r) = (nthPrime r) ^ 3 := by
  set p := nthPrime r
  have hp : p.Prime := nthPrime_prime r
  have hp2 := hp.two_le
  set P : ℕ → Prop := fun m => 2 ≤ m ∧ m.minFac = p
  have hp3_ge2 : 2 ≤ p ^ 3 := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
  have hp3_mem : P (p ^ 3) := ⟨hp3_ge2, minFac_pow_succ (n := 2) hp⟩
  have hcount : Nat.count P (p ^ 3) + 1 = A250474 r := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.Icc 2 (p ^ 3)).filter (fun m => m.minFac = p) =
        insert (p ^ 3) ((Finset.range (p ^ 3)).filter P) := by
      ext m
      simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨⟨h2, hle⟩, hmf⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, h2, hmf⟩
      · rintro (rfl | ⟨hlt, h2, hmf⟩)
        · exact ⟨⟨hp3_ge2, le_rfl⟩, minFac_pow_succ (n := 2) hp⟩
        · exact ⟨⟨h2, hlt.le⟩, hmf⟩
    have hnot : p ^ 3 ∉ (Finset.range (p ^ 3)).filter P := by
      simp
    unfold A250474
    rw [hset, Finset.card_insert_of_notMem hnot]
  have hsub : A250474 r - 1 = Nat.count P (p ^ 3) := by omega
  unfold A083221
  rw [hsub]
  exact Nat.nth_count hp3_mem

private lemma semiprime_factors_ordered {m : ℕ} (hs : IsSemiprime m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q := by
  rcases hs with ⟨a, b, ha, hb, rfl⟩
  rcases le_total a b with hab | hba
  · exact ⟨a, b, ha, hb, hab, rfl⟩
  · exact ⟨b, a, hb, ha, hba, mul_comm a b⟩

private lemma minFac_of_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  refine ((minFac_mul_eq_iff hp).mpr ⟨hq.pos, fun r _ hr hrq => ?_⟩).2
  have hre : r = q := (hq.eq_one_or_self_of_dvd r hrq).resolve_left hr.ne_one
  omega

private lemma cube_not_semiprime {p : ℕ} (hp : p.Prime) : ¬ IsSemiprime (p ^ 3) := by
  rintro ⟨a, b, ha, hb, heq⟩
  have had : a ∣ p ^ 3 := heq ▸ dvd_mul_right a b
  have hbd : b ∣ p ^ 3 := heq ▸ dvd_mul_left b a
  have hae : a = p := (hp.eq_one_or_self_of_dvd a (ha.dvd_of_dvd_pow had)).resolve_left ha.ne_one
  have hbe : b = p := (hp.eq_one_or_self_of_dvd b (hb.dvd_of_dvd_pow hbd)).resolve_left hb.ne_one
  rw [hae, hbe] at heq
  have hp2 := hp.two_le
  nlinarith

private lemma semiprime_row_iff (r c : ℕ) (hc : 1 ≤ c) (hs : IsSemiprime (A083221 r c)) :
    (inSeq (A083221 r c) ↔ A250474 r < c) ∧
    (inA251728 (A083221 r c) ↔ c < A250474 r) := by
  set m := A083221 r c
  set p := nthPrime r
  have hp : p.Prime := nthPrime_prime r
  have hp2 := hp.two_le
  have hA_pos : 1 ≤ A250474 r := by rw [A250474_eq_A054272_add_two]; omega
  obtain ⟨a, b, ha, hb, hab, hmeq⟩ := semiprime_factors_ordered hs
  have hmf : m.minFac = p := (A083221_mem r c).2
  have hap : a = p := by
    have := minFac_of_semiprime ha hb hab
    rw [← hmeq, hmf] at this
    exact this.symm
  subst hap
  have hlt_cub : p ^ 3 < m ↔ A250474 r < c := by
    rw [← A083221_at_A250474 r]
    exact A083221_lt_iff r hA_pos hc
  have hgt_cub : m < p ^ 3 ↔ c < A250474 r := by
    rw [← A083221_at_A250474 r]
    exact A083221_lt_iff r hc hA_pos
  constructor
  · rw [← hlt_cub]
    constructor
    · rintro ⟨p', q', hp', hq', hp'q', hm', hsq⟩
      have hpp' : p' = p := by
        have := minFac_of_semiprime hp' hq' hp'q'
        rw [← hm', hmf] at this
        exact this.symm
      subst hpp'
      have hqb : q' = b := mul_left_cancel₀ hp.ne_zero (hm'.symm.trans hmeq)
      subst hqb
      rw [hmeq]
      nlinarith
    · intro hcub
      refine ⟨p, b, hp, hb, hab, hmeq, ?_⟩
      rw [hmeq] at hcub
      nlinarith
  · rw [← hgt_cub]
    constructor
    · rintro ⟨p', q', hp', hq', hp'q', hm', hsq⟩
      have hpp' : p' = p := by
        have := minFac_of_semiprime hp' hq' hp'q'
        rw [← hm', hmf] at this
        exact this.symm
      subst hpp'
      have hqb : q' = b := mul_left_cancel₀ hp.ne_zero (hm'.symm.trans hmeq)
      subst hqb
      rw [hmeq]
      nlinarith
    · intro hcub
      refine ⟨p, b, hp, hb, hab, hmeq, ?_⟩
      rw [hmeq] at hcub
      nlinarith

private lemma part2 : ∀ r : ℕ, 1 ≤ r →
    (Finset.Icc 1 ((nthPrime r) ^ 2)).filter
        (fun k => ∀ q ≤ k, q.Prime → q ∣ k → nthPrime r ≤ q) =
      insert 1 (insert ((nthPrime r) ^ 2)
        ((Finset.Icc (nthPrime r) ((nthPrime r) ^ 2)).filter Nat.Prime)) ∧
    A250474 r = A054272 r + 2 ∧
    A083221 r (A250474 r) = (nthPrime r) ^ 3 ∧
    ∀ c : ℕ, 1 ≤ c → IsSemiprime (A083221 r c) →
      (inSeq (A083221 r c) ↔ A250474 r < c) ∧
      (inA251728 (A083221 r c) ↔ c < A250474 r) := by
  intro r _
  exact ⟨rough_finset_eq (nthPrime_prime r), A250474_eq_A054272_add_two r,
    A083221_at_A250474 r, fun c hc hs => semiprime_row_iff r c hc hs⟩

private lemma A250474_unbounded : ∀ c : ℕ, ∃ k : ℕ, 1 ≤ k ∧ c < A250474 k := by
  intro c
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (2 ^ c)
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  rw [A250474_eq_A054272_add_two]
  have hp_eq : nthPrime (Nat.count Nat.Prime p + 1) = p := nthPrime_count p hp
  have hcard : c ≤ A054272 (Nat.count Nat.Prime p + 1) := by
    unfold A054272
    rw [hp_eq]
    have hq_exists : ∀ j : ℕ, ∃ q : ℕ, q.Prime ∧ 2 ^ j * p < q ∧ q ≤ 2 * (2 ^ j * p) := by
      intro j
      exact Nat.exists_prime_lt_and_le_two_mul (2 ^ j * p)
        (mul_ne_zero (pow_ne_zero j (by decide)) hp.ne_zero)
    choose f hf_prime hf_gt hf_le using hq_exists
    have hcard_range : (Finset.range c).card ≤ ((Finset.Icc p (p ^ 2)).filter Nat.Prime).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have h1 : p ≤ 2 ^ j * p := Nat.le_mul_of_pos_left p (by positivity)
        have h2 : 2 * (2 ^ j * p) = 2 ^ (j + 1) * p := by ring
        have h3 : 2 ^ (j + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : 2 ^ (j + 1) * p ≤ p ^ 2 := by
          calc 2 ^ (j + 1) * p ≤ 2 ^ c * p := Nat.mul_le_mul_right p h3
            _ ≤ p * p := Nat.mul_le_mul_right p hge
            _ = p ^ 2 := (sq p).symm
        exact ⟨⟨le_trans h1 (hf_gt j).le, by linarith [hf_le j]⟩, hf_prime j⟩
      · intro j₁ _ j₂ _ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle1 : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : f j₁ ≤ 2 ^ j₂ * p := by
            calc f j₁ ≤ 2 * (2 ^ j₁ * p) := hf_le j₁
              _ = 2 ^ (j₁ + 1) * p := by ring
              _ ≤ 2 ^ j₂ * p := Nat.mul_le_mul_right p hle1
          have h2 := hf_gt j₂
          omega
        · have hle2 : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : f j₂ ≤ 2 ^ j₁ * p := by
            calc f j₂ ≤ 2 * (2 ^ j₂ * p) := hf_le j₂
              _ = 2 ^ (j₂ + 1) * p := by ring
              _ ≤ 2 ^ j₁ * p := Nat.mul_le_mul_right p hle2
          have h2 := hf_gt j₁
          omega
    simpa using hcard_range
  omega

private lemma A054272_step_of_prime_between {r : ℕ} (hr : 1 ≤ r)
    (hex : ∃ q : ℕ, q.Prime ∧ (nthPrime r) ^ 2 < q ∧ q ≤ (nthPrime (r + 1)) ^ 2) :
    A054272 r ≤ A054272 (r + 1) := by
  obtain ⟨q₀, hq₀p, hq₀gt, hq₀le⟩ := hex
  set p := nthPrime r
  set p' := nthPrime (r + 1)
  have hp : p.Prime := nthPrime_prime r
  have hp2 := hp.two_le
  have hpp' : p < p' := nthPrime_strictMono hr (by omega)
  set S₁ := (Finset.Icc p (p ^ 2)).filter Nat.Prime
  set S₂ := (Finset.Icc p' (p' ^ 2)).filter Nat.Prime
  have hp_mem : p ∈ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by nlinarith⟩, hp⟩
  have hq₀_not : q₀ ∉ S₁.erase p := by
    simp only [S₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    rintro ⟨_, ⟨_, hle⟩, _⟩
    omega
  have hsub : insert q₀ (S₁.erase p) ⊆ S₂ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_erase, S₁, S₂, Finset.mem_filter,
      Finset.mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨hne, ⟨hpx, hxp2⟩, hxp⟩
    · refine ⟨⟨nthPrime_succ_le_of_lt hr hq₀p (by nlinarith), hq₀le⟩, hq₀p⟩
    · refine ⟨⟨nthPrime_succ_le_of_lt hr hxp (by omega), by nlinarith⟩, hxp⟩
  have hcard : S₁.card ≤ S₂.card := by
    calc S₁.card = (S₁.erase p).card + 1 := (Finset.card_erase_add_one hp_mem).symm
      _ = (insert q₀ (S₁.erase p)).card := (Finset.card_insert_of_notMem hq₀_not).symm
      _ ≤ S₂.card := Finset.card_le_card hsub
  exact hcard

private lemma monotone_from_step (hstep : ∀ r : ℕ, 1 ≤ r → A054272 r ≤ A054272 (r + 1)) :
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → A054272 i ≤ A054272 j := by
  intro i j hi hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    calc A054272 i ≤ A054272 (i + d) := ih (by omega)
      _ ≤ A054272 (i + d + 1) := hstep (i + d) (by omega)

private lemma part3 :
    (∀ c : ℕ, ∃ k : ℕ, 1 ≤ k ∧ c < A250474 k) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ q : ℕ, q.Prime ∧ n ^ 2 < q ∧ q < (n + 1) ^ 2) →
      ∀ i j : ℕ, 1 ≤ i → i ≤ j → A054272 i ≤ A054272 j) ∧
    ((∀ r : ℕ, 2 ≤ r →
        4 ≤ ((Finset.Ioo ((nthPrime r) ^ 2) ((nthPrime (r + 1)) ^ 2)).filter Nat.Prime).card) →
      ∀ i j : ℕ, 1 ≤ i → i ≤ j → A054272 i ≤ A054272 j) := by
  refine ⟨A250474_unbounded, ?_, ?_⟩
  · intro hleg
    refine monotone_from_step fun r hr => A054272_step_of_prime_between hr ?_
    have hp := nthPrime_prime r
    have hpp' := nthPrime_strictMono hr (by omega : r < r + 1)
    obtain ⟨q, hqp, hgt, hlt⟩ := hleg (nthPrime r) hp.pos
    refine ⟨q, hqp, hgt, ?_⟩
    have hle : nthPrime r + 1 ≤ nthPrime (r + 1) := hpp'
    nlinarith
  · intro hbroc
    refine monotone_from_step fun r hr => A054272_step_of_prime_between hr ?_
    by_cases hr1 : r = 1
    · subst hr1
      refine ⟨5, by decide, ?_, ?_⟩
      · rw [nthPrime_one]; norm_num
      · rw [nthPrime_two]; norm_num
    · have hr2 : 2 ≤ r := by omega
      have hcard := hbroc r hr2
      have hne : ((Finset.Ioo ((nthPrime r) ^ 2) ((nthPrime (r + 1)) ^ 2)).filter Nat.Prime).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hq
      exact ⟨q, hq.2, hq.1.1, hq.1.2.le⟩

private lemma exists_A083221_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧ A083221 r c = m := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set r := Nat.count Nat.Prime p + 1
  have hr_p : nthPrime r = p := nthPrime_count p hp
  set P : ℕ → Prop := fun x => 2 ≤ x ∧ x.minFac = nthPrime r
  have hm_mem : P m := ⟨hm, hr_p.symm⟩
  set c := Nat.count P m + 1
  refine ⟨r, c, by omega, by omega, ?_⟩
  unfold A083221
  simpa [c, P] using Nat.nth_count hm_mem

private lemma part4 (hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → A054272 i ≤ A054272 j) :
    (∀ r c : ℕ, 1 ≤ r → 1 ≤ c → IsSemiprime (A083221 r c) →
      (inSeq (A083221 r c) ↔ r < A251719 c) ∧
      (inA251728 (A083221 r c) ↔ A251719 c ≤ r)) ∧
    (∀ m : ℕ,
      (inSeq m ↔
        ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧ A083221 r c = m ∧ IsSemiprime m ∧ r < A251719 c) ∧
      (inA251728 m ↔
        ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧ A083221 r c = m ∧ IsSemiprime m ∧ A251719 c ≤ r)) := by
  have hmono4 : ∀ i j : ℕ, 1 ≤ i → i ≤ j → A250474 i ≤ A250474 j := by
    intro i j hi hij
    rw [A250474_eq_A054272_add_two, A250474_eq_A054272_add_two]
    have := hmono i j hi hij
    omega
  have hcell : ∀ r c : ℕ, 1 ≤ r → 1 ≤ c → IsSemiprime (A083221 r c) →
      (inSeq (A083221 r c) ↔ r < A251719 c) ∧
      (inA251728 (A083221 r c) ↔ A251719 c ≤ r) := by
    intro r c hr hc hs
    have hrow := semiprime_row_iff r c hc hs
    have hne : c ≠ A250474 r := by
      rintro rfl
      rw [A083221_at_A250474] at hs
      exact cube_not_semiprime (nthPrime_prime r) hs
    have hTne : ({k : ℕ | 1 ≤ k ∧ c < A250474 k}).Nonempty := A250474_unbounded c
    have hmem : 1 ≤ A251719 c ∧ c < A250474 (A251719 c) := Nat.sInf_mem hTne
    have hlt_iff : A250474 r < c ↔ r < A251719 c := by
      constructor
      · intro hlt
        by_contra! hle
        have := hmono4 (A251719 c) r hmem.1 hle
        omega
      · intro hlt
        by_contra! hle
        have hgt : c < A250474 r := lt_of_le_of_ne hle hne
        have hle' : A251719 c ≤ r := Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ c < A250474 k}) ⟨hr, hgt⟩
        omega
    have hgt_iff : c < A250474 r ↔ A251719 c ≤ r := by
      have : ¬ (A250474 r < c) ↔ ¬ (r < A251719 c) := not_congr hlt_iff
      omega
    exact ⟨hrow.1.trans hlt_iff, hrow.2.trans hgt_iff⟩
  refine ⟨hcell, fun m => ⟨?_, ?_⟩⟩
  · constructor
    · intro hm
      rcases hm with ⟨p, q, hp, hq, hpq, rfl, hsq⟩
      have hsemi : IsSemiprime (p * q) := ⟨p, q, hp, hq, rfl⟩
      have h2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
      obtain ⟨r, c, hr, hc, hrc⟩ := exists_A083221_eq h2
      have hin : inSeq (A083221 r c) := by
        rw [hrc]; exact ⟨p, q, hp, hq, hpq, rfl, hsq⟩
      have hlt : r < A251719 c := (hcell r c hr hc (hrc.symm ▸ hsemi)).1.mp hin
      exact ⟨r, c, hr, hc, hrc, hsemi, hlt⟩
    · rintro ⟨r, c, hr, hc, rfl, hs, hlt⟩
      exact (hcell r c hr hc hs).1.mpr hlt
  · constructor
    · intro hm
      rcases hm with ⟨p, q, hp, hq, hpq, rfl, hsq⟩
      have hsemi : IsSemiprime (p * q) := ⟨p, q, hp, hq, rfl⟩
      have h2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
      obtain ⟨r, c, hr, hc, hrc⟩ := exists_A083221_eq h2
      have hin : inA251728 (A083221 r c) := by
        rw [hrc]; exact ⟨p, q, hp, hq, hpq, rfl, hsq⟩
      have hle : A251719 c ≤ r := (hcell r c hr hc (hrc.symm ▸ hsemi)).2.mp hin
      exact ⟨r, c, hr, hc, hrc, hsemi, hle⟩
    · rintro ⟨r, c, hr, hc, rfl, hs, hle⟩
      exact (hcell r c hr hc hs).2.mpr hle

end A138511C2

theorem OMA.solution : type_of% @OMA.S_oeis_a138511_c2.main :=
  ⟨A138511C2.part1, A138511C2.part2, A138511C2.part3, A138511C2.part4⟩

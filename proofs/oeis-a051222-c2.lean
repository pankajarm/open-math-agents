import OMAStatements.S_oeis_a051222_c2
import Mathlib

namespace A51222
open OMA.S_oeis_a051222_c2

/-- Primes `p ≤ n + 1` with `p - 1 ∣ n`. -/
def S (n : ℕ) : Finset ℕ := (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n)

lemma mem_S {n p : ℕ} (hn : 1 ≤ n) : p ∈ S n ↔ p.Prime ∧ ∃ d : ℕ, d ∣ n ∧ p = d + 1 := by
  simp only [S, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hd⟩
    exact ⟨hp, p - 1, hd, by have := hp.pos; omega⟩
  · rintro ⟨hp, d, hd, rfl⟩
    have := Nat.le_of_dvd hn hd
    exact ⟨by omega, hp, by simpa using hd⟩

lemma vs {n : ℕ} (he : Even n) : ∃ z : ℤ, bernoulli n = z - ∑ p ∈ S n, (1 : ℚ) / p := by
  obtain ⟨k, rfl⟩ := he.two_dvd
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  refine ⟨z, ?_⟩
  rw [hz]
  simp only [S]
  ring

lemma den_eq {n m : ℕ} (hn : Even n) (hm : Even m) (h : S n = S m) :
    (bernoulli n).den = (bernoulli m).den := by
  obtain ⟨z, hz⟩ := vs hn
  obtain ⟨w, hw⟩ := vs hm
  have : bernoulli n = bernoulli m + ((z - w : ℤ) : ℚ) := by
    rw [hz, hw, h]; push_cast; ring
  rw [this, Rat.add_intCast_den]

lemma intsum (T : Finset ℕ) (hT : ∀ p ∈ T, p ≠ 0) :
    ∃ N : ℤ, ((∏ p ∈ T, p : ℕ) : ℚ) * ∑ p ∈ T, (1 : ℚ) / p = N := by
  refine ⟨((∑ p ∈ T, ∏ q ∈ T.erase p, q : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum, Int.cast_natCast, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_prod_erase T (fun q => q) hp]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hT p hp
  push_cast
  field_simp

lemma two_mem {n : ℕ} (hn : 1 ≤ n) : 2 ∈ S n := (mem_S hn).mpr ⟨Nat.prime_two, 1, one_dvd _, rfl⟩

lemma three_mem {n : ℕ} (hn : 1 ≤ n) (he : Even n) : 3 ∈ S n :=
  (mem_S hn).mpr ⟨Nat.prime_three, 2, he.two_dvd, rfl⟩

lemma den_six {n : ℕ} (hn : 1 ≤ n) (he : Even n) : (bernoulli n).den = 6 ↔ S n = {2, 3} := by
  obtain ⟨z, hz⟩ := vs he
  constructor
  · intro h
    have hpr : ∀ p ∈ S n, p.Prime := fun p hp => ((mem_S hn).mp hp).1
    have key : ∀ l ∈ S n, l = 2 ∨ l = 3 := by
      intro l hl
      have hlp := hpr l hl
      obtain ⟨N, hN⟩ := intsum ((S n).erase l) (fun p hp => (hpr p (Finset.mem_of_mem_erase hp)).ne_zero)
      rw [← Finset.add_sum_erase _ _ hl] at hz
      have hb : (bernoulli n) * 6 = (bernoulli n).num := by
        have := Rat.mul_den_eq_num (bernoulli n)
        rw [h] at this
        exact_mod_cast this
      generalize (bernoulli n).num = b at hb
      generalize hM : (∏ p ∈ (S n).erase l, p : ℕ) = M at hN
      generalize (∑ p ∈ (S n).erase l, (1 : ℚ) / p) = s at *
      have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hlp.ne_zero
      have e : ((6 * M : ℤ) : ℚ) = ((l * (6 * M * z - 6 * N - M * b) : ℤ) : ℚ) := by
        push_cast
        rw [← hN, ← hb, hz]
        field_simp
        ring
      have e' : (6 * M : ℤ) = l * (6 * M * z - 6 * N - M * b) := by exact_mod_cast e
      have hd : l ∣ 6 * M := by
        have : (l : ℤ) ∣ ((6 * M : ℕ) : ℤ) := ⟨_, by push_cast; exact e'⟩
        exact_mod_cast this
      rcases hlp.dvd_mul.mp hd with h6 | h6
      · rw [show 6 = 2 * 3 by norm_num] at h6
        rcases hlp.dvd_mul.mp h6 with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hlp Nat.prime_three).mp h)
      · rw [← hM, hlp.prime.dvd_finsetProd_iff] at h6
        obtain ⟨p, hp, hlpd⟩ := h6
        have := (Nat.prime_dvd_prime_iff_eq hlp (hpr p (Finset.mem_of_mem_erase hp))).mp hlpd
        exact absurd this.symm (Finset.ne_of_mem_erase hp)
    ext l
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact key l
    · rintro (rfl | rfl)
      · exact two_mem hn
      · exact three_mem hn he
  · intro h
    rw [h, Finset.sum_pair (by norm_num)] at hz
    rw [hz, Rat.intCast_sub_den]
    norm_num

lemma odd_ne {k : ℕ} (ho : Odd k) : (bernoulli k).den ≠ 6 := by
  rcases eq_or_ne k 1 with rfl | h1
  · rw [bernoulli_one]; norm_num
  · rw [bernoulli_eq_zero_of_odd ho (by have := ho.pos; omega)]; norm_num

lemma labos (k : ℕ) (hk : 1 ≤ k) :
    IsTerm k ↔ {p : ℕ | p.Prime ∧ ∃ d : ℕ, d ∣ k ∧ p = d + 1} = {2, 3} := by
  have hS : {p : ℕ | p.Prime ∧ ∃ d : ℕ, d ∣ k ∧ p = d + 1} = (S k : Set ℕ) := by
    ext p; exact (mem_S hk).symm
  rcases Nat.even_or_odd k with he | ho
  · rw [IsTerm, den_six hk he, hS, ← Finset.coe_inj]
    simp
  · constructor
    · intro h; exact absurd h (odd_ne ho)
    · intro h
      have h3 : 3 ∈ ({2, 3} : Set ℕ) := by simp
      rw [← h] at h3
      obtain ⟨_, d, hd, h3⟩ := h3
      obtain rfl : d = 2 := by omega
      exact absurd (even_iff_two_dvd.mpr hd) (Nat.not_even_iff_odd.mpr ho)

lemma S_mul {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (h : p ≡ 1 [MOD ∏ d ∈ n.divisors, (d + 1)]) : S (n * p) = S n := by
  have hnp : 1 ≤ n * p := Nat.mul_pos hn hp.pos
  ext q
  rw [mem_S hnp, mem_S hn]
  constructor
  · rintro ⟨hq, e, he, rfl⟩
    refine ⟨hq, e, ?_, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp he
    rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
    · simpa using ha
    · exfalso
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hn
      have h1 : b ≡ 1 [MOD a + 1] :=
        h.of_dvd (Finset.dvd_prod_of_mem (fun d => d + 1) (Nat.mem_divisors.mpr ⟨ha, by omega⟩))
      have h2 : a * b + 1 ≡ 0 [MOD a + 1] := by
        have h3 : a * b + 1 ≡ a * 1 + 1 [MOD a + 1] := (h1.mul_left a).add_right 1
        have h4 : a * 1 + 1 ≡ 0 [MOD a + 1] := by
          rw [mul_one, Nat.modEq_zero_iff_dvd]
        exact h3.trans h4
      rcases (Nat.dvd_prime hq).mp ((Nat.modEq_zero_iff_dvd).mp h2) with h3 | h3
      · omega
      · have := hp.two_le
        have h4 : a * 2 ≤ a * b := Nat.mul_le_mul_left a this
        omega
  · rintro ⟨hq, d, hd, e⟩
    exact ⟨hq, d, hd.mul_right p, e⟩

lemma rado (n : ℕ) (hn : 2 ≤ n) : {m : ℕ | (bernoulli m).den = (bernoulli n).den}.Infinite := by
  rcases Nat.even_or_odd n with he | ho
  · have hP : (∏ d ∈ n.divisors, (d + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d _ => by omega)
    have hinf := Nat.infinite_setOfPred_prime_modEq_one hP
    refine (hinf.image (f := fun p => n * p) ?_).mono ?_
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (by omega) hab
    · rintro _ ⟨p, ⟨hp, hm⟩, rfl⟩
      exact den_eq (he.mul_right p) he (S_mul (by omega) hp hm)
  · have hinj : Function.Injective (fun j : ℕ => 2 * j + 3) := fun a b h => by
      simp only at h; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩
    show (bernoulli (2 * j + 3)).den = (bernoulli n).den
    rw [bernoulli_eq_zero_of_odd ho (by omega),
      bernoulli_eq_zero_of_odd (⟨j + 1, by ring⟩ : Odd (2 * j + 3)) (by omega)]

lemma kellner (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) : IsTerm (2 * p) := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by rintro rfl; omega)
  have hpos := hp.two_le
  have hn : 1 ≤ 2 * p := by omega
  rw [IsTerm, den_six hn (even_two_mul p)]
  ext q
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hmem
    obtain ⟨hq, e, he, rfl⟩ := (mem_S hn).mp hmem
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp he
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
    · simp
    · exfalso
      have := (Nat.dvd_prime hq).mp (show 2 ∣ 1 * b + 1 by omega)
      omega
    · simp
    · exfalso
      have := (Nat.dvd_prime hq).mp (show 3 ∣ 2 * b + 1 by omega)
      omega
  · rintro (rfl | rfl)
    · exact two_mem hn
    · exact three_mem hn (even_two_mul p)

lemma nontot (k : ℕ) (h : IsTerm k) (h2 : k ≠ 2) : Even k ∧ ∀ m : ℕ, Nat.totient m ≠ k := by
  have he : Even k := by
    by_contra ho
    exact odd_ne (Nat.not_even_iff_odd.mp ho) h
  refine ⟨he, ?_⟩
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp [IsTerm] at h
    · exact h0
  have hS := (den_six hk he).mp h
  have hP : ∀ p d : ℕ, p.Prime → d ∣ k → p = d + 1 → p = 2 ∨ p = 3 := by
    intro p d hp hd e
    have : p ∈ S k := (mem_S hk).mpr ⟨hp, d, hd, e⟩
    rw [hS] at this
    simpa using this
  have h4 : ¬ 4 ∣ k := fun hd => by
    have := hP 5 4 (by norm_num) hd rfl; omega
  have h6 : ¬ 6 ∣ k := fun hd => by
    have := hP 7 6 (by norm_num) hd rfl; omega
  intro m hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hpm : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 := by
    intro p hp hd
    refine hP p (p - 1) hp ?_ (by have := hp.pos; omega)
    rw [← hm, ← Nat.totient_prime hp]
    exact Nat.totient_dvd_of_dvd hd
  have h8 : ¬ 2 ^ 3 ∣ m := fun hd => h4 (by
    have := Nat.totient_dvd_of_dvd hd
    rw [hm] at this
    exact this)
  have h9 : ¬ 3 ^ 2 ∣ m := fun hd => h6 (by
    have := Nat.totient_dvd_of_dvd hd
    rw [hm] at this
    exact this)
  obtain ⟨a, m', ha', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 2 (by norm_num)
  have hm0' : m' ≠ 0 := by rintro rfl; simp at hm0
  obtain ⟨b, m'', hb', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0' 3 (by norm_num)
  have hone : m'' = 1 := by
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    rcases hpm p hp ((hd.mul_left _).mul_left _) with rfl | rfl
    · exact ha' (hd.mul_left _)
    · exact hb' hd
  subst hone
  have ha : a < 3 := by
    by_contra hc
    exact h8 ((pow_dvd_pow 2 (by omega)).mul_right _)
  have hb : b < 2 := by
    by_contra hc
    exact h9 (((pow_dvd_pow 3 (by omega)).mul_right _).mul_left _)
  have h1 : k ≠ 1 := by rintro rfl; simp at he
  have h4' : k ≠ 4 := by rintro rfl; simp at h4
  interval_cases a <;> interval_cases b <;> first
    | exact h1 (hm.symm.trans (by decide))
    | exact h2 (hm.symm.trans (by decide))
    | exact h4' (hm.symm.trans (by decide))

end A51222

theorem OMA.solution : type_of% @OMA.S_oeis_a051222_c2.main :=
  ⟨A51222.labos, A51222.rado, A51222.kellner, A51222.nontot⟩

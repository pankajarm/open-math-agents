import OMAStatements.S_oeis_a343073_c2
import Mathlib

/-!
Proof of (i): the proof now on upstream main (proofs/oeis-a343073.lean), copied with the
namespaces renamed. Proofs of (ii) to (iv): Euler and Fermat, the helper lemmas of that proof,
and the bound m <= b^^m for b >= 2.
-/


namespace P3a343073

open OMA.S_oeis_a343073_c2

lemma tet_succ (b x : ℕ) : tet b (x + 1) = b ^ tet b x := rfl

lemma tet_one (b : ℕ) : tet b 1 = b := by
  show b ^ 1 = b
  exact pow_one b

lemma tet_pos (b : ℕ) (hb : 0 < b) : ∀ x, 0 < tet b x
  | 0 => by tauto
  | x + 1 => by rw [tet_succ]; exact pow_pos hb _

lemma coprime_of_mem (n b x : ℕ) (hb : 0 < b) (hx : 1 ≤ x) (h : tet b x ≡ 1 [MOD n]) :
    Nat.Coprime b n := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [tet_succ] at h
  have h1 : Nat.Coprime (b ^ tet b y) n := by
    have := Nat.ModEq.gcd_eq h
    rw [Nat.Coprime, this]
    simp
  exact (Nat.coprime_pow_left_iff (tet_pos b hb y) b n).mp h1

lemma not_mem (n b m : ℕ) (hb1 : ¬ b ≡ 1 [MOD n]) (hm : b ^ m ≡ 1 [MOD n])
    (hcop : Nat.Coprime b m) : ∀ x, 1 ≤ x → ¬ tet b x ≡ 1 [MOD n] := by
  have key : ∀ k : ℕ, b ^ k ≡ 1 [MOD n] → ((b : ZMod n)) ^ k = 1 := by
    intro k hk
    have := (ZMod.natCast_eq_natCast_iff (b ^ k) 1 n).mpr hk
    simpa using this
  intro x hx h
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rcases y with _ | y
  · rw [tet_one] at h
    exact hb1 h
  · rw [tet_succ, tet_succ] at h
    have hE : Nat.Coprime (b ^ tet b y) m := Nat.Coprime.pow_left _ hcop
    have h3 := pow_gcd_eq_one.mpr ⟨key _ h, key _ hm⟩
    rw [Nat.Coprime.gcd_eq_one hE, pow_one] at h3
    apply hb1
    have h4 : ((b : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [Nat.cast_one]
      exact h3
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h4

lemma witness (n : ℕ) (hn : 4 ≤ n) : ∃ q, Nat.Prime q ∧ 2 < q ∧ q < n ∧ n < 2 * q := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hodd := hq.eq_two_or_odd
  grind

lemma lt_totient (n : ℕ) (hn : 4 ≤ n) : a n < Nat.totient n := by
  obtain ⟨q, hq, hq2, hqn, hnq⟩ := witness n hn
  have hqndvd : ¬ q ∣ n := by
    rintro ⟨c, hc⟩
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> omega
    · nlinarith
  have htot_lt : Nat.totient n < n := Nat.totient_lt n (by omega)
  have htot_pos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have htot_even : Even (Nat.totient n) := Nat.totient_even (by omega)
  have hqndvd2 : ¬ q ∣ Nat.totient n := by
    rintro ⟨c, hc⟩
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c
      · omega
      · obtain ⟨r, hr⟩ := htot_even
        have := hq.eq_two_or_odd
        omega
    · nlinarith
  have hcopn : Nat.Coprime q n := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqndvd
  have hcopt : Nat.Coprime q (Nat.totient n) := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqndvd2
  have hq1 : ¬ q ≡ 1 [MOD n] := by
    intro h
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt hqn, Nat.mod_eq_of_lt (by omega)] at h
    omega
  let T : Finset ℕ := (Finset.range n).filter n.Coprime
  have hsub : {b : ℕ | 0 < b ∧ b < n ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD n]} ⊆ (T : Set ℕ) := by
    intro b hb
    obtain ⟨hb0, hbn, x, hx, hxb⟩ := hb
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hbn, (coprime_of_mem n b x hb0 hx hxb).symm⟩
  have hq_in : q ∈ (T : Set ℕ) := by grind
  have hq_out : q ∉ {b : ℕ | 0 < b ∧ b < n ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD n]} := by
    rintro ⟨_, _, x, hx, hxq⟩
    exact not_mem n q (Nat.totient n) hq1 (Nat.ModEq.pow_totient hcopn) hcopt x hx hxq
  have hss : {b : ℕ | 0 < b ∧ b < n ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD n]} ⊂ (T : Set ℕ) :=
    (Set.ssubset_iff_of_subset hsub).mpr ⟨q, hq_in, hq_out⟩
  have hlt := Set.ncard_lt_ncard hss (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset] at hlt
  unfold a
  rw [Nat.totient_eq_card_coprime]
  exact hlt

lemma a_two : a 2 = 1 := by
  have h : {b : ℕ | 0 < b ∧ b < 2 ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD 2]} = {1} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, _⟩
      omega
    · aesop
  unfold a
  simp_all

lemma a_three : a 3 = 2 := by
  have h : {b : ℕ | 0 < b ∧ b < 3 ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD 3]} = {1, 2} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, _⟩
      omega
    · rintro (rfl | rfl)
      · tauto
      · exact ⟨by norm_num, by norm_num, 2, by norm_num, by decide⟩
  unfold a
  simp_all

end P3a343073

theorem P3a343073.partOne : {n : ℕ | 2 ≤ n ∧ OMA.S_oeis_a343073_c2.a n = Nat.totient n} = {2, 3} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hne
    have h4 : 4 ≤ n := by omega
    have := P3a343073.lt_totient n h4
    omega
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, by rw [P3a343073.a_two]; decide⟩
    · exact ⟨by norm_num, by rw [P3a343073.a_three]; decide⟩

namespace P3a343073
open OMA.S_oeis_a343073_c2

lemma le_tet (b : ℕ) (hb : 2 ≤ b) : ∀ x, x ≤ tet b x
  | 0 => Nat.zero_le _
  | x + 1 => by
    rw [tet_succ]
    have h1 := le_tet b hb x
    have h2 : tet b x < 2 ^ tet b x := Nat.lt_two_pow_self
    have h3 : 2 ^ tet b x ≤ b ^ tet b x := Nat.pow_le_pow_left hb _
    omega

lemma two_pow_dvd_tet (b : ℕ) (hb : 2 ≤ b) (he : 2 ∣ b) (m : ℕ) : 2 ^ m ∣ tet b (m + 1) := by
  rw [tet_succ]
  exact (Nat.pow_dvd_pow 2 (le_tet b hb m)).trans (pow_dvd_pow_of_dvd he _)

lemma pow_mul_modEq_one {b n t : ℕ} (h : b ^ t ≡ 1 [MOD n]) (c : ℕ) : b ^ (t * c) ≡ 1 [MOD n] := by
  rw [pow_mul]; simpa using h.pow c

lemma not_one_of_lt {b n : ℕ} (h1 : 1 < b) (h2 : b < n) : ¬ b ≡ 1 [MOD n] := by
  intro h
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)] at h
  omega

lemma partTwo : ∀ k : ℕ, 1 ≤ k → a (2 ^ k) = 1 := by
  intro k hk
  have hS : {b : ℕ | 0 < b ∧ b < 2 ^ k ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD 2 ^ k]} = {1} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hb0, hbn, x, hx, hxb⟩
      have hc := coprime_of_mem _ b x hb0 hx hxb
      by_contra hne
      have hodd : Nat.Coprime b 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) hc
      have hct : Nat.Coprime b (Nat.totient (2 ^ k)) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simpa using Nat.Coprime.pow_right (k - 1) hodd
      exact not_mem _ b _ (not_one_of_lt (by omega) hbn) (Nat.ModEq.pow_totient hc) hct x hx hxb
    · rintro rfl
      refine ⟨by norm_num, lt_of_lt_of_le (by norm_num : 1 < 2) (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk), 1, le_rfl, ?_⟩
      rw [tet_one]
  unfold a
  rw [hS, Set.ncard_singleton]

lemma partThree : ∀ p : ℕ, p.Prime → (∃ j : ℕ, p = 2 ^ (2 ^ j) + 1) → a p = (p + 1) / 2 := by
  rintro p hp ⟨j, hj⟩
  have hp1 : p - 1 = 2 ^ (2 ^ j) := by rw [hj]; simp
  have hp2 := hp.two_le
  have hferm : ∀ b, 0 < b → b < p → b ^ (p - 1) ≡ 1 [MOD p] := by
    intro b hb0 hbp
    have hc : Nat.Coprime b p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun h => by have := Nat.le_of_dvd hb0 h; omega)))
    have := Nat.ModEq.pow_totient hc
    rwa [Nat.totient_prime hp] at this
  have hS : {b : ℕ | 0 < b ∧ b < p ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD p]} =
      ↑(insert 1 ((Finset.range ((p - 1) / 2)).image (fun i => 2 * i + 2))) := by
    ext b
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_image, Finset.coe_range,
      Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hb0, hbp, x, hx, hxb⟩
      by_contra hne
      push Not at hne
      have hodd : ¬ 2 ∣ b := by
        rintro ⟨c, rfl⟩
        exact hne.2 (c - 1) (by omega) (by omega)
      have hct : Nat.Coprime b (p - 1) := by
        rw [hp1]
        exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd
          Nat.prime_two).mpr hodd))
      exact not_mem p b (p - 1) (not_one_of_lt (by omega) hbp) (hferm b hb0 hbp) hct x hx hxb
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · refine ⟨by norm_num, hp.one_lt, 1, le_rfl, ?_⟩
        rw [tet_one]
      · refine ⟨by omega, by omega, 2 ^ j + 2, Nat.succ_le_of_lt (by positivity), ?_⟩
        rw [tet_succ]
        obtain ⟨c, hc⟩ := two_pow_dvd_tet (2 * i + 2) (by omega) ⟨i + 1, by ring⟩ (2 ^ j)
        rw [hc, ← hp1]
        exact pow_mul_modEq_one (hferm _ (by omega) (by omega)) c
  unfold a
  rw [hS, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_image_of_injective,
    Finset.card_range]
  · omega
  · intro x y h; simp only at h; omega
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro x _; omega

lemma partFour : ∀ n : ℕ, 2 ≤ n → a n ≤ Nat.totient n := by
  intro n _
  let T : Finset ℕ := (Finset.range n).filter n.Coprime
  have hsub : {b : ℕ | 0 < b ∧ b < n ∧ ∃ x : ℕ, 1 ≤ x ∧ tet b x ≡ 1 [MOD n]} ⊆ (T : Set ℕ) := by
    intro b hb
    obtain ⟨hb0, hbn, x, hx, hxb⟩ := hb
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hbn, (coprime_of_mem n b x hb0 hx hxb).symm⟩
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset] at h
  unfold a
  rw [Nat.totient_eq_card_coprime]
  exact h

end P3a343073

theorem OMA.solution : type_of% @OMA.S_oeis_a343073_c2.main :=
  ⟨P3a343073.partOne, P3a343073.partTwo, P3a343073.partThree, P3a343073.partFour⟩

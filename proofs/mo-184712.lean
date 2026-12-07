import OMAStatements.S_mo_184712
import Mathlib

namespace W268
open OMA.S_mo_184712

lemma diag_sq (i : ℕ) : diagEntry i false * diagEntry i false + diagEntry i true * diagEntry i true = 1 / 2 ^ i := by
  unfold diagEntry
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t + 1) / 2 = t := by omega
    have h2 : ¬ (true = false ∨ (t + t) % 2 = 1) := by simp; omega
    rw [if_pos (Or.inl rfl), if_neg h2, h1, ← two_mul, pow_mul]
    norm_num
    rw [← mul_inv, ← mul_pow]; norm_num
  · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h2 : (true = false ∨ (2 * t + 1) % 2 = 1) := by right; omega
    rw [if_pos (Or.inl rfl), if_pos h2, h1, pow_succ, pow_succ, pow_mul]
    field_simp
    ring_nf; rw [pow_mul]; norm_num; rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma gram_eq {N : ℕ} (i j : Fin N) : gram i j = 1 + if i = j then 1 / 2 ^ i.val else 0 := by
  unfold gram
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [design, mul_one]
  congr 1
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i]
    · rw [Fintype.sum_bool, ← diag_sq]; simp; ring
    · intro b _ hb; simp [hb]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro k _
    by_cases ha : a = i
    · subst ha; simp [h]
    · simp [ha]

lemma rhs_eq {N : ℕ} (i : Fin N) : rhs i = 1 := by
  unfold rhs
  rw [Fintype.sum_option]
  simp [design, response]

lemma sum_gram {N : ℕ} (S : Finset (Fin N)) (b : Fin N → ℚ) (i : Fin N) (hi : i ∈ S) :
    ∑ j ∈ S, gram i j * b j = (∑ j ∈ S, b j) + b i / 2 ^ i.val := by
  simp only [gram_eq, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, if_pos hi]
  ring

lemma mass_nonneg {N : ℕ} (S : Finset (Fin N)) : 0 ≤ mass S := by
  unfold mass; positivity

lemma part1 (m : ℕ) (S : Finset (Fin m)) (b : Fin m → ℚ) : NormalEq S b ↔ b = candidate S := by
  have hM := mass_nonneg S
  have hM1 : (1 + mass S) ≠ 0 := by linarith
  constructor
  · rintro ⟨h0, h1⟩
    set T := ∑ j ∈ S, b j with hT
    have hb : ∀ i ∈ S, b i = 2 ^ i.val * (1 - T) := by
      intro i hi
      have := h1 i hi
      rw [sum_gram S b i hi, rhs_eq] at this
      have h2 : (2 : ℚ) ^ i.val ≠ 0 := by positivity
      field_simp at this
      linear_combination this
    have hT2 : T = mass S * (1 - T) := by
      rw [hT, mass, Finset.sum_mul]
      exact Finset.sum_congr rfl hb
    have hT3 : 1 - T = 1 / (1 + mass S) := by
      field_simp
      linear_combination -hT2
    funext i
    unfold candidate
    split_ifs with hi
    · rw [hb i hi, hT3]; ring
    · exact h0 i hi
  · rintro rfl
    have hT : ∑ j ∈ S, candidate S j = mass S / (1 + mass S) := by
      rw [show mass S / (1 + mass S) = ∑ j ∈ S, (2 : ℚ) ^ j.val / (1 + mass S) by
        rw [← Finset.sum_div]; rfl]
      apply Finset.sum_congr rfl
      intro j hj
      simp [candidate, hj]
    refine ⟨fun i hi => by simp [candidate, hi], fun i hi => ?_⟩
    rw [sum_gram S _ i hi, rhs_eq, hT]
    simp only [candidate, if_pos hi]
    have h2 : (2 : ℚ) ^ i.val ≠ 0 := by positivity
    field_simp
    ring

def nm {N : ℕ} (S : Finset (Fin N)) : ℕ := ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i

lemma mass_eq {N : ℕ} (S : Finset (Fin N)) : mass S = (nm S : ℚ) := by
  simp [mass, nm, Finset.sum_map]

lemma nm_lt {N : ℕ} (S : Finset (Fin N)) : nm S < 2 ^ N := by
  apply Nat.geomSum_lt le_rfl
  intro k hk
  simp only [Finset.mem_map, Fin.valEmbedding_apply] at hk
  obtain ⟨j, _, rfl⟩ := hk
  exact j.isLt

lemma nm_inj {N : ℕ} {S T : Finset (Fin N)} (h : nm S = nm T) : S = T := by
  have := Finset.geomSum_injective (n := 2) le_rfl h
  exact Finset.map_injective _ this

lemma exists_S (m r : ℕ) (hr : r < 2 ^ m) :
    ∃ S : Finset (Fin (m + 1)), Fin.last m ∈ S ∧ nm S = 2 ^ m + r := by
  set T : Finset ℕ := insert m r.bitIndices.toFinset with hT
  have hTlt : ∀ i ∈ T, i < m + 1 := by
    intro i hi
    rw [hT, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · omega
    · have := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)
      have : 2 ^ i < 2 ^ m := lt_of_le_of_lt this hr
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      omega
  have hmT : m ∉ r.bitIndices.toFinset := by
    intro hi
    have := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)
    omega
  refine ⟨Finset.univ.filter (fun j : Fin (m + 1) => j.val ∈ T), ?_, ?_⟩
  · simp [hT]
  · have hmap : (Finset.univ.filter (fun j : Fin (m + 1) => j.val ∈ T)).map Fin.valEmbedding = T := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi; exact ⟨⟨i, hTlt i hi⟩, hi, rfl⟩
    rw [nm, hmap, hT, Finset.sum_insert hmT, Finset.sum_toFinset_bitIndices_two_pow]

def good (p : ℕ) (y : ℚ) : Prop := ¬ p ∣ y.den

lemma good_add {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : good p a) (hb : good p b) :
    good p (a + b) := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 (h.trans (Rat.add_den_dvd a b)) with h1 | h1
  · exact ha h1
  · exact hb h1

lemma good_mul {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : good p a) (hb : good p b) :
    good p (a * b) := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 (h.trans (Rat.mul_den_dvd a b)) with h1 | h1
  · exact ha h1
  · exact hb h1

lemma good_nat {p : ℕ} (hp : p.Prime) (a : ℕ) : good p (a : ℚ) := by
  intro h; simp at h; exact hp.one_lt.ne' h

lemma good_neg {p : ℕ} {a : ℚ} (ha : good p a) : good p (-a) := by
  unfold good; rwa [Rat.neg_den]

lemma good_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, good p (f i)) : good p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (good p) (fun _ _ => good_add hp) (by simpa using good_nat hp 0) h

lemma good_frac {p : ℕ} (hp : p.Prime) (a q : ℕ) (hq : ¬ p ∣ q) : good p ((a : ℚ) / q) := by
  rw [div_eq_mul_inv]
  apply good_mul hp (good_nat hp a)
  unfold good
  rw [Rat.inv_natCast_den]
  split_ifs
  · intro h; exact hp.one_lt.ne' (Nat.dvd_one.1 h)
  · exact hq

lemma not_good {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) : ¬ good p ((a : ℚ) / p) := by
  unfold good
  intro hg
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set y : ℚ := (a : ℚ) / p with hy
  have h1 : y * p = a := by rw [hy]; field_simp
  have h2 := Rat.num_div_den y
  rw [← h2] at h1
  have hd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  field_simp at h1
  have h3 : (y.num * p : ℤ) = y.den * a := by exact_mod_cast h1
  have h4 : (p : ℤ) ∣ (a : ℤ) * (y.den : ℤ) := ⟨y.num, by rw [mul_comm (a : ℤ), ← h3]; ring⟩
  rcases (Int.Prime.dvd_mul' hp h4) with h5 | h5
  · exact ha (Int.natCast_dvd_natCast.1 h5)
  · exact hg (Int.natCast_dvd_natCast.1 h5)

lemma keyA (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) (hp1 : 2 ^ m < p) (hp2 : p ≤ 2 ^ (m + 1))
    (S0 : Finset (Fin (m + 1))) (hl : Fin.last m ∈ S0) (hS0 : 1 + nm S0 = p) :
    p ∣ (coordinateAverage S0.card (Fin.last m)).den := by
  by_contra hx
  have hx' : good p (coordinateAverage S0.card (Fin.last m)) := hx
  set A := allOfSize (m + 1) S0.card with hA
  have hS0A : S0 ∈ A := by simp [hA, allOfSize, Finset.mem_powersetCard]
  have hcard : (A.card : ℚ) ≠ 0 := by
    have : 0 < A.card := Finset.card_pos.2 ⟨S0, hS0A⟩
    exact_mod_cast this.ne'
  have hsum : ∑ S ∈ A, candidate S (Fin.last m) =
      coordinateAverage S0.card (Fin.last m) * (A.card : ℚ) := by
    unfold coordinateAverage
    rw [← hA]
    field_simp
  have hsplit := Finset.add_sum_erase A (fun S => candidate S (Fin.last m)) hS0A
  have hc0 : candidate S0 (Fin.last m) = ((2 ^ m : ℕ) : ℚ) / (p : ℚ) := by
    simp only [candidate, if_pos hl, mass_eq, Fin.val_last]
    rw [← hS0]; push_cast; ring
  have hgood : good p (candidate S0 (Fin.last m)) := by
    have : candidate S0 (Fin.last m) = coordinateAverage S0.card (Fin.last m) * (A.card : ℚ) +
        -(∑ S ∈ A.erase S0, candidate S (Fin.last m)) := by
      rw [← hsum, ← hsplit]; ring
    rw [this]
    apply good_add hp (good_mul hp hx' (good_nat hp _))
    apply good_neg
    apply good_sum hp
    intro S hS
    have hne : S ≠ S0 := Finset.ne_of_mem_erase hS
    unfold candidate
    split_ifs with hlS
    · have : (2 : ℚ) ^ (Fin.last m).val / (1 + mass S) = ((2 ^ m : ℕ) : ℚ) / ((1 + nm S : ℕ) : ℚ) := by
        rw [mass_eq]; push_cast; simp
      rw [this]
      apply good_frac hp
      intro hdvd
      have h1 := nm_lt S
      have h2 : 1 + nm S ≠ p := by
        intro h; apply hne; apply nm_inj; omega
      obtain ⟨c, hc⟩ := hdvd
      rcases c with _ | _ | c
      · omega
      · omega
      · have : p * (c + 1 + 1) ≥ p * 2 := Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ] at h1 hp2
        omega
    · simpa using good_nat hp 0
  rw [hc0] at hgood
  apply not_good hp (2 ^ m) _ hgood
  intro h
  have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
  have : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

open Nat in
lemma keyB (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have hsplit : (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) * ∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f x
      = centralBinom n := by
    rw [Finset.prod_range_mul_prod_Ico _ (by omega)]
    exact prod_pow_factorization_centralBinom n
  rw [← hsplit]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · have hle : ∀ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
        f x ≤ if (n < x ∧ x.Prime) then x else 1 := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      dsimp only [f]
      split_ifs with h
      · refine (pow_right_mono₀ h.2.one_lt.le ?_).trans (pow_one x).le
        apply Nat.factorization_choose_le_one
        have : n * n < x * x := Nat.mul_self_lt_mul_self h.1
        nlinarith
      · by_cases hx' : x ≤ n
        · rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hx' (by omega)]; simp
        · have : ¬ x.Prime := fun hp => h ⟨by omega, hp⟩
          rw [factorization_eq_zero_of_not_prime _ this]; simp
    refine (Finset.prod_le_prod' hle).trans (le_of_eq ?_)
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨⟨h3, by omega⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨by omega, by omega⟩, h1, h4⟩

lemma keyC (C d N0 : ℕ) : ∃ t, N0 ≤ t ∧
    3 * ((2 * t + 1) + (2 * t + 2) * 2 ^ (t + 1) + C * (2 * t + 3) ^ d * (2 * t + 2)) ≤
      2 ^ (2 * t + 2) := by
  set K : ℕ := 3 * (C + 2) * 5 ^ (d + 1) with hKdef
  have hKpos : (0 : ℝ) < K := by positivity
  have hK : (0 : ℝ) < 1 / K := by positivity
  obtain ⟨t, ht1, ht2⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt (d + 1)
    (one_lt_two (α := ℝ))).eventually (gt_mem_nhds hK)).and
    (Filter.eventually_ge_atTop (N0 + 1))).exists
  have hKt : K * t ^ (d + 1) < 2 ^ t := by
    have h2 : (0 : ℝ) < 2 ^ t := by positivity
    rw [div_lt_div_iff₀ h2 hKpos, one_mul] at ht1
    exact_mod_cast (by linarith : (K : ℝ) * (t : ℝ) ^ (d + 1) < 2 ^ t)
  refine ⟨t, by omega, ?_⟩
  set u := 2 * t + 3 with hu
  have hu5 : u ≤ 5 * t := by omega
  have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  have hud : u ≤ u ^ (d + 1) := Nat.le_self_pow (by omega) u
  set X := u ^ (d + 1) * 2 ^ (t + 1) with hX
  have hA : 2 * t + 1 ≤ X := by
    have : u ≤ X := by rw [hX]; nlinarith
    omega
  have hB : (2 * t + 2) * 2 ^ (t + 1) ≤ X := by
    rw [hX]; apply Nat.mul_le_mul_right; omega
  have hC : C * u ^ d * (2 * t + 2) ≤ C * X := by
    rw [hX, mul_assoc]
    apply Nat.mul_le_mul_left
    calc u ^ d * (2 * t + 2) ≤ u ^ d * u := Nat.mul_le_mul_left _ (by omega)
      _ = u ^ (d + 1) := by ring
      _ ≤ u ^ (d + 1) * 2 ^ (t + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  calc 3 * ((2 * t + 1) + (2 * t + 2) * 2 ^ (t + 1) + C * u ^ d * (2 * t + 2))
      ≤ 3 * (X + X + C * X) := by omega
    _ = 3 * (C + 2) * u ^ (d + 1) * 2 ^ (t + 1) := by rw [hX]; ring
    _ ≤ 3 * (C + 2) * (5 * t) ^ (d + 1) * 2 ^ (t + 1) := by gcongr
    _ = (K * t ^ (d + 1)) * 2 ^ (t + 1) := by rw [hKdef]; ring
    _ ≤ 2 ^ t * 2 ^ (t + 1) := Nat.mul_le_mul_right _ hKt.le
    _ ≤ 2 ^ (2 * t + 2) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma part2 (C d N0 : ℕ) : ∃ m ≥ N0, ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧
    C * (m + 2) ^ d < Nat.log2 ((coordinateAverage k (Fin.last m)).den) + 1 := by
  obtain ⟨t, ht, hineq⟩ := keyC C d (N0 + 2)
  refine ⟨2 * t + 1, by omega, ?_⟩
  by_contra hcon
  push Not at hcon
  set m := 2 * t + 1 with hm
  set E := C * (m + 2) ^ d with hE
  set n := 2 ^ m with hn
  have hden : ∀ k, 1 ≤ k → k ≤ m + 1 → (coordinateAverage k (Fin.last m)).den ≤ 2 ^ E := by
    intro k h1 h2
    have := Nat.lt_pow_succ_log_self one_lt_two (coordinateAverage k (Fin.last m)).den
    rw [← Nat.log2_eq_log_two] at this
    exact this.le.trans (Nat.pow_le_pow_right two_pos (hcon k h1 h2))
  set Pr := (Finset.Ioc n (2 * n)).filter Nat.Prime with hPr
  have hex : ∀ p ∈ Pr, ∃ S : Finset (Fin (m + 1)), Fin.last m ∈ S ∧ 1 + nm S = p := by
    intro p hp
    simp only [hPr, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨S, h1, h2⟩ := exists_S m (p - 1 - 2 ^ m) (by omega)
    exact ⟨S, h1, by omega⟩
  choose! Sf hSf1 hSf2 using hex
  have hmaps : ∀ p ∈ Pr, (Sf p).card ∈ Finset.Icc 1 (m + 1) := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨Finset.card_pos.2 ⟨_, hSf1 p hp⟩, ?_⟩
    have := Finset.card_le_univ (Sf p)
    simpa using this
  have hfib := Finset.prod_fiberwise_of_maps_to hmaps (fun p => p)
  have hPk : ∀ k ∈ Finset.Icc 1 (m + 1),
      ∏ p ∈ Pr with (Sf p).card = k, p ≤ 2 ^ E := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine le_trans (Nat.le_of_dvd (Rat.den_pos _) ?_) (hden k hk.1 hk.2)
    apply Finset.prod_primes_dvd
    · intro a ha
      simp only [Finset.mem_filter, hPr] at ha
      exact ha.1.2.prime
    · intro a ha
      simp only [Finset.mem_filter] at ha
      rw [← ha.2]
      have ha1 := ha.1
      simp only [hPr, Finset.mem_filter, Finset.mem_Ioc] at ha1
      exact keyA m a (by omega) ha1.2 ha1.1.1 (by rw [pow_succ]; omega) (Sf a) (hSf1 a ha.1)
        (hSf2 a ha.1)
  have hP : ∏ p ∈ Pr, p ≤ (2 ^ E) ^ (m + 1) := by
    rw [← hfib]
    refine (Finset.prod_le_pow_card _ _ _ hPk).trans (le_of_eq ?_)
    simp
  have hn4 : 4 ≤ n := by
    rw [hn, hm]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB := keyB n (by omega)
  have h4 := Nat.four_pow_lt_mul_centralBinom n hn4
  have h2n : 2 * n = 2 ^ (t + 1) * 2 ^ (t + 1) := by
    rw [hn, hm, ← pow_add, ← pow_succ']; congr 1; omega
  have hsq : Nat.sqrt (2 * n) = 2 ^ (t + 1) := by rw [h2n, Nat.sqrt_eq]
  have hmain : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 ^ E) ^ (m + 1)) :=
    lt_of_lt_of_le h4 (Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_left _ hP)))
  have hpow : 2 ^ (2 * n) < 2 ^ (m + (2 * t + 2) * 2 ^ (t + 1) + 2 * (2 * n / 3) + E * (m + 1)) := by
    have e1 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    have e2 : (4 : ℕ) ^ (2 * n / 3) = 2 ^ (2 * (2 * n / 3)) := by rw [pow_mul]; norm_num
    have e3 : (2 * n) ^ Nat.sqrt (2 * n) = 2 ^ ((2 * t + 2) * 2 ^ (t + 1)) := by
      rw [hsq, hn, ← pow_succ', pow_mul]
    rw [e1, e2, e3, ← pow_mul] at hmain
    rw [pow_add, pow_add, pow_add]
    calc 2 ^ (2 * n) < n * (2 ^ ((2 * t + 2) * 2 ^ (t + 1)) * 2 ^ (2 * (2 * n / 3)) * 2 ^ (E * (m + 1))) := hmain
      _ = _ := by rw [hn]; ring
  have hlt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hpow
  have hEm : E * (m + 1) = E * (2 * t + 2) := by
    rw [hm]
  have h2n' : 2 * n = 2 ^ (2 * t + 2) := by rw [hn, hm, ← pow_succ']
  rw [hEm] at hlt
  omega

end W268

theorem OMA.solution : type_of% @OMA.S_mo_184712.main := ⟨W268.part1, W268.part2⟩


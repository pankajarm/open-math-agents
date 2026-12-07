import OMAStatements.S_oeis_a285901
import Mathlib

namespace OMA.W277

open OMA.S_oeis_a285901

lemma le_rowLen (k l : ℕ) : l ≤ rowLen k ↔ l * (l + 1) ≤ 2 * k := by
  unfold rowLen
  have hs : 1 ≤ Nat.sqrt (8 * k + 1) := by
    rw [Nat.le_sqrt]; omega
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : l * 2 ≤ Nat.sqrt (8 * k + 1) - 1 ↔ 2 * l + 1 ≤ Nat.sqrt (8 * k + 1) := by omega
  rw [this, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

lemma tri (j : ℕ) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  rcases j with _ | j
  · simp
  · have : (j + 1) * (j + 1 + 1) = (j + 1) * (j + 1 - 1) + j * 2 + 2 := by
      simp; ring
    rw [this]; omega

lemma delta_eq (k j : ℕ) (hj1 : 1 ≤ j) (hj : j * (j + 1) ≤ 2 * k) :
    dyckDelta k j = if j ∣ k - j * (j - 1) / 2 then 1 else 0 := by
  have hc := tri j
  have hk : j * (j + 1) / 2 ≤ k := by omega
  unfold dyckDelta dyckStaircase
  generalize j * (j - 1) / 2 = c at *
  rw [if_neg (by omega)]
  by_cases h1 : k - 1 < j * (j + 1) / 2
  · rw [if_pos (Or.inr h1)]
    have : k - c = j := by omega
    rw [this, Nat.div_self (by omega)]
    simp
  · rw [if_neg (by omega)]
    have : k - c = (k - 1 - c) + 1 := by omega
    rw [this, Nat.succ_div]
    split_ifs <;> simp

lemma term_eq (k i : ℕ) (hi1 : 1 ≤ i) (hi : i * (i + 1) ≤ 2 * k) :
    (-1 : ℤ) ^ (i - 1) * dyckDelta k i =
      (if Odd i ∧ i ∣ k then 1 else 0) - (if ¬ Odd i ∧ i ∣ k - i * (i - 1) / 2 then 1 else 0) := by
  rw [delta_eq k i hi1 hi]
  have hc := tri i
  rcases Nat.even_or_odd i with he | ho
  · have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr he
    have hodd : Odd (i - 1) := by
      rcases he with ⟨t, rfl⟩; exact ⟨t - 1, by omega⟩
    rw [hodd.neg_one_pow]
    simp only [hno, false_and, if_false, not_false_eq_true, true_and]
    split_ifs <;> simp
  · have hev : Even (i - 1) := by
      rcases ho with ⟨t, rfl⟩; exact ⟨t, by omega⟩
    rw [hev.neg_one_pow]
    obtain ⟨t, rfl⟩ := ho
    have hc2 : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
      have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
        simp; ring
      rw [this]; omega
    rw [hc2]
    have hle : (2 * t + 1) * t ≤ k := by omega
    have key : (2 * t + 1) ∣ k ↔ (2 * t + 1) ∣ k - (2 * t + 1) * t := by
      conv_lhs => rw [show k = (2 * t + 1) * t + (k - (2 * t + 1) * t) by omega]
      exact Nat.dvd_add_right (dvd_mul_right _ _)
    have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
    simp only [hodd, true_and, not_true_eq_false, false_and, if_false, sub_zero, one_mul]
    exact if_congr key.symm rfl rfl

/-- odd-delta set -/
def O (k j : ℕ) : Finset ℕ := (Finset.Icc 1 j).filter (fun i => Odd i ∧ i ∣ k)

/-- even-delta set -/
def E (k j : ℕ) : Finset ℕ := (Finset.Icc 1 j).filter (fun i => ¬ Odd i ∧ i ∣ k - i * (i - 1) / 2)

lemma W_eq (k j : ℕ) (hj : j ≤ rowLen k) :
    srsWidth k j = ((O k j).card : ℤ) - (E k j).card := by
  unfold srsWidth O E
  have h : ∀ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (i - 1) * dyckDelta k i =
      (if Odd i ∧ i ∣ k then 1 else 0) - (if ¬ Odd i ∧ i ∣ k - i * (i - 1) / 2 then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact term_eq k i hi.1 ((le_rowLen k i).1 (le_trans hi.2 hj))
  rw [Finset.sum_congr rfl h]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

lemma even_struct (k i : ℕ) (hi1 : 1 ≤ i) (hi : i * (i + 1) ≤ 2 * k)
    (h : ¬ Odd i ∧ i ∣ k - i * (i - 1) / 2) :
    ∃ t q, i = 2 * t ∧ 1 ≤ t ∧ Odd q ∧ k = t * q := by
  obtain ⟨hno, hd⟩ := h
  rw [Nat.not_odd_iff_even] at hno
  obtain ⟨t, rfl⟩ := hno
  have hc := tri (t + t)
  have hc2 : (t + t) * (t + t - 1) / 2 = t * (2 * t - 1) := by
    have : (t + t) * (t + t - 1) = 2 * (t * (2 * t - 1)) := by
      rw [show t + t - 1 = 2 * t - 1 by omega]; ring
    rw [this]; omega
  rw [hc2] at hd hc
  obtain ⟨m, hm⟩ := hd
  refine ⟨t, 2 * m + 2 * t - 1, by ring, by omega, ⟨m + t - 1, by omega⟩, ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  have h2 : 2 * m + 2 * (s + 1) - 1 = 2 * m + 2 * s + 1 := by omega
  rw [h1] at hm hc
  rw [h2]
  have : (s + 1) * (2 * s + 1) ≤ k := by omega
  have hk : k = (s + 1) * (2 * s + 1) + (s + 1 + (s + 1)) * m := by omega
  rw [hk]; ring

lemma E_le_O (k j : ℕ) (hj : j ≤ rowLen k) : (E k j).card ≤ (O k j).card := by
  have hk0 : ∀ i ∈ E k j, ∃ t q, i = 2 * t ∧ 1 ≤ t ∧ Odd q ∧ k = t * q := by
    intro i hi
    unfold E at hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    exact even_struct k i hi.1.1 ((le_rowLen k i).1 (le_trans hi.1.2 hj)) hi.2
  have hv : ∀ i ∈ E k j, i.factorization 2 = k.factorization 2 + 1 := by
    intro i hi
    obtain ⟨t, q, rfl, ht, hq, rfl⟩ := hk0 i hi
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    rw [Nat.factorization_mul (by norm_num) (by omega),
      Nat.factorization_mul (by omega) hq0]
    simp only [Finsupp.add_apply]
    have hq2 : q.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h2 => by
        rw [← even_iff_two_dvd] at h2; exact (Nat.not_even_iff_odd.mpr hq) h2)
    rw [Nat.Prime.factorization_self Nat.prime_two, hq2]
    ring
  apply Finset.card_le_card_of_injOn (fun i => i / 2 ^ i.factorization 2)
  · intro i hi
    have hi' := hi
    obtain ⟨t, q, rfl, ht, hq, rfl⟩ := hk0 i hi
    unfold E at hi'
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi'
    rw [Finset.mem_coe]
    unfold O
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpos : 0 < (2 * t) / 2 ^ (2 * t).factorization 2 := Nat.ordCompl_pos 2 (by omega)
    have hle : (2 * t) / 2 ^ (2 * t).factorization 2 ≤ 2 * t := Nat.ordCompl_le _ _
    have hnd : ¬ 2 ∣ (2 * t) / 2 ^ (2 * t).factorization 2 :=
      Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hodd : Odd ((2 * t) / 2 ^ (2 * t).factorization 2) := by
      rw [Nat.odd_iff]; omega
    refine ⟨⟨hpos, le_trans hle hi'.1.2⟩, hodd, ?_⟩
    have hdv : (2 * t) / 2 ^ (2 * t).factorization 2 ∣ 2 * t := Nat.ordCompl_dvd _ _
    have hcop : Nat.Coprime ((2 * t) / 2 ^ (2 * t).factorization 2) 2 :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd))
    exact Dvd.dvd.mul_right (hcop.dvd_of_dvd_mul_left hdv) q
  · intro i1 hi1 i2 hi2 heq
    simp only at heq
    rw [Finset.mem_coe] at hi1 hi2
    have e1 := Nat.ordProj_mul_ordCompl_eq_self i1 2
    have e2 := Nat.ordProj_mul_ordCompl_eq_self i2 2
    rw [hv i1 hi1] at e1 heq
    rw [hv i2 hi2] at e2 heq
    rw [← e1, ← e2, heq]

lemma W_nonneg (k j : ℕ) (hj : j ≤ rowLen k) : 0 ≤ srsWidth k j := by
  rw [W_eq k j hj]
  have := E_le_O k j hj
  omega

lemma W_succ (k m : ℕ) :
    srsWidth k (m + 1) = srsWidth k m + (-1 : ℤ) ^ m * dyckDelta k (m + 1) := by
  unfold srsWidth
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

lemma W_step (k l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ rowLen k) :
    srsWidth k l = srsWidth k (l - 1) +
      ((if Odd l ∧ l ∣ k then 1 else 0) - (if ¬ Odd l ∧ l ∣ k - l * (l - 1) / 2 then 1 else 0)) := by
  rw [← term_eq k l hl1 ((le_rowLen k l).1 hl)]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [W_succ]
  simp

lemma layer_eq (k h : ℕ) (hh : 1 ≤ h) : layerSubparts k h =
    ((Finset.Icc 1 (rowLen k)).filter
      (fun l => srsWidth k (l - 1) < (h : ℤ) ∧ (h : ℤ) ≤ srsWidth k l)).card := by
  unfold layerSubparts
  have hW0 : srsWidth k 0 = 0 := by simp [srsWidth]
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7, h8⟩ := hp
    refine ⟨⟨h1, h2⟩, ?_, h6 p.1 ⟨le_refl _, h5⟩⟩
    rcases h7 with h7 | h7
    · rw [h7]; simp [hW0]; omega
    · exact h7
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, p5, p6, p7, p8⟩ := hp
    obtain ⟨⟨⟨q1, q2⟩, q3, q4⟩, q5, q6, q7, q8⟩ := hq
    have : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
      · exfalso
        rcases p8 with p8 | p8
        · omega
        · have := q6 (p.2 + 1) ⟨by omega, by omega⟩; omega
      · exact heq
      · exfalso
        rcases q8 with q8 | q8
        · omega
        · have := p6 (q.2 + 1) ⟨by omega, by omega⟩; omega
    exact Prod.ext hpq this
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hl
    let P : ℕ → Prop := fun r => ∀ j ∈ Finset.Icc l r, (h : ℤ) ≤ srsWidth k j
    have hPl : P l := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have : j = l := by omega
      rw [this]; exact l4
    refine ⟨(l, Nat.findGreatest P (rowLen k)), ?_, rfl⟩
    have hspec : P (Nat.findGreatest P (rowLen k)) := Nat.findGreatest_spec l2 hPl
    have hge : l ≤ Nat.findGreatest P (rowLen k) := Nat.le_findGreatest l2 hPl
    have hle : Nat.findGreatest P (rowLen k) ≤ rowLen k := Nat.findGreatest_le _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨l1, l2⟩, by omega, hle⟩, hge, fun j hj => hspec j (Finset.mem_Icc.2 hj), Or.inr l3, ?_⟩
    by_cases hR : Nat.findGreatest P (rowLen k) = rowLen k
    · exact Or.inl hR
    · right
      have hn : ¬ P (Nat.findGreatest P (rowLen k) + 1) :=
        Nat.findGreatest_is_greatest (n := rowLen k) (Nat.lt_succ_self _) (by omega)
      by_contra hc
      apply hn
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases hjr : j ≤ Nat.findGreatest P (rowLen k)
      · exact hspec j (Finset.mem_Icc.2 ⟨hj.1, hjr⟩)
      · have : j = Nat.findGreatest P (rowLen k) + 1 := by omega
        rw [this]; push Not at hc; exact hc

lemma per_l (k l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ rowLen k) :
    ((Finset.Icc 1 (maxWidth k)).filter
      (fun h : ℕ => srsWidth k (l - 1) < (h : ℤ) ∧ (h : ℤ) ≤ srsWidth k l)).card =
      if Odd l ∧ l ∣ k then 1 else 0 := by
  have hst := W_step k l hl1 hl
  have hnn := W_nonneg k (l - 1) (by omega)
  have hmax : (srsWidth k l).toNat ≤ maxWidth k := by
    unfold maxWidth
    exact Finset.le_sup (f := fun j => (srsWidth k j).toNat) (Finset.mem_Icc.2 ⟨hl1, hl⟩)
  by_cases hc : Odd l ∧ l ∣ k
  · have hc' : ¬ (¬ Odd l ∧ l ∣ k - l * (l - 1) / 2) := fun h => h.1 hc.1
    rw [if_pos hc]
    rw [if_pos hc, if_neg hc'] at hst
    rw [Finset.card_eq_one]
    refine ⟨(srsWidth k l).toNat, ?_⟩
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; omega
    · rintro rfl; refine ⟨⟨by omega, hmax⟩, by omega, by omega⟩
  · rw [if_neg hc]
    rw [if_neg hc] at hst
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _
    split_ifs at hst <;> omega

lemma octant_eq (k : ℕ) : octantSubparts k = (O k (rowLen k)).card := by
  unfold octantSubparts
  rw [Finset.sum_congr rfl (fun h hh => layer_eq k h (Finset.mem_Icc.1 hh).1)]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  unfold O
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_Icc] at hl
  rw [← Finset.card_filter]
  exact per_l k l hl.1 hl.2

lemma sum_cons (a l : ℕ) : 2 * (Finset.range l).sum (fun i => a + i) = 2 * l * a + l * (l - 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, mul_add,
    mul_comm 2 (Finset.sum _ _), Finset.sum_range_id_mul_two]
  simp; ring

lemma odd_eq (k : ℕ) : oddConsecPartitions k = (O k (rowLen k)).card := by
  unfold oddConsecPartitions O
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨a1, a2⟩, l1, l2⟩, ho, hs⟩ := hp
    have h2 := sum_cons p.1 p.2
    rw [hs] at h2
    obtain ⟨t, ht⟩ := ho
    have hk : k = p.2 * (p.1 + t) := by
      rw [ht] at h2 ⊢
      have : (2 * t + 1 - 1) = 2 * t := by omega
      rw [this] at h2
      nlinarith
    refine ⟨⟨l1, ?_⟩, ⟨t, ht⟩, ⟨p.1 + t, hk⟩⟩
    rw [le_rowLen, hk, ht]
    nlinarith
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    have h2 := sum_cons p.1 p.2
    have h3 := sum_cons q.1 q.2
    rw [hp.2.2] at h2
    rw [hq.2.2, ← hpq] at h3
    have : p.2 * p.1 = p.2 * q.1 := by nlinarith
    have : p.1 = q.1 := Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Prod.ext this hpq
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨l1, l2⟩, ⟨t, ht⟩, ⟨q, hq⟩⟩ := hl
    rw [le_rowLen] at l2
    have hqt : t + 1 ≤ q := by
      rw [hq, ht] at l2
      by_contra hcon
      push Not at hcon
      have : (2 * t + 1) * (2 * t + 1 + 1) > 2 * ((2 * t + 1) * q) := by
        have : 2 * q < 2 * t + 2 := by omega
        nlinarith
      omega
    refine ⟨(q - t, l), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hl0 : 1 ≤ l := l1
    have hkq : q ≤ k := by rw [hq]; nlinarith
    refine ⟨⟨⟨by omega, by omega⟩, l1, by nlinarith⟩, ⟨t, ht⟩, ?_⟩
    have h2 := sum_cons (q - t) l
    have : l - 1 = 2 * t := by omega
    rw [this] at h2
    have h4 : 2 * l * (q - t) + l * (2 * t) = 2 * k := by
      rw [hq]
      have : q - t + t = q := by omega
      calc 2 * l * (q - t) + l * (2 * t) = 2 * l * (q - t + t) := by ring
        _ = 2 * (l * q) := by rw [this]; ring
    omega

end OMA.W277

open OMA.S_oeis_a285901 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n _
  unfold a285901
  apply Finset.sum_congr rfl
  intro k _
  rw [OMA.W277.odd_eq, OMA.W277.octant_eq]

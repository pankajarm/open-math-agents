import OMAStatements.S_oeis_a120890
import Mathlib

namespace OMA.W224

open OMA.S_oeis_a120890

def fam (x p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (x / (2 * p ^ 2) - 1)) ×ˢ Finset.range ((p - 1) / 2)).image
    (fun kj => (p, 2 * p * kj.1 + 2 * kj.2 + 1))

lemma fam_card (x p : ℕ) (hp : 0 < p) :
    (fam x p).card = (x / (2 * p ^ 2) - 1) * ((p - 1) / 2) := by
  unfold fam
  rw [Finset.card_image_of_injOn, Finset.card_product, Nat.card_Icc, Finset.card_range]
  · congr 1
  rintro ⟨k, j⟩ hkj ⟨k', j'⟩ hkj' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc,
    Finset.coe_range, Set.mem_Iio] at hkj hkj'
  simp only [Prod.mk.injEq, true_and] at heq
  have hj : 2 * j + 1 < 2 * p := by omega
  have hj' : 2 * j' + 1 < 2 * p := by omega
  rcases lt_trichotomy k k' with h | h | h
  · have : 2 * p * (k + 1) ≤ 2 * p * k' := Nat.mul_le_mul_left _ h
    nlinarith
  · subst h
    simp only [Prod.mk.injEq, true_and]
    omega
  · have : 2 * p * (k' + 1) ≤ 2 * p * k := Nat.mul_le_mul_left _ h
    nlinarith

lemma fam_sub (x p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : fam x p ⊆ legsThrough true x := by
  intro de hde
  unfold fam at hde
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hde
  obtain ⟨⟨k, j⟩, ⟨⟨hk1, hk2⟩, hj⟩, rfl⟩ := hde
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hj2 : 2 * j + 1 < p := by omega
  have hkq : k + 1 ≤ x / (2 * p ^ 2) := by omega
  have hqx : 2 * p ^ 2 * (x / (2 * p ^ 2)) ≤ x := Nat.mul_div_le x (2 * p ^ 2)
  have hprod : p * (2 * p * k + 2 * j + 1) ≤ x := by
    have : p * (2 * p * k + 2 * j + 1) ≤ 2 * p ^ 2 * (k + 1) := by nlinarith
    have : 2 * p ^ 2 * (k + 1) ≤ 2 * p ^ 2 * (x / (2 * p ^ 2)) := Nat.mul_le_mul_left _ hkq
    omega
  have hcop : p.Coprime (2 * p * k + 2 * j + 1) := by
    rw [Nat.Coprime, show 2 * p * k + 2 * j + 1 = (2 * j + 1) + p * (2 * k) by ring,
      Nat.gcd_add_mul_left_right]
    have : ¬ p ∣ 2 * j + 1 := fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr this)).symm
  unfold legsThrough
  rw [Finset.mem_filter]
  simp only [leg, if_true]
  have he1 : 1 ≤ 2 * p * k + 2 * j + 1 := by omega
  have hpx : p ≤ x := by nlinarith
  have hex : 2 * p * k + 2 * j + 1 ≤ x := by nlinarith
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩, by omega, ?_, hpodd, ?_, hcop, hprod⟩
  swap
  · rw [show 2 * p * k + 2 * j + 1 = 2 * (p * k + j) + 1 by ring]; omega
  have : 2 * p * 1 ≤ 2 * p * k := Nat.mul_le_mul_left _ hk1
  omega

lemma fam_card_ge (x p : ℕ) (hp3 : 3 ≤ p) (hpo : p % 2 = 1) :
    (x : ℝ) / (6 * p) - 2 * p ≤ ((fam x p).card : ℝ) := by
  rw [fam_card x p (by omega)]
  set n := 2 * p ^ 2 with hn
  have hnpos : 0 < n := by positivity
  set q := x / n with hq
  have hxq : x < n * (q + 1) := by
    have := Nat.lt_div_mul_add (a := x) hnpos
    rw [hq]; nlinarith
  have hqr : (x : ℝ) / n - 1 < q := by
    have : (x : ℝ) < n * (q + 1) := by exact_mod_cast hxq
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [div_sub_one hn'.ne', div_lt_iff₀ hn']
    linarith
  have hK : (x : ℝ) / n - 2 ≤ ((q - 1 : ℕ) : ℝ) := by
    have : (q : ℝ) - 1 ≤ ((q - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    linarith
  have hm1 : (p : ℝ) / 3 ≤ (((p - 1) / 2 : ℕ) : ℝ) := by
    have h3 : p ≤ 3 * ((p - 1) / 2) := by omega
    have : (p : ℝ) ≤ 3 * (((p - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hm2 : (((p - 1) / 2 : ℕ) : ℝ) ≤ p := by
    exact_mod_cast (show (p - 1) / 2 ≤ p by omega)
  have hm0 : (0 : ℝ) ≤ (((p - 1) / 2 : ℕ) : ℝ) := by positivity
  set m : ℝ := (((p - 1) / 2 : ℕ) : ℝ)
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hnr : (n : ℝ) = 2 * (p : ℝ) ^ 2 := by rw [hn]; push_cast; ring
  push_cast
  have step1 : ((x : ℝ) / n - 2) * m ≤ ((q - 1 : ℕ) : ℝ) * m :=
    mul_le_mul_of_nonneg_right hK hm0
  have step2 : (x : ℝ) / n * (p / 3) ≤ (x : ℝ) / n * m :=
    mul_le_mul_of_nonneg_left hm1 (by positivity)
  have step3 : (x : ℝ) / n * (p / 3) = (x : ℝ) / (6 * p) := by
    rw [hnr]; field_simp; ring
  nlinarith

end OMA.W224

open OMA.W224 OMA.S_oeis_a120890 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a120890.main) := by
  intro h
  have h1 := h.1
  have hpi : (1 : ℝ) / 4 < 1 / Real.pi := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    rw [div_lt_div_iff₀ (by norm_num) this]
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.eventually (lt_mem_nhds hpi))
  have hns : ¬ Summable (fun p : Nat.Primes => (1 / p : ℝ)) := Nat.Primes.not_summable_one_div
  have hu : ∃ u : Finset Nat.Primes, (31 : ℝ) < ∑ p ∈ u, (1 / p : ℝ) := by
    by_contra hc
    push Not at hc
    exact hns (summable_of_sum_le (fun p => by positivity) hc)
  obtain ⟨u, hu⟩ := hu
  set u' := u.filter (fun p : Nat.Primes => (p : ℕ) ≠ 2)
  have hu' : (30 : ℝ) ≤ ∑ p ∈ u', (1 / p : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not u (fun p : Nat.Primes => (p : ℕ) ≠ 2)
      (fun p : Nat.Primes => (1 / p : ℝ))
    have h2 : ∑ p ∈ u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≠ 2), (1 / p : ℝ) ≤ 1 / 2 := by
      have hle : (u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≠ 2)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, not_not] at ha hb
        exact Subtype.ext (ha.2.trans hb.2.symm)
      calc ∑ p ∈ u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≠ 2), (1 / p : ℝ)
          = ∑ p ∈ u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≠ 2), (1 / 2 : ℝ) := by
            apply Finset.sum_congr rfl
            intro p hp
            simp only [Finset.mem_filter, not_not] at hp
            rw [hp.2]; norm_num
        _ = (u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≠ 2)).card * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (1 / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            exact_mod_cast hle
        _ = 1 / 2 := by norm_num
    linarith
  set B : ℕ := ∑ p ∈ u', 2 * (p : ℕ)
  set x : ℕ := N + B + 1
  set C := (legsThrough true x).card
  have hC : (u'.biUnion (fun p => fam x p)).card ≤ C := by
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨p, hp, hy⟩ := hy
    have hp2 : (p : ℕ) ≠ 2 := (Finset.mem_filter.mp hp).2
    exact fam_sub x p p.2 hp2 hy
  have hdisj : (u' : Set Nat.Primes).PairwiseDisjoint (fun p => fam x p) := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyp hyq
    unfold fam at hyp hyq
    simp only [Finset.mem_image] at hyp hyq
    obtain ⟨_, _, rfl⟩ := hyp
    obtain ⟨_, _, hh⟩ := hyq
    exact hpq (Subtype.ext (congrArg Prod.fst hh).symm)
  rw [Finset.card_biUnion hdisj] at hC
  have hCr : (x : ℝ) / 6 * ∑ p ∈ u', (1 / p : ℝ) - B ≤ C := by
    have hle : ∑ p ∈ u', ((x : ℝ) / (6 * p) - 2 * p) ≤ ∑ p ∈ u', ((fam x p).card : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : (p : ℕ) ≠ 2 := (Finset.mem_filter.mp hp).2
      have : 3 ≤ (p : ℕ) := by have := p.2.two_le; omega
      exact fam_card_ge x p this (Nat.odd_iff.mp (p.2.odd_of_ne_two hp2))
    have hB : (B : ℝ) = ∑ p ∈ u', (2 * (p : ℝ)) := by simp [B]
    have hs : ∑ p ∈ u', ((x : ℝ) / (6 * p) - 2 * p)
        = (x : ℝ) / 6 * ∑ p ∈ u', (1 / p : ℝ) - B := by
      rw [Finset.sum_sub_distrib, hB, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      field_simp
    have : (∑ p ∈ u', ((fam x p).card : ℝ)) ≤ C := by exact_mod_cast hC
    linarith
  have hxB : (B : ℝ) ≤ x := by simp only [x]; push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have h4 : (4 : ℝ) * x ≤ C := by nlinarith
  have hxpos : (1 : ℝ) ≤ x := by simp only [x]; push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N), (B.cast_nonneg : (0:ℝ) ≤ B)]
  have hCN : N ≤ C := by
    have : (N : ℝ) ≤ C := by
      have : (N : ℝ) ≤ x := by simp only [x]; push_cast; linarith [(B.cast_nonneg : (0:ℝ) ≤ B)]
      linarith
    exact_mod_cast this
  have key := hN C hCN
  have hnth : nthLeg true C ≤ x := Nat.sInf_le (le_refl C)
  have hCpos : (0 : ℝ) < C := by linarith
  rw [lt_div_iff₀ hCpos] at key
  have : (nthLeg true C : ℝ) ≤ x := by exact_mod_cast hnth
  linarith

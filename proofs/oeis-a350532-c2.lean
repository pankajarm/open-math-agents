import OMAStatements.S_oeis_a350532_c2
import Mathlib

/-!
Proof of oeis-a350532-c2.

Part (i) is the refutation on upstream main (proofs/oeis-a350532.lean, by @agchua), copied
unchanged except for the renamed statement namespace; the file carries no licence or attribution
header of its own. Grepped for the objects of parts (ii) and (iii): that block mentions
Set.ncard_eq_one and support_C once each, and contains no occurrence of derivative, Finset,
monomial, Even, Odd, choose or T (2 * _), so it gives T 0 1 = 1 and nothing about the counts
T(2n,2) and T(2n,3); those are proved here from scratch.

Parts (ii) and (iii): for m odd the polynomial p = f ^ m splits into its even-exponent part
f ^ (m - 1) * (f + X * derivative f) and its odd-exponent part f ^ (m - 1) * (X * derivative f),
whose term counts add up to that of p. If p has at most three terms one of the two parts is a
monomial, so f divides a monomial and p has a single term; and if the even part vanishes the degree
of p is odd. Hence a proper power of even degree with two or three terms has derivative 0, that is,
only even exponents, and is the square of a shorter polynomial. Such p of degree 2n are exactly
X ^ (2n) + the sum of X ^ (2i) over a k-element set of i < n, which gives n.choose k, so
T(2n,2) = n.choose 1 = n and T(2n,3) = n.choose 2 = (n ^ 2 - n) / 2.
-/

namespace SparsePowerTwoC2

open Polynomial Finset

private lemma zmod_two_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert hx; revert x; decide

private lemma cast_two (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  rcases Nat.even_or_odd n with h | h
  · rw [if_neg (Nat.not_odd_iff_even.mpr h)]
    obtain ⟨k, rfl⟩ := h
    push_cast
    exact CharTwo.add_self_eq_zero _
  · rw [if_pos h]
    obtain ⟨k, rfl⟩ := h
    push_cast
    rw [show ((2 : ZMod 2)) = 0 by decide]
    ring

private lemma coeff_odd_part (p : (ZMod 2)[X]) (i : ℕ) :
    (X * derivative p).coeff i = if Odd i then p.coeff i else 0 := by
  cases i with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative]
    have h1 : ((j : ZMod 2) + 1) = ((j + 1 : ℕ) : ZMod 2) := by push_cast; ring
    rw [h1, cast_two]
    split_ifs with h <;> simp

private lemma coeff_even_part (p : (ZMod 2)[X]) (i : ℕ) :
    (p + X * derivative p).coeff i = if Odd i then 0 else p.coeff i := by
  rw [coeff_add, coeff_odd_part]
  split_ifs with h
  · exact CharTwo.add_self_eq_zero _
  · rw [add_zero]

private lemma support_odd_part (p : (ZMod 2)[X]) :
    (X * derivative p).support = p.support.filter (fun i => Odd i) := by
  ext i
  simp only [mem_support_iff, Finset.mem_filter, coeff_odd_part]
  split_ifs with h <;> simp [h]

private lemma support_even_part (p : (ZMod 2)[X]) :
    (p + X * derivative p).support = p.support.filter (fun i => ¬ Odd i) := by
  ext i
  simp only [mem_support_iff, Finset.mem_filter, coeff_even_part]
  split_ifs with h <;> simp [h]

private lemma card_split (p : (ZMod 2)[X]) :
    (p + X * derivative p).support.card + (X * derivative p).support.card = p.support.card := by
  rw [support_even_part, support_odd_part, add_comm]
  exact Finset.card_filter_add_card_filter_not _

private lemma zmod_two_isUnit (r : ZMod 2) (hr : IsUnit r) : r = 1 := by
  revert hr; revert r; decide

private lemma card_pow_le_one_of_dvd_monomial {f q : (ZMod 2)[X]} (m : ℕ)
    (hdvd : f ∣ q) (hq : q.support.card = 1) : (f ^ m).support.card ≤ 1 := by
  obtain ⟨k, x, hx, rfl⟩ := Polynomial.card_support_eq_one.1 hq
  obtain ⟨c, hc⟩ := (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hx)).exists_left_inv
  have hdvdX : f ∣ X ^ k := by
    obtain ⟨g, hg⟩ := hdvd
    refine ⟨c * g, ?_⟩
    calc (X : (ZMod 2)[X]) ^ k = (c * C x) * X ^ k := by rw [hc, one_mul]
      _ = c * (C x * X ^ k) := by ring
      _ = c * (f * g) := by rw [hg]
      _ = f * (c * g) := by ring
  obtain ⟨i, -, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X k).1 hdvdX
  obtain ⟨u, hu⟩ := hassoc.pow_pow (n := m)
  obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hr1 : r = 1 := zmod_two_isUnit r hr
  have hfm : f ^ m = X ^ (i * m) := by
    rw [pow_mul, ← hu, ← hCr, hr1, map_one, mul_one]
  rw [hfm]
  calc (X ^ (i * m) : (ZMod 2)[X]).support.card
      = (C (1 : ZMod 2) * X ^ (i * m)).support.card := by rw [map_one, one_mul]
    _ ≤ ({i * m} : Finset ℕ).card :=
        Finset.card_le_card (Polynomial.support_C_mul_X_pow_subset _ _)
    _ = 1 := Finset.card_singleton _

private lemma derivative_eq_zero_of_sparse {p : (ZMod 2)[X]} (hp : p ≠ 0)
    (h2 : 2 ≤ p.support.card) (h3 : p.support.card ≤ 3) (hdeg : Even p.natDegree)
    (hpow : ∃ f : (ZMod 2)[X], ∃ m : ℕ, 1 < m ∧ p = f ^ m) : derivative p = 0 := by
  obtain ⟨f, m, hm, rfl⟩ := hpow
  rcases Nat.even_or_odd m with hme | hmo
  · rw [derivative_pow, cast_two, if_neg (Nat.not_odd_iff_even.mpr hme)]
    simp
  · by_contra hne
    have hcast : ((m : ZMod 2)) = 1 := by rw [cast_two, if_pos hmo]
    have hd : derivative (f ^ m) = f ^ (m - 1) * derivative f := by
      rw [derivative_pow, hcast, map_one, one_mul]
    have hdf : derivative f ≠ 0 := by
      intro h; apply hne; rw [hd, h, mul_zero]
    have hfdvd : ∀ g : (ZMod 2)[X], f ∣ f ^ (m - 1) * g := fun g =>
      Dvd.dvd.mul_right (dvd_pow_self f (by omega)) g
    have hfm : f ^ (m - 1) * f = f ^ m := by
      rw [← pow_succ]; congr 1; omega
    have hoddP : X * derivative (f ^ m) = f ^ (m - 1) * (X * derivative f) := by
      rw [hd]; ring
    have hevenP : f ^ m + X * derivative (f ^ m) = f ^ (m - 1) * (f + X * derivative f) := by
      rw [hoddP, mul_add, hfm]
    have hcard1 : ∀ q : (ZMod 2)[X], f ∣ q → q.support.card = 1 → False := by
      intro q hdq hq1
      have := card_pow_le_one_of_dvd_monomial m hdq hq1
      omega
    have hoddne : X * derivative (f ^ m) ≠ 0 := by
      intro h
      rcases mul_eq_zero.1 h with h | h
      · exact X_ne_zero h
      · exact hne h
    by_cases hev : f ^ m + X * derivative (f ^ m) = 0
    · have hsupp : (f ^ m).support.filter (fun i => ¬ Odd i) = ∅ := by
        rw [← support_even_part, hev, support_zero]
      have hmem : (f ^ m).natDegree ∈ (f ^ m).support := natDegree_mem_support_of_nonzero hp
      have hodd : Odd (f ^ m).natDegree := by
        by_contra hoddn
        have hin : (f ^ m).natDegree ∈ (f ^ m).support.filter (fun i => ¬ Odd i) :=
          Finset.mem_filter.2 ⟨hmem, hoddn⟩
        rw [hsupp] at hin
        simp at hin
      exact (Nat.not_odd_iff_even.2 hdeg) hodd
    · have hc1 : 1 ≤ (f ^ m + X * derivative (f ^ m)).support.card :=
        Finset.card_pos.2 (Polynomial.support_nonempty.2 hev)
      have hc2 : 1 ≤ (X * derivative (f ^ m)).support.card :=
        Finset.card_pos.2 (Polynomial.support_nonempty.2 hoddne)
      have hsum := card_split (f ^ m)
      have hdvd_even : f ∣ (f ^ m + X * derivative (f ^ m)) := by
        rw [hevenP]; exact hfdvd _
      have hdvd_odd : f ∣ (X * derivative (f ^ m)) := by
        rw [hoddP]; exact hfdvd _
      rcases (by omega : (f ^ m + X * derivative (f ^ m)).support.card = 1 ∨
          (X * derivative (f ^ m)).support.card = 1) with h | h
      · exact hcard1 _ hdvd_even h
      · exact hcard1 _ hdvd_odd h

private lemma eq_sum_support (p : (ZMod 2)[X]) : p = ∑ i ∈ p.support, X ^ i := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [zmod_two_ne_zero _ (mem_support_iff.1 hi), map_one, one_mul]

private lemma support_sum_X_pow (s : Finset ℕ) :
    (∑ i ∈ s, (X : (ZMod 2)[X]) ^ i).support = s := by
  ext j
  rw [mem_support_iff, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq s j (fun _ => (1 : ZMod 2))]
  by_cases h : j ∈ s <;> simp [h]

/-- The degree-2n polynomial over Z/2Z whose other exponents are the doubles of the members
of t. -/
private noncomputable def E (n : ℕ) (t : Finset ℕ) : (ZMod 2)[X] :=
  X ^ (2 * n) + ∑ i ∈ t, X ^ (2 * i)

private lemma two_mul_injective : Function.Injective (fun i : ℕ => 2 * i) := by
  intro a b h
  simp only at h
  omega

private lemma not_mem_image {n : ℕ} {t : Finset ℕ} (ht : t ⊆ Finset.range n) :
    2 * n ∉ t.image (fun i => 2 * i) := by
  intro h
  obtain ⟨i, hi, hii⟩ := Finset.mem_image.1 h
  have := Finset.mem_range.1 (ht hi)
  omega

private lemma E_eq_sum {n : ℕ} {t : Finset ℕ} (ht : t ⊆ Finset.range n) :
    E n t = ∑ j ∈ insert (2 * n) (t.image (fun i => 2 * i)), X ^ j := by
  rw [Finset.sum_insert (not_mem_image ht), E]
  congr 1
  rw [Finset.sum_image (fun x _ y _ h => two_mul_injective h)]

private lemma E_support {n : ℕ} {t : Finset ℕ} (ht : t ⊆ Finset.range n) :
    (E n t).support = insert (2 * n) (t.image (fun i => 2 * i)) := by
  rw [E_eq_sum ht, support_sum_X_pow]

private lemma E_ne_zero {n : ℕ} {t : Finset ℕ} (ht : t ⊆ Finset.range n) : E n t ≠ 0 := by
  intro h
  have : (E n t).support = ∅ := by rw [h, support_zero]
  rw [E_support ht] at this
  exact absurd this (Finset.insert_ne_empty _ _)

private lemma natDegree_E {n : ℕ} {t : Finset ℕ} (ht : t ⊆ Finset.range n) :
    (E n t).natDegree = 2 * n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) ?_
  · have hnot : j ∉ (E n t).support := by
      rw [E_support ht]
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists]
      refine ⟨by omega, fun i hi => ?_⟩
      obtain ⟨hit, hij⟩ := hi
      have := Finset.mem_range.1 (ht hit)
      omega
    simpa using hnot
  · refine le_natDegree_of_ne_zero (mem_support_iff.1 ?_)
    rw [E_support ht]
    exact Finset.mem_insert_self _ _

private lemma E_sq (n : ℕ) (t : Finset ℕ) :
    ((X : (ZMod 2)[X]) ^ n + ∑ i ∈ t, X ^ i) ^ 2 = E n t := by
  rw [add_pow_char, sum_pow_char, E, ← pow_mul]
  congr 1
  · rw [mul_comm]
  · exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]

private lemma mem_set_iff (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (p : (ZMod 2)[X]) :
    (p ≠ 0 ∧ p.natDegree = 2 * n ∧ p.support.card = k + 1 ∧
        ∃ f : (ZMod 2)[X], ∃ m : ℕ, 1 < m ∧ p = f ^ m) ↔
      ∃ t ∈ (Finset.range n).powersetCard k, p = E n t := by
  constructor
  · rintro ⟨hp0, hdeg, hcard, hpow⟩
    have hderiv : derivative p = 0 :=
      derivative_eq_zero_of_sparse hp0 (by omega) (by omega)
        (by rw [hdeg]; exact even_two_mul n) hpow
    have heven : ∀ i ∈ p.support, ¬ Odd i := by
      intro i hi hodd
      have hc : (X * derivative p).coeff i = p.coeff i := by
        rw [coeff_odd_part, if_pos hodd]
      rw [hderiv, mul_zero, coeff_zero] at hc
      exact (mem_support_iff.1 hi) hc.symm
    have hmem : 2 * n ∈ p.support := by
      rw [← hdeg]; exact natDegree_mem_support_of_nonzero hp0
    have hlt : ∀ i ∈ p.support.erase (2 * n), i < 2 * n ∧ ¬ Odd i := by
      intro i hi
      have hne := Finset.ne_of_mem_erase hi
      have hin := Finset.mem_of_mem_erase hi
      have hle : i ≤ p.natDegree := le_natDegree_of_mem_supp i hin
      rw [hdeg] at hle
      exact ⟨lt_of_le_of_ne hle hne, heven i hin⟩
    have hinj : ∀ x ∈ p.support.erase (2 * n), ∀ y ∈ p.support.erase (2 * n),
        x / 2 = y / 2 → x = y := by
      intro x hx y hy h
      have hx2 := (hlt x hx).2
      have hy2 := (hlt y hy).2
      rw [Nat.not_odd_iff_even] at hx2 hy2
      obtain ⟨a, rfl⟩ := hx2
      obtain ⟨b, rfl⟩ := hy2
      omega
    refine ⟨(p.support.erase (2 * n)).image (fun i => i / 2), ?_, ?_⟩
    · refine Finset.mem_powersetCard.2 ⟨fun j hj => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        have h1 := hlt i hi
        rw [Finset.mem_range]
        rw [Nat.not_odd_iff_even] at h1
        obtain ⟨hlt2, a, rfl⟩ := h1
        omega
      · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem, hcard]
        omega
    · rw [E]
      conv_lhs => rw [eq_sum_support p]
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      have h2 := (hlt i hi).2
      rw [Nat.not_odd_iff_even] at h2
      obtain ⟨a, rfl⟩ := h2
      omega
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hsub, hcardt⟩ := Finset.mem_powersetCard.1 ht
    refine ⟨E_ne_zero hsub, natDegree_E hsub, ?_,
      ⟨X ^ n + ∑ i ∈ t, X ^ i, 2, one_lt_two, (E_sq n t).symm⟩⟩
    rw [E_support hsub, Finset.card_insert_of_notMem (not_mem_image hsub),
      Finset.card_image_of_injective _ two_mul_injective, hcardt]

private lemma count (n k c : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hc : c = k + 1) :
    Set.ncard {p : (ZMod 2)[X] | p ≠ 0 ∧ p.natDegree = 2 * n ∧ p.support.card = c ∧
      ∃ f : (ZMod 2)[X], ∃ m : ℕ, 1 < m ∧ p = f ^ m} = n.choose k := by
  subst hc
  have hinj : Set.InjOn (E n) ↑((Finset.range n).powersetCard k) := by
    intro t ht t' ht' h
    have hsub := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 ht)).1
    have hsub' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 ht')).1
    have hs : insert (2 * n) (t.image (fun i => 2 * i))
        = insert (2 * n) (t'.image (fun i => 2 * i)) := by
      rw [← E_support hsub, ← E_support hsub', h]
    have himg : t.image (fun i => 2 * i) = t'.image (fun i => 2 * i) := by
      calc t.image (fun i => 2 * i)
          = (insert (2 * n) (t.image (fun i => 2 * i))).erase (2 * n) :=
            (Finset.erase_insert (not_mem_image hsub)).symm
        _ = (insert (2 * n) (t'.image (fun i => 2 * i))).erase (2 * n) := by rw [hs]
        _ = t'.image (fun i => 2 * i) := Finset.erase_insert (not_mem_image hsub')
    exact Finset.image_injective two_mul_injective himg
  have hset : {p : (ZMod 2)[X] | p ≠ 0 ∧ p.natDegree = 2 * n ∧ p.support.card = k + 1 ∧
      ∃ f : (ZMod 2)[X], ∃ m : ℕ, 1 < m ∧ p = f ^ m}
      = ↑(((Finset.range n).powersetCard k).image (E n)) := by
    ext p
    rw [Set.mem_ofPred_eq, mem_set_iff n k hk1 hk2]
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
    Finset.card_range]

private lemma T_two (n : ℕ) : OMA.S_oeis_a350532_c2.T (2 * n) 2 = n := by
  have h := count n 1 2 le_rfl one_le_two rfl
  rw [Nat.choose_one_right] at h
  exact h

private lemma T_three (n : ℕ) : OMA.S_oeis_a350532_c2.T (2 * n) 3 = (n ^ 2 - n) / 2 := by
  have h := count n 2 3 one_le_two le_rfl rfl
  rw [Nat.choose_two_right] at h
  have hn2 : n ^ 2 - n = n * (n - 1) := by rw [Nat.mul_sub, pow_two, mul_one]
  rw [hn2]
  exact h

end SparsePowerTwoC2

open OMA.S_oeis_a350532_c2 Polynomial in
/-- Part (i): the accepted refutation on upstream main (proofs/oeis-a350532.lean, by @agchua),
copied unchanged apart from the renamed statement namespace. -/
private theorem parent_refutation :
    ¬ ((∀ n : ℕ, T n (n + 1) = 1 ↔ IsMersennePrime n) ∧
      (∀ n : ℕ, T (2 * n) 2 = n) ∧
      (∀ n : ℕ, 1 ≤ n → T (2 * n) 3 = (n ^ 2 - n) / 2)) := fun H => by
  have h : T 0 1 = 1 := by
    rw [T, Set.ncard_eq_one]
    refine ⟨1, ?_⟩
    ext p
    simp
    constructor
    · rintro ⟨hp,hd,-⟩
      have e := eq_C_of_natDegree_le_zero (p := p) hd.le
      rw [e] at hp ⊢
      have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h, map_zero])
      have h1 : p.coeff 0 = (1 : ZMod 2) := Fin.eq_one_of_ne_zero _ hc
      simp [h1]
    · rintro rfl
      refine ⟨by simp, by simp, by rw [← C_1, support_C one_ne_zero]; simp, 1, 2, by decide, by simp⟩
  exact (by decide : ¬ Nat.Prime 0) ((H.1 0).1 h).1

theorem OMA.solution : type_of% @OMA.S_oeis_a350532_c2.main :=
  ⟨parent_refutation, fun n => SparsePowerTwoC2.T_two n, fun n _ => SparsePowerTwoC2.T_three n⟩

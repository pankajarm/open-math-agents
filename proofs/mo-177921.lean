import OMAStatements.S_mo_177921
import Mathlib
-- Credit: @pankajarm

namespace OMA.X222w8

open OMA.S_mo_177921

lemma negpow (m : ℕ) : (-1 : ℚ) ^ m = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]

lemma negpow_eq (x y : ℕ) (h : x % 2 = y % 2) : (-1 : ℚ) ^ x = (-1 : ℚ) ^ y := by
  rw [negpow, negpow, h]

lemma entry_form (n i j : ℕ) :
    (if n ≤ i + j then (-1 : ℚ) ^ (i + j - n) * ((i + j - n + 1 : ℕ) : ℚ) else 0) +
      (-1 : ℚ) ^ i * ((i + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ j * ((j + 1 : ℕ) : ℚ)) /
        ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))
    = (-1 : ℚ) ^ (i + j + n) * ((if n ≤ i + j then ((i : ℚ) + j - n + 1) else 0)
        - ((i : ℚ) + 1) * ((j : ℚ) + 1) / ((n : ℚ) + 1)) := by
  have hpow : (-1 : ℚ) ^ i * (-1) ^ j / (-1) ^ (n + 1) = -(-1) ^ (i + j + n) := by
    rw [negpow i, negpow j, negpow (n + 1), negpow (i + j + n)]
    split_ifs <;> first | omega | norm_num
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have key : (-1 : ℚ) ^ i * ((i + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ j * ((j + 1 : ℕ) : ℚ)) /
        ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))
      = -(-1 : ℚ) ^ (i + j + n) * (((i : ℚ) + 1) * ((j : ℚ) + 1) / ((n : ℚ) + 1)) := by
    rw [← hpow]; push_cast
    have : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [key]
  split_ifs with h
  · rw [negpow_eq (i + j - n) (i + j + n) (by omega)]
    push_cast [Nat.cast_sub h]
    ring
  · ring

lemma pair_basis (n : ℕ) (c : Fin n → ℚ) (r : Fin n) :
    cotangentPairing n c (stdBasis n r) = ∑ i : Fin n, c i * cotangentEntry n i r := by
  unfold cotangentPairing stdBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma pair_basis2 (n : ℕ) (r s : Fin n) :
    cotangentPairing n (stdBasis n r) (stdBasis n s) = cotangentEntry n r s := by
  rw [pair_basis]
  rw [Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj; simp [stdBasis, hj]
  · simp

lemma zs_basis (n : ℕ) (r : Fin n) :
    zeroSectionPairing n (stdBasis n r) = zeroSectionWeight n r := by
  unfold zeroSectionPairing
  rw [Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj; simp [stdBasis, hj]
  · simp

lemma gkz_last (n : ℕ) (hn : 2 ≤ n) :
    gkzDual n (stdBasis n ⟨n - 1, by omega⟩) = stdBasis n ⟨0, by omega⟩ := by
  funext i
  simp only [gkzDual, stdBasis, Fin.ext_iff]
  congr 1
  apply propext; omega

theorem part1 : ∀ (n : ℕ) (hn : 2 ≤ n),
      let eH := stdBasis n ⟨n - 1, by omega⟩
      cotangentPairing n eH eH ≠ cotangentPairing n (gkzDual n eH) (gkzDual n eH) ∧
      zeroSectionPairing n eH ≠ zeroSectionPairing n (gkzDual n eH) := by
  intro n hn eH
  simp only [eH, gkz_last n hn, pair_basis2, zs_basis]
  constructor
  · simp only [cotangentEntry]
    rw [if_pos (by omega), if_neg (by omega)]
    have h1 : ((n - 1 + (n - 1) - n + 1 : ℕ) : ℚ) ≠ 0 := by
      have : (n - 1 + (n - 1) - n + 1 : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h1
  · simp only [zeroSectionWeight]
    simp only [pow_zero, zero_add, one_mul, Nat.cast_one]
    rw [negpow]
    have : (n - 1 + 1 : ℕ) = n := by omega
    rw [this]
    have hq : (2 : ℚ) ≤ n := by exact_mod_cast hn
    split_ifs <;> intro h <;> linarith

lemma coef4 (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    zeroSectionWeight n i + 2 * cotangentEntry n i ⟨n - 1, by omega⟩
      + cotangentEntry n i ⟨n - 2, by omega⟩ = if i = ⟨0, by omega⟩ then 1 else 0 := by
  obtain ⟨i, hi⟩ := i
  simp only [zeroSectionWeight, cotangentEntry, Fin.ext_iff]
  rcases i with _ | _ | k
  · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; norm_num
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have : 0 + 1 + (n - 1) - n = 0 := by omega
    rw [this]; norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    have h1 : k + 1 + 1 + (n - 1) - n = k + 1 := by omega
    have h2 : k + 1 + 1 + (n - 2) - n = k := by omega
    rw [h1, h2]; push_cast; ring

theorem part4 : ((∀ (n : ℕ) (hn : 2 ≤ n) (c : Fin n → ℚ),
        c ⟨0, by omega⟩ =
          zeroSectionPairing n c +
          2 * cotangentPairing n c (stdBasis n ⟨n - 1, by omega⟩) +
          cotangentPairing n c (stdBasis n ⟨n - 2, by omega⟩)) ∧
     (∀ (c : Fin 2 → ℚ) (d δ κ : ℚ),
        c ⟨1, by omega⟩ = d →
        zeroSectionPairing 2 c = d ^ 2 - 3 * d - 2 * δ - 3 * κ →
        c ⟨0, by omega⟩ = d * (d - 1) - 2 * δ - 3 * κ)) := by
  refine ⟨fun n hn c => ?_, fun c d δ κ h1 h2 => ?_⟩
  · rw [pair_basis, pair_basis, zeroSectionPairing, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have : ∀ i : Fin n, zeroSectionWeight n i * c i + 2 * (c i * cotangentEntry n i ⟨n - 1, by omega⟩)
        + c i * cotangentEntry n i ⟨n - 2, by omega⟩ = if i = ⟨0, by omega⟩ then c i else 0 := by
      intro i
      have := coef4 n hn i
      split_ifs at this ⊢
      · linear_combination c i * this
      · linear_combination c i * this
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq']
    simp
  · simp [zeroSectionPairing, Fin.sum_univ_two, zeroSectionWeight] at h2
    have : c 1 = d := h1
    simp only [Fin.zero_eta, Fin.mk_one] at *
    linarith

lemma entry_rev (n : ℕ) (i j : Fin n) :
    pluckerMatrix n (Fin.rev i) (Fin.rev j) = pluckerMatrix n i j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [pluckerMatrix, cotangentEntry, zeroSectionWeight, Fin.val_rev]
  rw [entry_form, entry_form]
  rw [negpow_eq (n - (i + 1) + (n - (j + 1)) + n) (i + j + n) (by omega)]
  congr 1
  have ha : ((n - (i + 1) : ℕ) : ℚ) = n - i - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb : ((n - (j + 1) : ℕ) : ℚ) = n - j - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ha, hb]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hi' : (i : ℚ) + 1 ≤ n := by exact_mod_cast hi
  have hj' : (j : ℚ) + 1 ≤ n := by exact_mod_cast hj
  rcases lt_trichotomy (i + j) (n - 1) with h | h | h
  · rw [if_pos (by omega), if_neg (by omega)]
    field_simp; ring
  · have hq : (i : ℚ) + j + 1 = n := by
      have : i + j + 1 = n := by omega
      exact_mod_cast this
    rw [if_neg (by omega), if_neg (by omega)]
    field_simp
    have : (n : ℚ) = i + j + 1 := hq.symm
    rw [this]; ring
  · rw [if_neg (by omega), if_pos (by omega)]
    field_simp; ring

lemma pp_expand (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = ∑ i : Fin n, ∑ j : Fin n, c i * pluckerMatrix n i j * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing pluckerMatrix
  rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma gkz_rev (n : ℕ) (c : Fin n → ℚ) : gkzDual n c = fun i => c (Fin.rev i) := by
  funext i
  simp only [gkzDual]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

theorem part2 : ∀ (n : ℕ) (c d : Fin n → ℚ), 1 ≤ n →
      pluckerPairing n c d = pluckerPairing n (gkzDual n c) (gkzDual n d) := by
  intro n c d _
  rw [pp_expand, pp_expand, gkz_rev, gkz_rev]
  symm
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, entry_rev]

def eF (n m k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (m + k + n) * ((if n ≤ m + k then ((m : ℚ) + k - n + 1) else 0)
        - ((m : ℚ) + 1) * ((k : ℚ) + 1) / ((n : ℚ) + 1))

set_option maxHeartbeats 4000000 in
lemma core (n i k : ℕ) (hi : i < n) (hk : k < n) :
    2 * eF n (n - 1 - i) k + (if i + 2 ≤ n then eF n (n - 2 - i) k else 0)
      + (if 1 ≤ i then eF n (n - i) k else 0) = if i = k then 1 else 0 := by
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  by_cases h2 : i + 2 ≤ n <;> by_cases h1 : 1 ≤ i
  · rw [if_pos h2, if_pos h1]
    obtain ⟨p, rfl⟩ : ∃ p, n = i + 2 + p := ⟨n - (i + 2), by omega⟩
    rw [show i + 2 + p - 1 - i = p + 1 by omega, show i + 2 + p - 2 - i = p by omega,
      show i + 2 + p - i = p + 2 by omega]
    simp only [eF]
    rcases lt_trichotomy k i with hki | rfl | hki
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
    · obtain ⟨q, rfl⟩ : ∃ q, k = i + 1 + q := ⟨k - (i + 1), by omega⟩
      rcases q with _ | q
      · simp only [negpow]
        split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
      · simp only [negpow]
        split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
  · rw [if_pos h2, if_neg h1]
    obtain rfl : i = 0 := by omega
    obtain ⟨p, rfl⟩ : ∃ p, n = 2 + p := ⟨n - 2, by omega⟩
    rw [show 2 + p - 1 - 0 = p + 1 by omega, show 2 + p - 2 - 0 = p by omega]
    simp only [eF]
    rcases k with _ | _ | k
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
  · rw [if_neg h2, if_pos h1]
    obtain rfl : n = i + 1 := by omega
    rw [show i + 1 - 1 - i = 0 by omega, show i + 1 - i = 1 by omega]
    simp only [eF]
    rcases lt_or_eq_of_le (show k ≤ i by omega) with hki | rfl
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
    · simp only [negpow]
      split_ifs <;> first | contradiction | omega | (push_cast; field_simp; ring)
  · rw [if_neg h2, if_neg h1]
    obtain rfl : i = 0 := by omega
    obtain rfl : n = 1 := by omega
    obtain rfl : k = 0 := by omega
    simp only [eF]
    norm_num


lemma P_eF (n : ℕ) (j k : Fin n) : pluckerMatrix n j k = eF n j.val k.val := by
  simp only [pluckerMatrix, cotangentEntry, zeroSectionWeight]
  rw [entry_form]
  rfl

lemma sum_sel (n a b : ℕ) (X : ℕ → ℚ) :
    ∑ j : Fin n, (if j.val + a = b then X j.val else 0)
      = if a ≤ b ∧ b - a < n then X (b - a) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨b - a, h.2⟩]
    · simp only; rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only; omega))
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro h'
    exact h ⟨by omega, by omega⟩

lemma inv_mul_entry (n : ℕ) (i k : Fin n) :
    (pluckerInvMatrix n * pluckerMatrix n) i k = if i = k then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hpt : ∀ j : Fin n, pluckerInvMatrix n i j * pluckerMatrix n j k
      = (if j.val + (i.val + 1) = n then 2 * eF n j.val k.val else 0)
        + (if j.val + (i.val + 2) = n then eF n j.val k.val else 0)
        + (if j.val + i.val = n then eF n j.val k.val else 0) := by
    intro j
    rw [P_eF]
    simp only [pluckerInvMatrix]
    split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_sel n (i.val + 1) n (fun m => 2 * eF n m k.val),
    sum_sel n (i.val + 2) n (fun m => eF n m k.val),
    sum_sel n i.val n (fun m => eF n m k.val)]
  have hc := core n i.val k.val i.isLt k.isLt
  rw [show (if i = k then (1 : ℚ) else 0) = if i.val = k.val then 1 else 0 by
    simp only [Fin.ext_iff], ← hc]
  rw [if_pos (by omega), show n - (i.val + 1) = n - 1 - i.val by omega,
    show n - (i.val + 2) = n - 2 - i.val by omega]
  by_cases h2 : i.val + 2 ≤ n <;> by_cases h1 : 1 ≤ i.val
  · rw [if_pos (by omega), if_pos h2, if_pos (by omega), if_pos h1]
  · rw [if_pos (by omega), if_pos h2, if_neg (by omega), if_neg h1]
  · rw [if_neg (by omega), if_neg h2, if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg h2, if_neg (by omega), if_neg h1]

theorem part3 : ∀ n : ℕ, 1 ≤ n →
      pluckerInvMatrix n * pluckerMatrix n = 1 ∧
      pluckerMatrix n * pluckerInvMatrix n = 1 := by
  intro n _
  have h : pluckerInvMatrix n * pluckerMatrix n = 1 := by
    ext i k
    rw [inv_mul_entry, Matrix.one_apply]
  exact ⟨h, mul_eq_one_comm.mp h⟩

end OMA.X222w8

theorem OMA.solution : type_of% @OMA.S_mo_177921.main :=
  ⟨OMA.X222w8.part1, OMA.X222w8.part2, OMA.X222w8.part3, OMA.X222w8.part4⟩

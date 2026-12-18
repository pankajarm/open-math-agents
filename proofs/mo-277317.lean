import OMAStatements.S_mo_277317
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

namespace OMA.S_mo_277317_Proof

open OMA.S_mo_277317

private def rf2ToAddCommGroup (R : CommRingF2) : AddCommGroup R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Neg R.Carrier := ⟨id⟩
  { add_assoc := R.add_assoc
    add_comm := R.add_comm
    zero_add := R.zero_add
    add_zero := R.add_zero
    neg_add_cancel := R.add_self
    nsmul := nsmulRec
    zsmul := zsmulRec }

private lemma mul_zero_R (R : CommRingF2) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

private lemma sumUpToR_eq_finset (R : CommRingF2) (F : Nat → R.Carrier) (n : Nat) :
    letI : AddCommGroup R.Carrier := rf2ToAddCommGroup R
    sumUpToR R F n = ∑ k ∈ Finset.range (n + 1), F k := by
  letI : AddCommGroup R.Carrier := rf2ToAddCommGroup R
  induction n with
  | zero => simp [sumUpToR]
  | succ n ih =>
    simp only [sumUpToR, Finset.sum_range_succ, ih]
    rfl

private lemma sumUpToR_zero (R : CommRingF2) (F : Nat → R.Carrier) (n : Nat)
    (hF : ∀ k, k ≤ n → F k = R.zero) : sumUpToR R F n = R.zero := by
  induction n with
  | zero => exact hF 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpToR, ih (fun k hk => hF k (by omega)), hF (n + 1) (Nat.le_refl _), R.add_zero]

private lemma part1 (R : CommRingF2) (p : Nat → R.Carrier) (k : Nat) :
    polyMul R p p (2 * k + 1) = R.zero ∧
    polyMul R p p (2 * k) = R.mul (p k) (p k) := by
  letI : AddCommGroup R.Carrier := rf2ToAddCommGroup R
  have hadd_self : ∀ x : R.Carrier, x + x = 0 := R.add_self
  constructor
  · rw [polyMul, sumUpToR_eq_finset]
    have hsplit : (∑ j ∈ Finset.range (2 * k + 2), R.mul (p j) (p (2 * k + 1 - j))) =
        (∑ j ∈ Finset.range (k + 1), R.mul (p j) (p (2 * k + 1 - j))) +
        (∑ j ∈ Finset.range (k + 1), R.mul (p (k + 1 + j)) (p (2 * k + 1 - (k + 1 + j)))) := by
      rw [← Finset.sum_range_add, show k + 1 + (k + 1) = 2 * k + 2 by omega]
    rw [hsplit]
    have hrev : (∑ j ∈ Finset.range (k + 1), R.mul (p (k + 1 + j)) (p (2 * k + 1 - (k + 1 + j)))) =
        ∑ j ∈ Finset.range (k + 1), R.mul (p j) (p (2 * k + 1 - j)) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 : k + 1 + (k + 1 - 1 - j) = 2 * k + 1 - j := by omega
      have h2 : 2 * k + 1 - (2 * k + 1 - j) = j := by omega
      rw [h1, h2, R.mul_comm]
    rw [hrev]
    exact hadd_self _
  · rw [polyMul, sumUpToR_eq_finset]
    have hsplit : (∑ j ∈ Finset.range (2 * k + 1), R.mul (p j) (p (2 * k - j))) =
        (∑ j ∈ Finset.range k, R.mul (p j) (p (2 * k - j))) +
        R.mul (p k) (p (2 * k - k)) +
        (∑ j ∈ Finset.range k, R.mul (p (k + 1 + j)) (p (2 * k - (k + 1 + j)))) := by
      have h1 : (∑ j ∈ Finset.range (2 * k + 1), R.mul (p j) (p (2 * k - j))) =
          (∑ j ∈ Finset.range (k + 1), R.mul (p j) (p (2 * k - j))) +
          (∑ j ∈ Finset.range k, R.mul (p (k + 1 + j)) (p (2 * k - (k + 1 + j)))) := by
        rw [← Finset.sum_range_add, show k + 1 + k = 2 * k + 1 by omega]
      rw [h1, Finset.sum_range_succ]
    rw [hsplit]
    have hrev : (∑ j ∈ Finset.range k, R.mul (p (k + 1 + j)) (p (2 * k - (k + 1 + j)))) =
        ∑ j ∈ Finset.range k, R.mul (p j) (p (2 * k - j)) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 : k + 1 + (k - 1 - j) = 2 * k - j := by omega
      have h2 : 2 * k - (2 * k - j) = j := by omega
      rw [h1, h2, R.mul_comm]
    rw [hrev, show 2 * k - k = k by omega]
    let S := ∑ j ∈ Finset.range k, R.mul (p j) (p (2 * k - j))
    calc
      S + R.mul (p k) (p k) + S = (S + S) + R.mul (p k) (p k) := by abel
      _ = 0 + R.mul (p k) (p k) := by rw [hadd_self]
      _ = R.mul (p k) (p k) := zero_add _

private lemma part2 (R : CommRingF2) (xs : List R.Carrier) :
    ∀ d : Nat, ¬ IsPow2 d → moorePoly R xs d = R.zero := by
  induction xs with
  | nil =>
    intro d hd
    simp only [moorePoly]
    split
    · rename_i h1; exact absurd ⟨0, h1⟩ hd
    · rfl
  | cons a xs ih =>
    intro d hd
    simp only [moorePoly, polyAdd, polyScale]
    have h2 : moorePoly R xs d = R.zero := ih d hd
    rw [h2, mul_zero_R, R.add_zero]
    by_cases hmod : d % 2 = 0
    · have hd2 : d = 2 * (d / 2) := by omega
      rw [hd2, (part1 R (moorePoly R xs) (d / 2)).2]
      have hk : ¬ IsPow2 (d / 2) := by
        rintro ⟨j, hj⟩
        apply hd
        exact ⟨j + 1, by rw [pow_succ]; omega⟩
      rw [ih (d / 2) hk, R.zero_mul]
    · have hd2 : d = 2 * (d / 2) + 1 := by omega
      rw [hd2]
      exact (part1 R (moorePoly R xs) (d / 2)).1

private lemma not_isPow2_between {a m : Nat} (h1 : 2 ^ a < m) (h2 : m < 2 ^ (a + 1)) :
    ¬ IsPow2 m := by
  rintro ⟨j, rfl⟩
  by_cases hj : j ≤ a
  · have : 2 ^ j ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hj
    omega
  · have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma part3 (R : CommRingF2) (r : Nat) (xs : List R.Carrier) (hlen : xs.length = r + 1) :
    (∀ i : Nat, 0 < i → i < 2 ^ r → swBlock R xs i = R.zero) ∧
    (2 ≤ r → ∀ i : Nat, 2 ^ r < i → i < 2 ^ r + 2 ^ (r - 1) → swBlock R xs i = R.zero) := by
  constructor
  · intro i hi0 hir
    rw [swBlock, hlen]
    apply part2 R xs
    apply not_isPow2_between (a := r)
    · rw [pow_succ]; omega
    · omega
  · intro hr i hlo hhi
    rw [swBlock, hlen]
    apply part2 R xs
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hhi
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; omega
    have h2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, h1]; omega
    apply not_isPow2_between (a := m)
    · omega
    · omega

private lemma part4_vanish (R : CommRingF2) (r : Nat) (hr : 2 ≤ r)
    (blocks : List (List R.Carrier)) (hlen : ∀ xs ∈ blocks, xs.length = r + 1) :
    (∀ i : Nat, 0 < i → i < 2 ^ r → whitneyProd R (blocks.map (swBlock R)) i = R.zero) ∧
    (∀ i : Nat, 2 ^ r < i → i < 2 ^ r + 2 ^ (r - 1) →
      whitneyProd R (blocks.map (swBlock R)) i = R.zero) := by
  induction blocks with
  | nil =>
    constructor
    · intro i hi0 _; simp [whitneyProd, show i ≠ 0 by omega]
    · intro i hlo _
      have : 0 < 2 ^ r := Nat.pow_pos (by omega)
      simp [whitneyProd, show i ≠ 0 by omega]
  | cons xs rest ih =>
    have hxs := part3 R r xs (hlen xs (List.mem_cons_self ..))
    have hrest := ih (fun ys hys => hlen ys (List.mem_cons_of_mem xs hys))
    simp only [List.map_cons, whitneyProd, polyMul]
    constructor
    · intro i hi0 hir
      apply sumUpToR_zero
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.sub_zero, hrest.1 i hi0 hir, mul_zero_R]
      · rw [hxs.1 k (by omega) (by omega), R.zero_mul]
    · intro i hlo hhi
      apply sumUpToR_zero
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.sub_zero, hrest.2 i hlo hhi, mul_zero_R]
      · by_cases hkr : k < 2 ^ r
        · rw [hxs.1 k (by omega) hkr, R.zero_mul]
        · by_cases hkeq : k = 2 ^ r
          · subst hkeq
            have h2r : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
            rw [hrest.1 (i - 2 ^ r) (by omega) (by omega), mul_zero_R]
          · rw [hxs.2 hr k (by omega) (by omega), R.zero_mul]

end OMA.S_mo_277317_Proof

theorem OMA.solution : type_of% @OMA.S_mo_277317.main := by
  open OMA.S_mo_277317 OMA.S_mo_277317_Proof in
  refine ⟨part1, part2, part3, ?_⟩
  intro R r hr blocks hlen i hlo hhi
  have hv := (part4_vanish R r hr blocks hlen).2 i hlo hhi
  refine ⟨hv, ?_⟩
  intro HX zX fstar hinj hz wE hwE
  exact hinj wE zX (by rw [hwE, hv, hz])

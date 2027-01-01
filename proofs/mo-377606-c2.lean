import OMAStatements.S_mo_377606_c2
import Mathlib

namespace P377606
open OMA.S_mo_377606_c2 Finset

def H (m r k : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), (-1) ^ (k - i) * ((r - i).choose (k - i) : ℤ) * ((m + r).choose i : ℤ)

lemma H_base (r k : ℕ) : H 0 r k = Nat.multichoose 0 k := by
  have e : H 0 r k = (-1) ^ k * (r.choose k : ℤ) * ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : ℤ) := by
    rw [H, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by have := mem_range.1 hi; omega
    have h := Nat.choose_mul (n := r) hi
    have h' : (r.choose k : ℤ) * k.choose i = r.choose i * (r - i).choose (k - i) := by exact_mod_cast h
    have s : (-1 : ℤ) ^ k = (-1) ^ (k - i) * (-1) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
    have s2 : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    rw [s, zero_add]
    linear_combination (-(-1) ^ (k - i)) * h' - (-1) ^ (k - i) * r.choose k * k.choose i * s2
  rw [e, Int.alternating_sum_range_choose]
  cases k <;> simp

lemma H_rec (m r k : ℕ) : H (m + 1) (r + 1) (k + 1) = H m (r + 1) (k + 1) + H (m + 1) r k := by
  have e : H (m + 1) (r + 1) (k + 1) - H m (r + 1) (k + 1) = H (m + 1) r k := by
    rw [H, H, ← sum_sub_distrib, sum_range_succ', H]
    simp only [Nat.choose_zero_right, sub_self, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [show m + 1 + (r + 1) = (m + (r + 1)) + 1 by ring, Nat.choose_succ_succ,
      Nat.add_sub_add_right, Nat.add_sub_add_right, show m + (r + 1) = m + 1 + r by ring]
    push_cast; ring
  linarith

lemma H_eq (m : ℕ) : ∀ r k, k ≤ r → H m r k = Nat.multichoose m k := by
  induction m with
  | zero => intro r k _; exact H_base r k
  | succ m ih =>
    intro r
    induction r with
    | zero => intro k hk; obtain rfl : k = 0 := by omega
              simp [H]
    | succ r ihr =>
      intro k hk
      cases k with
      | zero => simp [H]
      | succ k =>
        rw [H_rec, ih _ _ hk, ihr k (by omega), Nat.multichoose_succ_succ]; push_cast; ring

section
variable {α : Type} [Fintype α] {M : Matroid α} {r : ℕ}

lemma rk_eq (hr : r ≤ Fintype.card α) (h : IsUniform M r) : rk M = r := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have h1 : B.encard ≤ r := (h.2 B).1 hB.indep
  have h2 : (r : ℕ∞) ≤ B.encard := by
    by_contra hlt
    push Not at hlt
    have hne : B ≠ Set.univ := by
      rintro rfl
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at hlt
      exact absurd (by exact_mod_cast hlt : Fintype.card α < r) (by omega)
    obtain ⟨e, he⟩ := (Set.ne_univ_iff_exists_notMem B).1 hne
    have : M.Indep (insert e B) := (h.2 _).2 (by
      rw [Set.encard_insert_of_notMem he]; exact Order.add_one_le_of_lt hlt)
    have := hB.eq_of_subset_indep this (Set.subset_insert _ _)
    exact he (this ▸ Set.mem_insert _ _)
  rw [rk, ← hB.encard_eq_eRank, le_antisymm h1 h2]; simp

lemma fVec_eq (h : IsUniform M r) {k : ℕ} (hk : k ≤ r) : fVec M k = (Fintype.card α).choose k := by
  have e : {I : Finset α | M.Indep (I : Set α) ∧ I.card = k} =
      (Finset.powersetCard k Finset.univ : Finset (Finset α)) := by
    ext I
    have : M.Indep (I : Set α) ↔ I.card ≤ r := by
      rw [h.2, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    simp only [Set.mem_ofPred_eq, mem_coe, mem_powersetCard, subset_univ, true_and, this]
    omega
  have c := congrArg Set.ncard e
  rw [Set.ncard_coe_finset, card_powersetCard, card_univ] at c
  rw [← c]; rfl

end

end P377606

open P377606 OMA.S_mo_377606_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_377606_c2.main := by
  refine ⟨fun α _ M r hr h => ⟨rk_eq hr h, ?_⟩, fun n r _ => ?_⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hr
    have hh : ∀ k ≤ r, hVec M k = Nat.multichoose m k := by
      intro k hk
      rw [← H_eq m r k hk, hVec, H, rk_eq hr h]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [fVec_eq h (by have := Finset.mem_range.1 hi; omega), hm]
    rw [Stanley, rk_eq hr h]
    have fin : ∀ k, {a : Fin m →₀ ℕ | a.degree = k} =
        (Finset.univ.finsuppAntidiag k : Finset (Fin m →₀ ℕ)) := by
      intro k; ext a
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    refine ⟨m, {a | a.degree ≤ r}, ?_, ⟨0, by simp⟩, ?_, ?_, fun a ha => ha, ?_⟩
    · have : {a : Fin m →₀ ℕ | a.degree ≤ r} = ⋃ k ∈ Finset.range (r + 1), {a | a.degree = k} := by
        ext a; simp [Nat.lt_succ_iff]
      rw [this]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => by rw [fin]; exact Finset.finite_toSet _
    · intro a b hba ha
      exact (Finsupp.degree_mono hba).trans ha
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · refine ⟨0, fun a _ => ?_⟩
        rw [Subsingleton.elim a 0]; exact map_zero Finsupp.degree
      · refine ⟨r, fun a ha => le_antisymm ha.1 ?_⟩
        by_contra hlt
        have hb : (a + Finsupp.single (⟨0, hm0⟩ : Fin m) 1).degree ≤ r := by
          rw [map_add, Finsupp.degree_single]; omega
        have := ha.2 (y := a + Finsupp.single (⟨0, hm0⟩ : Fin m) 1) hb (by simp)
        have := Finsupp.degree_mono this
        rw [map_add, Finsupp.degree_single] at this; omega
    · intro k hk
      rw [hh k hk]
      have e : {a : Fin m →₀ ℕ | a ∈ {a : Fin m →₀ ℕ | a.degree ≤ r} ∧ a.degree = k} =
          (Finset.univ.finsuppAntidiag k : Finset (Fin m →₀ ℕ)) := by
        rw [← fin]; ext a; simp only [Set.mem_ofPred_eq]; omega
      have c := Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (Finset.univ : Finset (Fin m))) k
      have c2 := congrArg Set.ncard e
      rw [Set.ncard_coe_finset, c, Finset.card_fin] at c2
      rw [← c2]; rfl
  · refine ⟨(IndepMatroid.ofBddAugment Set.univ (fun I : Set (Fin n) => I.encard ≤ r) (by simp)
      (fun I J hJ hIJ => (Set.encard_le_encard hIJ).trans hJ) ?_ ⟨r, fun _ h => h⟩
      (fun _ _ => Set.subset_univ _)).matroid, rfl, fun I => Iff.rfl⟩
    intro I J _ hJ hlt
    obtain ⟨e, he, he'⟩ := Set.not_subset.1 fun hs => absurd (Set.encard_le_encard hs) (not_le.2 hlt)
    exact ⟨e, he, he', by
      rw [Set.encard_insert_of_notMem he']; exact (Order.add_one_le_of_lt hlt).trans hJ⟩

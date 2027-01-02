import OMAStatements.S_mo_108612_c2
import Mathlib

namespace W1_mo_108612

open OMA.S_mo_108612_c2

lemma odd_not_totient (n : ℕ) (hn : Odd n) (h1 : 1 < n) (x : ℕ) : Nat.totient x ≠ n := by
  intro hx
  by_cases hx2 : 2 < x
  · have := Nat.totient_even hx2
    rw [hx] at this
    exact (Nat.not_even_iff_odd.2 hn) this
  · interval_cases x <;> simp at hx <;> omega

lemma A_odd (n : ℕ) (hn : Odd n) (h1 : 1 < n) : A n = 0 := by
  unfold A
  have : {x : ℕ | 1 ≤ x ∧ Nat.totient x = n} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    exact odd_not_totient n hn h1 x
  rw [this, Set.ncard_empty]

end W1_mo_108612

open W1_mo_108612 OMA.S_mo_108612_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_108612_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨2 * a + 3, ⟨by omega, A_odd _ ⟨a + 1, by ring⟩ (by omega)⟩, by omega⟩
  · intro X
    have hsub : (Finset.image (fun i => 2 * i + 3) (Finset.range ((X - 1) / 2)) : Set ℕ) ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ A n = 0} := by
      intro n hn
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hn
      obtain ⟨i, hi, rfl⟩ := hn
      refine ⟨by omega, by omega, A_odd _ ⟨i + 1, by ring⟩ (by omega)⟩
    have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ A n = 0}.Finite :=
      (Set.finite_Iic X).subset (fun n hn => hn.2.1)
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
      (fun a b (h : 2 * a + 3 = 2 * b + 3) => by omega), Finset.card_range] at this
    exact this
  · unfold A
    have : {x : ℕ | 1 ≤ x ∧ Nat.totient x = 1} = {1, 2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Nat.totient_eq_one_iff]
      omega
    rw [this, Set.ncard_pair (by norm_num)]

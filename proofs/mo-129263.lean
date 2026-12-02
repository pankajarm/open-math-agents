import OMAStatements.S_mo_129263
import Mathlib

namespace OMA.P_mo_129263

theorem key (s T : Finset ℕ) (hT : T ⊆ s) (k : ℕ) :
    ((s.powersetCard (k + T.card)).filter (fun A => T ⊆ A)).card =
      ((s \ T).powersetCard k).card := by
  apply Finset.card_nbij' (fun A => A \ T) (fun B => B ∪ T)
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    refine ⟨Finset.sdiff_subset_sdiff hA.1.1 le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]
    omega
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    have hd : Disjoint B T := by
      have := Finset.disjoint_sdiff (s := T) (t := s)
      exact Finset.disjoint_of_subset_left hB.1 this.symm
    refine ⟨⟨Finset.union_subset (hB.1.trans Finset.sdiff_subset) hT, ?_⟩,
      Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd, hB.2]
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
    exact Finset.sdiff_union_of_subset hA.2
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB
    have hd : Disjoint B T := by
      have := Finset.disjoint_sdiff (s := T) (t := s)
      exact Finset.disjoint_of_subset_left hB.1 this.symm
    exact Finset.union_sdiff_cancel_right hd

theorem cU : OMA.S_mo_129263.U.card = 100 := by simp [OMA.S_mo_129263.U]

end OMA.P_mo_129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have c1 : (100 : ℕ) * Nat.choose 99 32 = Nat.choose 100 33 * 33 := Nat.add_one_mul_choose_eq 99 32
  have c2 : (99 : ℕ) * Nat.choose 98 31 = Nat.choose 99 32 * 32 := Nat.add_one_mul_choose_eq 98 31
  have p0 : 0 < Nat.choose 100 33 := Nat.choose_pos (by norm_num)
  have c1' : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast c1
  have c2' : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast c2
  have p0' : (0 : ℚ) < (Nat.choose 100 33 : ℚ) := by exact_mod_cast p0
  have hall : (OMA.S_mo_129263.U.powersetCard 33).card = Nat.choose 100 33 := by
    rw [Finset.card_powersetCard, OMA.P_mo_129263.cU]
  have hiU : ¬ (OMA.S_mo_129263.U ⊆ ∅) := by
    intro h
    have := h hi
    simp at this
  constructor
  · have hf : ((OMA.S_mo_129263.U.powersetCard 33).filter (fun A => i ∈ A)).card
        = Nat.choose 99 32 := by
      have := OMA.P_mo_129263.key OMA.S_mo_129263.U {i} (by simpa using hi) 32
      simp only [Finset.card_singleton, Finset.singleton_subset_iff] at this
      rw [this, Finset.card_powersetCard, Finset.card_sdiff_of_subset (by simpa using hi),
        OMA.P_mo_129263.cU]
      rfl
    unfold OMA.S_mo_129263.prob
    rw [hf, hall, if_pos hi]
    field_simp
    linarith
  · have hf : ((OMA.S_mo_129263.U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card
        = Nat.choose 98 31 := by
      have hs : ({i, j} : Finset ℕ) ⊆ OMA.S_mo_129263.U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hc : ({i, j} : Finset ℕ).card = 2 := Finset.card_pair hij
      have := OMA.P_mo_129263.key OMA.S_mo_129263.U {i, j} hs 31
      rw [hc] at this
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at this
      rw [this, Finset.card_powersetCard, Finset.card_sdiff_of_subset hs, hc,
        OMA.P_mo_129263.cU]
    unfold OMA.S_mo_129263.prob
    rw [hf, hall, if_pos ⟨hi, hj⟩]
    field_simp
    linear_combination (200/11 : ℚ) * c2' + (64/11 : ℚ) * c1'

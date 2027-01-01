import OMAStatements.S_oeis_a271648_c2
import Mathlib

namespace OMA.P271648c2

open OMA.S_oeis_a271648_c2

private theorem a0 : a 0 = 6 := by
  have hset : {s : Equiv.Perm (Fin (2 * 0 + 3)) | Contains s (pat 0)} = Set.univ := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Contains]
    exact ⟨fun j => j.elim0, fun j _ _ => j.elim0, fun j _ => j.elim0⟩
  unfold a
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]
  decide

private theorem strictMono_symm {s : Equiv.Perm (Fin 5)} (hs : StrictMono (s : Fin 5 → Fin 5)) :
    StrictMono (s.symm : Fin 5 → Fin 5) := by
  intro x y hxy
  by_contra hc
  have hle : s.symm y ≤ s.symm x := by omega
  rcases lt_or_eq_of_le hle with h | h
  · have := hs h
    simp at this
    omega
  · have hxy2 : y = x := by
      have := congrArg s h
      simpa using this
    omega

private theorem eq_one_of_strictMono {s : Equiv.Perm (Fin 5)}
    (hs : StrictMono (s : Fin 5 → Fin 5)) : s = 1 := by
  ext x
  have h1 : x ≤ s x := hs.le_apply
  have h2 : x ≤ s.symm x := (strictMono_symm hs).le_apply
  have h3 : s x ≤ s (s.symm x) := hs.monotone h2
  simp only [Equiv.apply_symm_apply] at h3
  have : s x = x := le_antisymm h3 h1
  simpa using congrArg Fin.val this

private theorem inversion_iff (s : Equiv.Perm (Fin 5)) :
    (∃ i j : Fin 5, i < j ∧ s j < s i) ↔ s ≠ 1 := by
  constructor
  · rintro ⟨i, j, hij, hs⟩ rfl
    simp only [Equiv.Perm.coe_one, id_eq] at hs
    omega
  · intro hne
    by_contra hc
    push_neg at hc
    have hmono : StrictMono (s : Fin 5 → Fin 5) := by
      intro i j hij
      have hle : s i ≤ s j := hc i j hij
      have hne2 : s i ≠ s j := by
        intro h
        have : i = j := s.injective h
        omega
      omega
    exact hne (eq_one_of_strictMono hmono)

private theorem contains_iff (s : Equiv.Perm (Fin 5)) :
    Contains s (pat 1) ↔ ∃ i j : Fin 5, i < j ∧ s j < s i := by
  constructor
  · rintro ⟨f, hf, hcond⟩
    refine ⟨f 0, f 1, hf (by decide), ?_⟩
    have := (hcond 1 0).mp (by decide)
    exact this
  · rintro ⟨i, j, hij, hs⟩
    refine ⟨![i, j], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all <;> omega
    · intro x y
      fin_cases x <;> fin_cases y <;> simp [pat]
      all_goals first | exact hs | exact hs.le
  
private theorem a1 : a 1 = 119 := by
  have hset : {s : Equiv.Perm (Fin (2 * 1 + 3)) | Contains s (pat 1)}
      = ↑(Finset.univ.erase (1 : Equiv.Perm (Fin 5))) := by
    ext s
    simp only [Set.mem_setOf_eq, Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    rw [contains_iff s, inversion_iff s]
  unfold a
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_perm]
  decide

end OMA.P271648c2

open OMA.S_oeis_a271648_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271648_c2.main :=
  ⟨OMA.P271648c2.a0, OMA.P271648c2.a1⟩

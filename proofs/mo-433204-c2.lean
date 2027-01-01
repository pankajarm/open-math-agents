import OMAStatements.S_mo_433204_c2
import Mathlib

namespace MO433204C2

open OMA.S_mo_433204_c2

theorem atoms_eq (k : ℕ) :
    {a : Fin k → ℕ | IsAtom' a} = Set.range (fun i : Fin k => Pi.single i 1) := by
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨hne, hirr⟩
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    have hsplit : a = Pi.single i 1 + (a - Pi.single i 1) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Pi.single_apply, hj]
    rcases hirr _ _ hsplit with h | h
    · exfalso
      have := congrFun h i
      simp at this
    · refine ⟨i, ?_⟩
      funext j
      have hj := congrFun h j
      by_cases hji : j = i
      · subst hji; simp at hj ⊢; omega
      · simp [Pi.single_apply, hji] at hj ⊢; omega
  · rintro ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      have := congrFun h i
      simp at this
    · intro b c hbc
      have hi := congrFun hbc i
      simp at hi
      have hj : ∀ j, j ≠ i → b j = 0 ∧ c j = 0 := by
        intro j hji
        have := congrFun hbc j
        simp [Pi.single_apply, hji] at this
        omega
      rcases Nat.eq_zero_or_pos (b i) with hb | hb
      · left
        funext j
        by_cases hji : j = i
        · subst hji; exact hb
        · exact (hj j hji).1
      · right
        funext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · exact (hj j hji).2

theorem atom_map {M N : Type} [AddMonoid M] [AddMonoid N] (e : M ≃+ N) (a : M)
    (ha : IsAtom' a) : IsAtom' (e a) := by
  refine ⟨fun h => ha.1 ?_, fun b c hbc => ?_⟩
  · simpa using congrArg e.symm h
  · have : a = e.symm b + e.symm c := by
      rw [← map_add, ← hbc, AddEquiv.symm_apply_apply]
    rcases ha.2 _ _ this with h | h
    · left; simpa using congrArg e h
    · right; simpa using congrArg e h

theorem atoms_ncard (k : ℕ) : {a : Fin k → ℕ | IsAtom' a}.ncard = k := by
  rw [atoms_eq]
  have hinj : Function.Injective (fun i : Fin k => (Pi.single i 1 : Fin k → ℕ)) := by
    intro i j h
    by_contra hij
    have := congrFun h i
    simp [Pi.single_apply, Ne.symm hij] at this
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem rank_eq (k m : ℕ) (e : (Fin k → ℕ) ≃+ (Fin m → ℕ)) : k = m := by
  have himg : e '' {a : Fin k → ℕ | IsAtom' a} = {a : Fin m → ℕ | IsAtom' a} := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact atom_map e a ha
    · intro hb
      refine ⟨e.symm b, atom_map e.symm b hb, by simp⟩
  have h := Set.ncard_image_of_injective {a : Fin k → ℕ | IsAtom' a} e.injective
  rw [himg, atoms_ncard, atoms_ncard] at h
  exact h.symm

end MO433204C2

theorem OMA.solution : type_of% @OMA.S_mo_433204_c2.main :=
  ⟨MO433204C2.atoms_eq, fun k m ⟨e⟩ => MO433204C2.rank_eq k m e⟩

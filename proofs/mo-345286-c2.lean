import OMAStatements.S_mo_345286_c2
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

open OMA.S_mo_345286_c2

theorem OMA.solution : type_of% @OMA.S_mo_345286_c2.main := by
  classical
  intro G _ n
  have invert (z : MonoidAlgebra ℤ G) (hz : signedUnit z) :
      ∃ c, signedUnit c ∧ c * z = 1 := by
    obtain ⟨g, rfl | rfl⟩ := hz
    · refine ⟨MonoidAlgebra.single g⁻¹ 1, ⟨g⁻¹, Or.inl rfl⟩, ?_⟩
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
      rfl
    · refine ⟨-MonoidAlgebra.single g⁻¹ 1, ⟨g⁻¹, Or.inr rfl⟩, ?_⟩
      rw [neg_mul_neg, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
      rfl
  let bad (A : Mat n G) := Finset.univ.filter fun z : Fin n × Fin n =>
    A z.1 z.2 ≠ (1 : Mat n G) z.1 z.2
  have mem (A : Mat n G) (i j : Fin n) :
      (i,j) ∈ bad A ↔ A i j ≠ (1 : Mat n G) i j := by simp [bad]
  let repair (A : Mat n G) (i j : Fin n) : Mat n G :=
    Matrix.of fun x y => if x = i ∧ y = j then (1 : Mat n G) x y else A x y
  suffices reduce : ∀ m : ℕ, ∀ A : Mat n G, (bad A).card = m →
      (∀ i j, j < i → A i j = 0) → (∀ i, signedUnit (A i i)) →
      Relation.ReflTransGen Step A 1 from fun A => reduce _ A rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A count up diag
    by_cases nonempty : (bad A).Nonempty
    · obtain ⟨⟨i,k⟩, hik, maxrow⟩ := (bad A).exists_max_image Prod.fst nonempty
      have move : ∃ j, (i,j) ∈ bad A ∧ Step A (repair A i j) := by
        by_cases off : ∃ j, i ≠ j ∧ A i j ≠ 0
        · obtain ⟨j, ne, nz⟩ := off
          have lt : i < j := lt_of_le_of_ne (le_of_not_gt fun h => nz (up i j h)) ne
          have later (y : Fin n) : A j y = (1 : Mat n G) j y := by
            by_contra hn
            exact lt.not_ge (maxrow (j,y) ((mem A j y).mpr hn))
          refine ⟨j, (mem A i j).mpr ?_, Or.inl ⟨i,j,ne,A i j,?_⟩⟩
          · simpa [Matrix.one_apply, ne] using nz
          intro x y
          by_cases hx : x = i
          · subst x
            by_cases hy : y = j
            · subst y
              simp [repair, later, Matrix.one_apply, ne]
            · simp [repair, later, Matrix.one_apply, hy, Ne.symm hy]
          · simp [repair, hx]
        · have zero (j) (ne : i ≠ j) : A i j = 0 := by
            by_contra nz
            exact off ⟨j, ne, nz⟩
          have eq : i = k := by
            by_contra ne
            exact (mem A i k).mp hik (by rw [zero k ne, Matrix.one_apply_ne ne])
          subst k
          obtain ⟨c,hc,inv⟩ := invert _ (diag i)
          refine ⟨i, hik, Or.inr ⟨i,c,hc,?_⟩⟩
          intro x y
          by_cases hx : x = i
          · subst x
            by_cases hy : y = i
            · subst y
              simp [repair, inv]
            · simp [repair, hy, zero y (Ne.symm hy)]
          · simp [repair, hx]
      obtain ⟨j,hij,step⟩ := move
      apply Relation.ReflTransGen.head step
      refine ih _ ?_ _ rfl ?_ ?_
      · rw [← count]
        apply Finset.card_lt_card
        constructor
        · rintro ⟨x,y⟩ hx
          rw [mem] at hx ⊢
          simp only [repair, Matrix.of_apply] at hx
          split at hx
          · exact (hx rfl).elim
          · exact hx
        · intro sub
          have wrong := (mem _ i j).mp (sub hij)
          simp [repair] at wrong
      · intro x y hy
        simp [repair, Matrix.one_apply, ne_of_gt hy, up x y hy]
      · intro x
        simp only [repair, Matrix.of_apply]
        split
        · refine ⟨1,Or.inl ?_⟩
          rw [Matrix.one_apply_eq]
          rfl
        · exact diag x
    · have eq : A = 1 := by
        apply Matrix.ext
        intro i j
        by_contra hn
        exact nonempty ⟨(i,j),(mem A i j).mpr hn⟩
      rw [eq]

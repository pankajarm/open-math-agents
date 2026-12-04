import OMAStatements.S_mo_354302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X, Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)]
    exact MvPolynomial.X_prime
  · intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have hpts : OMA.S_mo_354302.points p (MvPolynomial.X 0) = {x | x 0 = 0} := by
      ext x; simp [OMA.S_mo_354302.points]
    have e : OMA.S_mo_354302.points p (MvPolynomial.X 0) ≃ ZMod p :=
      { toFun := fun x => x.1 1
        invFun := fun y => ⟨![0, y], by rw [hpts]; simp⟩
        left_inv := by
          rintro ⟨x, hx⟩
          rw [hpts] at hx
          apply Subtype.ext
          funext i
          fin_cases i
          · simpa using hx.symm
          · simp
        right_inv := by intro y; simp }
    refine ⟨by rw [Nat.card_congr e, Nat.card_zmod], ?_, ?_⟩
    · have : OMA.S_mo_354302.project p (MvPolynomial.X 0) 0 = {0} := by
        ext y
        simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_setOf_eq,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · rintro rfl; exact ⟨fun _ => 0, rfl, rfl⟩
      rw [this]; simp
    · have : OMA.S_mo_354302.project p (MvPolynomial.X 0) 1 = Set.univ := by
        ext y
        simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_setOf_eq,
          Set.mem_univ, iff_true]
        exact ⟨![0, y], by simp, by simp⟩
      rw [this, Nat.card_univ, Nat.card_zmod]
  · intro n K _ S
    classical
    haveI : Fintype K := Fintype.ofFinite K
    have hsub : S.toFinset ⊆ Fintype.piFinset (fun i => ((fun x : Fin n → K => x i) '' S).toFinset) := by
      intro x hx
      rw [Set.mem_toFinset] at hx
      rw [Fintype.mem_piFinset]
      intro i
      rw [Set.mem_toFinset]
      exact ⟨x, hx, rfl⟩
    have := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at this
    rw [Nat.card_eq_card_toFinset]
    refine this.trans (le_of_eq ?_)
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Nat.card_eq_card_toFinset]

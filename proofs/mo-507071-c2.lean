import OMAStatements.S_mo_507071_c2

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_507071_c2.main := by
  intro p r P H _ _ _ _ _ R _ n φ ρ hp hP hH ht
  let L (x : P) : Matrix P P R := Matrix.of fun i j => if i = x * j then 1 else 0
  have lo : L 1 = 1 := by ext i j; simp [L,Matrix.one_apply]
  have lm (x y : P) : L (x*y) = L x * L y := by
    ext i j
    simp [L,Matrix.mul_apply,mul_ite,mul_assoc]
  let τ : (P × H) →* Matrix (P × Fin n) (P × Fin n) R := {
    toFun := fun g => L g.1 ⊗ₖ ρ g.2
    map_one' := by simp [lo]
    map_mul' := fun g k => by simp [lm, mul_kronecker_mul]
  }
  refine ⟨τ,?_,?_⟩
  · intro g i j a b
    change (L g.1 ⊗ₖ ρ g.2) (i,a) (j,b) = _
    simp [kronecker_apply,L,ite_mul]
  · rintro ⟨x,y⟩
    change trace (L x ⊗ₖ ρ y) = _
    rw [trace_kronecker,ht]
    have hc : (Fintype.card (P × H)).factorization p = r := by
      rw [Fintype.card_prod,hP,Nat.factorization_mul_apply_of_coprime (hH.pow_left r),
          Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd
            (hp.coprime_iff_not_dvd.mp hH),add_zero]
    rw [hc,← hP]
    by_cases h : x = 1
    · subst x
      have he : orderOf ((1 : P),y) ∣ Fintype.card H :=
        (orderOf_map_dvd (MonoidHom.inr P H) y).trans (orderOf_dvd_card (x := y))
      rw [if_pos (hH.of_dvd_right he),lo,trace_one]
    · have he : ¬Nat.Coprime p (orderOf (x,y)) := by
        intro e
        apply h
        apply orderOf_eq_one_iff.mp
        exact Nat.eq_one_of_dvd_coprimes (e.pow_left r)
          (hP ▸ (orderOf_dvd_card (x := x))) (orderOf_map_dvd (MonoidHom.fst P H) (x,y))
      have hz : trace (L x) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hh : i ≠ x * i := by
          intro hi
          exact h (mul_right_cancel (hi.symm.trans (one_mul i).symm))
        simp [L,hh]
      rw [if_neg he,hz,zero_mul]

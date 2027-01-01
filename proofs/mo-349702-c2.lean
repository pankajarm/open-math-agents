import OMAStatements.S_mo_349702_c2

open OMA.S_mo_349702_c2 Polynomial LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_349702_c2.main := by
  classical
  intro K I _ d
  have van (p q : K[X]) (k : ℤ) (hk : k < 0)
      (h : toLaurent p = invert (toLaurent q) * T k) : p = 0 := by
    have hz (f : K[X]) : trunc (invert (toLaurent f) * T k) = 0 := by
      induction f using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add,map_add,add_mul,map_add,hf,hg,add_zero]
      | monomial n r =>
        rw [toLaurent_C_mul_T,map_mul invert,invert_C,invert_T,mul_T_assoc,trunc_C_mul_T,
          if_neg (by omega)]
    rw [← Polynomial.trunc_toLaurent p,h,hz]
  constructor
  · rintro ⟨J,A,B,h⟩ j
    rcases lt_trichotomy (d j) 0 with hn|he|hp
    · have row (v : J →₀ K[X]) : A.symm v j = 0 := by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => simp [hf,hg]
        | single i p =>
          have hi := van _ _ _ hn (h i j).2
          rw [← Finsupp.smul_single_one i p,map_smul,Finsupp.smul_apply,hi,smul_zero]
      have := row (A (Finsupp.single j 1))
      simp at this
    · exact he
    · have col : A (Finsupp.single j 1) = 0 := by
        ext i : 1
        exact van _ _ _ (neg_neg_of_pos hp) (h i j).1
      exact False.elim ((Finsupp.single_ne_zero.mpr one_ne_zero)
        (A.injective (col.trans (map_zero A).symm)))
  · intro h
    refine ⟨I, LinearEquiv.refl _ _, LinearEquiv.refl _ _, ?_⟩
    intro i j
    by_cases hij : i = j
    · subst i
      simp [h]
    · simp [h,hij,Ne.symm hij]

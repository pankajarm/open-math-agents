import OMAStatements.S_mo_286023_c2

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_286023_c2.main := by
  classical
  intro R σ _ _ I _ d F hd tr
  have lift (e : σ →₀ ℕ) : ∃ a : R, ∀ n, Ideal.Quotient.mk (I^n) a = coeff e (F n) := by
    choose c hc using fun n => Ideal.Quotient.mk_surjective (I := I^n) (coeff e (F n))
    have cauchy : ∀ {m n : ℕ}, m ≤ n →
        c m ≡ c n [SMOD (I^m • ⊤ : Submodule R R)] := by
      intro m n h
      have hh := congrArg (coeff e) (tr m n h)
      rw [coeff_map,← hc n,Ideal.Quotient.factor_mk,← hc m] at hh
      simpa using! hh.symm
    obtain ⟨a,ha⟩ := (inferInstance : IsPrecomplete I R).prec cauchy
    refine ⟨a,fun n => ?_⟩
    rw [← hc n]
    simpa using! (ha n).symm
  choose c hc using lift
  let S := (Finsupp.finite_of_degree_eq (σ := σ) d).toFinset
  let f : MvPolynomial σ R := ∑ e ∈ S, monomial e (c e)
  have val (e : σ →₀ ℕ) : coeff e f = if e ∈ S then c e else 0 := by
    simp [f,coeff_sum,coeff_monomial]
  have red (n : ℕ) : MvPolynomial.map (Ideal.Quotient.mk (I^n)) f = F n := by
    ext e
    rw [coeff_map,val]
    split_ifs with h
    · exact hc _ _
    · rw [map_zero]
      by_contra hne
      exact h (by simpa [S,Finsupp.degree_eq_weight_one] using! hd n (Ne.symm hne))
  refine ⟨f,⟨?_,red⟩,?_⟩
  · intro e he
    have hem : e ∈ S := by
      by_contra hx
      exact he (by rw [val,if_neg hx])
    simpa [S,Finsupp.degree_eq_weight_one] using! hem
  · rintro g ⟨_,hg⟩
    ext e
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    have hh := congrArg (coeff e) ((hg n).trans (red n).symm)
    rw [coeff_map,coeff_map] at hh
    simpa using! hh

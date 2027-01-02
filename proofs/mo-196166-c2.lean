import OMAStatements.S_mo_196166_c2

open AlgebraicGeometry MvPolynomial OMA.S_mo_196166_c2

private theorem one_var {k : Type} [Field k] {n : ℕ} (i : Fin n) (p : Polynomial k) :
    (Polynomial.aeval (X i : MvPolynomial (Fin n) k) p).vars ⊆ {i} := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (vars_add_subset _ _).trans (Finset.union_subset hp hq)
  | monomial d a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    apply (vars_mul _ _).trans
    rw [vars_C,Finset.empty_union]
    exact (vars_pow _ _).trans (by rw [vars_X])

theorem OMA.solution : type_of% @OMA.S_mo_196166_c2.main := by
  intro k _ n r m I g hg hb
  classical
  let R := MvPolynomial (Fin n) k
  let q := Ideal.Quotient.mkₐ k I
  let φ := CommRingCat.ofHom (algebraMap k (R ⧸ I))
  have proper : IsProper (Spec.map φ) ↔ Module.Finite k (R ⧸ I) := by
    have t : IsFinite (Spec.map φ) ↔ Module.Finite k (R ⧸ I) :=
      (IsFinite.SpecMap_iff φ).trans (RingHom.finite_algebraMap (A := k) (B := R ⧸ I))
    rw [← t, IsFinite.iff_isProper_and_isAffineHom, and_iff_left (by infer_instance)]
  rw [proper,passes,decide_eq_true_eq]
  constructor
  · intro h
    choose j hj using h
    let b (i : Fin n) := m.degree (g (j i)) i
    let B := {d : Fin n →₀ ℕ // ∀ i, d i < b i}
    have : Finite B := Finite.of_injective
      (fun d : B => (fun i => ⟨d.val i, d.property i⟩ : ∀ i, Fin (b i)))
      (fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i)))
    let u (d : B) := q (monomial d.val 1)
    have full : Submodule.span k (Set.range u) = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
      obtain ⟨c,t,hp,_,ht⟩ := MonomialOrder.div (m := m) (b := g)
        (fun a => isUnit_iff_ne_zero.mpr (m.leadingCoeff_eq_zero_iff.not.mpr (hg a).2)) p
      have hc : Finsupp.linearCombination R g c ∈ I := by
        rw [Finsupp.linearCombination_apply,Finsupp.sum]
        exact I.sum_mem fun a _ => I.smul_mem _ (hg a).1
      have hz : q (Finsupp.linearCombination R g c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hc
      change q p ∈ _
      rw [hp,map_add,hz,zero_add,t.as_sum,map_sum]
      apply Submodule.sum_mem
      intro d hd
      have db : ∀ i, d i < b i := by
        intro i
        apply lt_of_not_ge
        intro hi
        apply ht d hd (j i)
        intro a
        by_cases ha : a = i
        · subst a
          exact hi
        · rw [hj i a ha]
          exact Nat.zero_le _
      have hu : q (monomial d 1) ∈ Submodule.span k (Set.range u) :=
        Submodule.subset_span ⟨⟨d,db⟩,rfl⟩
      simpa only [← map_smul,smul_monomial,smul_eq_mul,mul_one] using
        (Submodule.span k (Set.range u)).smul_mem (coeff d t) hu
    exact ⟨full ▸ Submodule.fg_span (R := k) (Set.finite_range u)⟩
  · intro h
    intro i
    obtain ⟨p,hp,hq⟩ := IsIntegral.of_finite k (q (X i))
    let f := Polynomial.aeval (X i : R) p
    have hf : f ∈ I := by
      change Polynomial.aeval (q (X i)) p = 0 at hq
      rw [Polynomial.aeval_algHom_apply] at hq
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    have hn : f ≠ 0 := by
      let ev : R →ₐ[k] Polynomial k := MvPolynomial.aeval (fun _ : Fin n => (Polynomial.X : Polynomial k))
      have he : ev.comp (Polynomial.aeval (X i : R)) = AlgHom.id k (Polynomial k) := by
        apply Polynomial.algHom_ext
        simp [ev]
        exact MvPolynomial.aeval_X (R := k) (fun _ : Fin n => (Polynomial.X : Polynomial k)) i
      intro e
      apply hp.ne_zero
      have h' := DFunLike.congr_fun he p
      exact h'.symm.trans ((congrArg ev e).trans (map_zero ev))
    obtain ⟨j,hj⟩ := hb f hf hn
    refine ⟨j, fun a ha => Nat.eq_zero_of_le_zero ?_⟩
    apply (hj a).trans
    apply le_of_eq
    by_contra hne
    have hm : a ∈ f.vars := (mem_vars_iff_mem_support _).mpr
      ⟨_,m.degree_mem_support hn,Finsupp.mem_support_iff.mpr hne⟩
    exact ha (Finset.mem_singleton.mp (one_var i p hm))

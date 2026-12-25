import OMAStatements.S_mo_404085
import Mathlib

open MvPolynomial OMA.S_mo_404085

theorem OMA.solution : type_of% @OMA.S_mo_404085.main := by
  refine ⟨⟨⟨inferInstance, inferInstance⟩, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro E B F _ _ _ _ f e he
    have h1 : ∀ c : B, Nonempty ({x : E // f x = c} ≃ₜ F) := by
      intro c
      refine ⟨{ toFun := fun x => (e x.1).2
                invFun := fun y => ⟨e.symm (c, y), by rw [← he]; simp⟩
                left_inv := ?_
                right_inv := fun y => by simp
                continuous_toFun := by fun_prop
                continuous_invFun := by fun_prop }⟩
      intro x
      apply Subtype.ext
      have : (c, (e x.1).2) = e x.1 := Prod.ext (by rw [he]; exact x.2.symm) rfl
      simp [this]
    refine ⟨h1, fun c₁ c₂ => ?_, fun ⟨b⟩ => ?_⟩
    · obtain ⟨a⟩ := h1 c₁
      obtain ⟨d⟩ := h1 c₂
      exact ⟨a.trans d.symm⟩
    · have hF : ContractibleSpace F := by
        rw [contractible_iff_id_nullhomotopic]
        let i : C(F, E) := ⟨fun y => e.symm (b, y), by fun_prop⟩
        let r : C(E, F) := ⟨fun x => (e x).2, by fun_prop⟩
        have h := ((id_nullhomotopic E).comp_left i).comp_right r
        have q : r.comp ((ContinuousMap.id E).comp i) = ContinuousMap.id F := by
          ext y; simp [r, i]
        rwa [q] at h
      exact ⟨hF, inferInstance⟩
  · intro a g ha
    have hl : lift23 = rename (Fin.succ : Fin 2 → Fin 3) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [lift23]
    have hev : ∀ x : Fin 3 → ℂ, eval x (triPoly a g) = a * x 0 + eval (x ∘ Fin.succ) g := by
      intro x
      simp [triPoly, hl, eval_rename]
    have hc : Continuous (fun y : Fin 2 → ℂ => eval y g) := MvPolynomial.continuous_eval g
    let Φ : (Fin 3 → ℂ) ≃ₜ ℂ × (Fin 2 → ℂ) :=
      { toFun := fun x => (a * x 0 + eval (x ∘ Fin.succ) g, x ∘ Fin.succ)
        invFun := fun p => Fin.cons ((p.1 - eval p.2 g) / a) p.2
        left_inv := fun x => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [ha]
          · simp
        right_inv := fun p => by
          have : (Fin.cons ((p.1 - eval p.2 g) / a) p.2 : Fin 3 → ℂ) ∘ Fin.succ = p.2 := by
            funext j; simp
          refine Prod.ext ?_ this
          simp only [this, Fin.cons_zero]
          field_simp
          ring
        continuous_toFun := by
          have h2 : Continuous (fun x : Fin 3 → ℂ => x ∘ Fin.succ) :=
            continuous_pi fun j => continuous_apply _
          exact ((continuous_const.mul (continuous_apply 0)).add (hc.comp h2)).prodMk h2
        continuous_invFun := by
          refine Continuous.finCons ?_ continuous_snd
          exact (continuous_fst.sub (hc.comp continuous_snd)).div_const a }
    have hΦ : ∀ x, (Φ x).1 = eval x (triPoly a g) := fun x => (hev x).symm
    refine ⟨⟨Φ, hΦ⟩, fun c => ?_, fun c => ?_⟩
    · refine ⟨{ toFun := fun x => (Φ x.1).2
                invFun := fun y => ⟨Φ.symm (c, y), by rw [← hΦ]; simp⟩
                left_inv := ?_
                right_inv := fun y => by simp
                continuous_toFun := by fun_prop
                continuous_invFun := by fun_prop }⟩
      intro x
      apply Subtype.ext
      have : (c, (Φ x.1).2) = Φ x.1 := Prod.ext (by rw [hΦ]; exact x.2.symm) rfl
      simp [this]
    · let I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {triPoly a g - C c}
      let s : MvPolynomial (Fin 2) ℂ := C a⁻¹ * (C c - g)
      let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval (Fin.cons s X)
      have hφr : ∀ p, φ (rename Fin.succ p) = p := by
        intro p
        have : φ.comp (rename Fin.succ) = AlgHom.id ℂ _ := by
          apply MvPolynomial.algHom_ext
          intro i; simp [φ]
        exact DFunLike.congr_fun this p
      have haa : (C a : MvPolynomial (Fin 2) ℂ) * C a⁻¹ = 1 := by
        rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      have hI : ∀ p ∈ I, φ p = 0 := by
        intro p hp
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
        have : φ (triPoly a g - C c) = 0 := by
          have h0 : φ (X 0) = s := by simp [φ]
          have hC : ∀ t : ℂ, φ (C t) = C t := fun t => φ.commutes t
          rw [map_sub, triPoly, map_add, map_mul, hl, hφr, h0, hC, hC]
          simp only [s]
          rw [← mul_assoc, haa]
          ring
        rw [map_mul, this, zero_mul]
      let F := Ideal.Quotient.liftₐ I φ hI
      let G : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ ⧸ I :=
        (Ideal.Quotient.mkₐ ℂ I).comp (rename Fin.succ)
      refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
      · apply MvPolynomial.algHom_ext
        intro i
        exact hφr (X i)
      · apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change Ideal.Quotient.mk I (rename Fin.succ (φ (X 0))) = Ideal.Quotient.mk I (X 0)
          rw [show φ (X 0) = s by simp [φ]]
          have hX : Ideal.Quotient.mk I (rename Fin.succ s) = Ideal.Quotient.mk I (X 0) := by
            rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
            refine ⟨-C a⁻¹, ?_⟩
            have h3 : (C a : MvPolynomial (Fin 3) ℂ) * C a⁻¹ = 1 := by
              rw [← C_mul, mul_inv_cancel₀ ha, C_1]
            simp only [s, triPoly, hl, map_mul, map_sub, rename_C]
            linear_combination (X 0 : MvPolynomial (Fin 3) ℂ) * h3
          exact hX
        · change Ideal.Quotient.mk I (rename Fin.succ (φ (X j.succ))) = Ideal.Quotient.mk I (X j.succ)
          simp [φ]
  · intro d f hd hf i
    have h : f.IsHomogeneous d := by
      intro m hm
      have := hf m (mem_support_iff.2 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa using this
    have h' := h.pderiv (i := i)
    rw [eval_zero, constantCoeff_eq]
    exact h'.coeff_eq_zero (by simp; omega)
  · intro n u
    obtain ⟨c, hc, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    exact ⟨c, hc.ne_zero, h⟩
  · rintro ⟨e⟩
    let I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {X 0 * X 1 - 1}
    have hu : IsUnit (Ideal.Quotient.mk I (X 0)) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (X 1)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c, _, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (hu.map e)
    have h2 : Ideal.Quotient.mk I (X 0) = Ideal.Quotient.mk I (C c) := by
      apply e.injective
      rw [h]
      exact (e.commutes c).symm
    rw [Ideal.Quotient.eq] at h2
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 h2
    obtain ⟨t, ht, htc⟩ : ∃ t : ℂ, t ≠ 0 ∧ t ≠ c := by
      by_cases hc : c = 1
      · exact ⟨2, two_ne_zero, by rw [hc]; norm_num⟩
      · exact ⟨1, one_ne_zero, Ne.symm hc⟩
    have := congrArg (eval ![t, t⁻¹, 0]) hq
    simp [ht, sub_eq_zero] at this
    exact htc this
  · intro A _ _ ⟨e⟩
    have hinj : Function.Injective (fun x : A => e (Polynomial.C x)) :=
      e.injective.comp Polynomial.C_injective
    have hd : IsDomain (Polynomial A) := MulEquiv.isDomain (MvPolynomial (Fin 3) ℂ) e.toMulEquiv
    refine ⟨?_, fun u => ?_, fun c => ?_⟩
    · exact Function.Injective.isDomain (Polynomial.C : A →+* Polynomial A) Polynomial.C_injective
    · obtain ⟨r, hr, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 ((u.isUnit.map Polynomial.C).map e)
      refine ⟨r, hr.ne_zero, hinj ?_⟩
      change e (Polynomial.C (u : A)) = e (algebraMap ℂ (Polynomial A) r)
      rw [h, e.commutes]
      rfl
    · exact ⟨(Polynomial.quotientSpanXSubCAlgEquiv (algebraMap ℂ A c)).restrictScalars ℂ⟩

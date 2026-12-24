import OMAStatements.S_mo_255320
import Mathlib

open CategoryTheory AlgebraicGeometry NumberField OMA.S_mo_255320 OMA.S_mo_255320.Horizontal

theorem OMA.solution : type_of% @OMA.S_mo_255320.main := by
  intro K L _ _ _ _ i X π _ P hP
  have hv : ∀ v : FinitePlace L, ValuationRing (DVR v) := fun v =>
    inferInstanceAs (ValuationRing (v.maximalIdeal.valuation L).valuationSubring)
  have hf : ∀ v : FinitePlace L, IsFractionRing (DVR v) L := fun v =>
    inferInstanceAs (IsFractionRing (v.maximalIdeal.valuation L).valuationSubring L)
  have hQ : ∀ v : FinitePlace L, ∃ Q : Spec (.of (DVR v)) ⟶ X,
      Q ≫ π = baseMap i v ∧ genericMap v ≫ Q = P := by
    intro v
    have := hv v
    have := hf v
    have hp : ValuativeCriterion π := by
      have h : IsProper π := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h
      exact h.1.1.1
    have sq : CommSq P (Spec.map (CommRingCat.ofHom (algebraMap (DVR v) L))) π (baseMap i v) := by
      constructor
      rw [hP, baseMap, ← Spec.map_comp]
      rfl
    have := hp.existence { R := DVR v, K := L, i₁ := P, i₂ := baseMap i v, commSq := sq }
    exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩
  choose Q hQπ e using hQ
  refine ⟨Q, hQπ, e, ?_⟩
  intro U h s hs F
  have hF : ∀ v, F v = v (value P h s) := by
    intro v
    have key : ∀ (P' : Spec (.of L) ⟶ X) (hP' : P' = P) (h' : ⊤ ≤ P' ⁻¹ᵁ U),
        value P' h' s = value P h s := by
      intro P' hP' h'; subst hP'; rfl
    have h' : ⊤ ≤ (genericMap v ≫ Q v) ⁻¹ᵁ U := by rw [e v]; exact h
    have := key _ (e v) h'
    change v (value (genericMap v) (U := Q v ⁻¹ᵁ U) h' ((Q v).app U s)) = _
    rw [← this]
    congr 1
  refine ⟨?_, ?_, ?_⟩
  · rw [show F = fun v : FinitePlace L => v (value P h s) from funext hF]
    exact FinitePlace.hasFiniteMulSupport hs
  · intro v hc
    have := hv v
    have htop : Q v ⁻¹ᵁ U = ⊤ := by
      rw [eq_top_iff]
      intro y _
      exact ((IsLocalRing.specializes_closedPoint y).map (Q v).continuous).mem_open U.2 hc
    have h' : ⊤ ≤ (genericMap v ≫ Q v) ⁻¹ᵁ U := by rw [e v]; exact h
    let t : Γ(Spec (.of (DVR v)), ⊤) := (Q v).appLE U ⊤ (by rw [htop]) s
    let r : DVR v := (Scheme.ΓSpecIso (.of (DVR v))).hom t
    have hx : value P h s = (r : L) := by
      have key : ∀ (P' : Spec (.of L) ⟶ X) (hP' : P' = P) (h' : ⊤ ≤ P' ⁻¹ᵁ U),
          value P' h' s = value P h s := by
        intro P' hP' h'; subst hP'; rfl
      rw [← key _ (e v) h']
      have h1 : (genericMap v ≫ Q v).appLE U ⊤ h' =
          (Q v).appLE U ⊤ (by rw [htop]) ≫ (genericMap v).appLE ⊤ ⊤ le_top := by
        exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
      have h2 : (genericMap v).appLE ⊤ ⊤ le_top = (genericMap v).appTop := by
        simp [Scheme.Hom.appLE]
        exact Category.comp_id _
      unfold value
      rw [h1, h2]
      have h3 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap (DVR v) L))
      exact congr($h3 t)
    have hmem : Q v (IsLocalRing.closedPoint (DVR v)) ∈ X.basicOpen s ↔ IsUnit r := by
      change IsLocalRing.closedPoint (DVR v) ∈ Q v ⁻¹ᵁ X.basicOpen s ↔ _
      rw [Scheme.preimage_basicOpen]
      have : (Spec (.of (DVR v))).basicOpen ((Q v).app U s) =
          (Spec (.of (DVR v))).basicOpen t := by
        have : t = (Spec (.of (DVR v))).presheaf.map (homOfLE (le_of_eq htop.symm)).op ((Q v).app U s) := rfl
        rw [this, Scheme.basicOpen_res, top_inf_eq]
      rw [this]
      have ht : t = (Scheme.ΓSpecIso (.of (DVR v))).inv r := by
        simp [r]
      rw [ht, basicOpen_eq_of_affine]
      change r ∉ IsLocalRing.maximalIdeal (DVR v) ↔ _
      simp
    rw [hF, hmem, hx]
    have hle : v.maximalIdeal.valuation L (r : L) ≤ 1 := r.2
    have hu : IsUnit r ↔ v.maximalIdeal.valuation L (r : L) = 1 :=
      Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)
    have hval : ∀ x : L, v x = FinitePlace.mk v.maximalIdeal x := by
      intro x; rw [FinitePlace.mk_maximalIdeal]
    have hlt : v (r : L) < 1 ↔ v.maximalIdeal.valuation L (r : L) < 1 := by
      rw [hval, FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.RingOfIntegers.HeightOneSpectrum.adicAbv_def,
        ← NNReal.coe_one, NNReal.coe_lt_coe]
      exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
    rw [hlt, hu]
    exact ⟨fun a b => (ne_of_lt a) b, fun a => lt_of_le_of_ne hle a⟩
  · rw [finprod_congr hF]
    have : (∏ w : InfinitePlace L, infinityFactor P h s w) =
        ∏ w : InfinitePlace L, w (value P h s) ^ w.mult := by
      refine Finset.prod_congr rfl (fun w _ => ?_)
      unfold infinityFactor
      congr 1
      rw [← InfinitePlace.norm_embedding_eq]
      congr 1
      unfold value complexPoint
      have h2 : (Spec.map (CommRingCat.ofHom w.embedding)).appLE ⊤ ⊤ le_top =
          (Spec.map (CommRingCat.ofHom w.embedding)).appTop := by
        simp [Scheme.Hom.appLE]
        exact Category.comp_id _
      rw [← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ h le_top, h2]
      have h3 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w.embedding)
      exact congr($h3 (P.appLE U ⊤ h s))
    rw [this]
    exact prod_abs_eq_one hs

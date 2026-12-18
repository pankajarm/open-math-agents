import OMAStatements.S_mo_303540

namespace OMA.P_mo_303540

open OMA.S_mo_303540 MeasureTheory

section Averaging

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

lemma compactHaar_isProb [MeasurableSpace H] [BorelSpace H] :
    IsProbabilityMeasure (compactHaar H) := by
  constructor
  unfold compactHaar
  exact Measure.haarMeasure_self

lemma compactHaar_leftInv [MeasurableSpace H] [BorelSpace H] :
    (compactHaar H).IsMulLeftInvariant := by
  unfold compactHaar
  infer_instance

/-- Trace of a linear projection equals the finrank of its range. -/
lemma trace_eq_finrank_range_of_idemp {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨y, rfl⟩, hPy⟩
        have : P (P y) = P y := DFunLike.congr_fun hP y
        rw [hPy] at this
        exact this.symm
      · rintro rfl; exact ⟨⟨0, map_zero P⟩, map_zero P⟩
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_top, iff_true]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      have hPx : P (P x) = P x := DFunLike.congr_fun hP x
      rw [map_sub, hPx, sub_self]
  let b1 := Module.Basis.ofVectorSpace ℂ (LinearMap.range P)
  let b2 := Module.Basis.ofVectorSpace ℂ (LinearMap.ker P)
  let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_sum_type]
  have h1 : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (b1 i : V) := by
      simp [b]
    have hPb : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]
      rcases (b1 i).2 with ⟨y, hy⟩
      rw [← hy]
      exact DFunLike.congr_fun hP y
    rw [hPb, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (b2 j : V) := by
      simp [b]
    have hPb : P (b (Sum.inr j)) = 0 := by
      rw [hbj]
      exact (b2 j).2
    rw [hPb, map_zero, Finsupp.zero_apply]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [Module.finrank_eq_card_basis b1]

lemma continuous_toCLM_inv {n : ℕ} (ρ : Representation ℂ H (Fin n → ℂ))
    (hρ : ContinuousAction ρ) :
    Continuous fun h => (ρ h⁻¹).toContinuousLinearMap :=
  hρ.comp continuous_inv

lemma integral_mem_submodule {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasure μ]
    (U : Submodule ℂ E) (f : H → E) (hf : Integrable f μ) (hfU : ∀ h, f h ∈ U) :
    ∫ h, f h ∂μ ∈ U := by
  rcases Submodule.exists_isCompl U with ⟨W, hW⟩
  let P : E →ₗ[ℂ] E := W.subtype.comp (W.linearProjOfIsCompl U hW.symm)
  have hP0 : ∀ x ∈ U, P x = 0 := fun x hx =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hW.symm ⟨x, hx⟩)
  have hPmem : ∀ x, P x = 0 → x ∈ U := fun x hx => by
    have htop : x ∈ U ⊔ W := by rw [hW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, rfl⟩
    have hPu : P u = 0 := hP0 u hu
    have hPw : P w = w :=
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hW.symm ⟨w, hw⟩)
    rw [map_add, hPu, hPw, zero_add] at hx
    rw [hx, add_zero]; exact hu
  apply hPmem
  have hcomm := ContinuousLinearMap.integral_comp_comm P.toContinuousLinearMap hf
  change P.toContinuousLinearMap (∫ h, f h ∂μ) = 0
  rw [← hcomm]
  have hzero : (fun h => P.toContinuousLinearMap (f h)) = fun _ => 0 := by
    funext h; exact hP0 (f h) (hfU h)
  rw [hzero, integral_zero]

lemma isSemisimple_of_continuous {n : ℕ} (ρ : Representation ℂ H (Fin n → ℂ))
    (hρ : ContinuousAction ρ) :
    ρ.IsSemisimpleRepresentation := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have : IsProbabilityMeasure (compactHaar H) := compactHaar_isProb
  have : (compactHaar H).IsMulLeftInvariant := compactHaar_leftInv
  rw [Representation.IsSemisimpleRepresentation]
  constructor
  intro U
  let U0 : Submodule ℂ (Fin n → ℂ) := U.toSubmodule
  rcases Submodule.exists_isCompl U0 with ⟨W, hW⟩
  let P : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := U0.subtype.comp (U0.linearProjOfIsCompl W hW)
  let F : H → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := fun h =>
    (ρ h).toContinuousLinearMap.comp (P.toContinuousLinearMap.comp (ρ h⁻¹).toContinuousLinearMap)
  have hF_cont : Continuous F :=
    hρ.clm_comp (continuous_const.clm_comp (continuous_toCLM_inv ρ hρ))
  have hF_int : Integrable F (compactHaar H) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  let Q : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := ∫ h, F h ∂compactHaar H
  have hQ_apply : ∀ x, Q x = ∫ h, F h x ∂compactHaar H := fun x =>
    (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℂ (Fin n → ℂ) x) hF_int).symm
  have hQ_equiv : ∀ g x, ρ g (Q x) = Q (ρ g x) := by
    intro g x
    rw [hQ_apply x, hQ_apply (ρ g x)]
    have h1 := ContinuousLinearMap.integral_comp_comm (ρ g).toContinuousLinearMap
      ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) x).integrable_comp hF_int)
    change (ρ g).toContinuousLinearMap
      (∫ h, (ContinuousLinearMap.apply ℂ (Fin n → ℂ) x) (F h) ∂compactHaar H) = _
    rw [← h1]
    rw [← integral_mul_left_eq_self (fun h => F h (ρ g x)) g]
    congr 1; funext h
    simp only [F, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      mul_inv_rev, map_mul, Module.End.mul_apply]
    have : ρ h⁻¹ (ρ g⁻¹ (ρ g x)) = ρ h⁻¹ x := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        mul_assoc, inv_mul_cancel, mul_one]
    rw [this]; rfl
  have hQ_mem : ∀ x, Q x ∈ U0 := by
    intro x
    rw [hQ_apply x]
    apply integral_mem_submodule (compactHaar H) U0 (fun h => F h x)
      ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) x).integrable_comp hF_int)
    intro h
    exact U.apply_mem_toSubmodule h (Submodule.coe_mem _)
  have hQ_id : ∀ x ∈ U0, Q x = x := by
    intro x hx
    rw [hQ_apply x]
    have hconst : (fun h => F h x) = fun _ => x := by
      funext h
      simp only [F, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      have h1 : P (ρ h⁻¹ x) = ρ h⁻¹ x :=
        congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hW ⟨ρ h⁻¹ x, U.apply_mem_toSubmodule h⁻¹ hx⟩)
      rw [h1, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hconst, integral_const, probReal_univ, one_smul]
  let V : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker Q.toLinearMap
      apply_mem_toSubmodule := fun g x hx => by
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
        rw [← hQ_equiv, hx, map_zero] }
  refine ⟨V, ?_, ?_⟩
  · rw [disjoint_iff]
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_inf]
    change U.toSubmodule ⊓ V.toSubmodule = ⊥
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, V, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨hxU, hxV⟩
      rw [hQ_id x hxU] at hxV; exact hxV
    · rintro rfl; exact ⟨U0.zero_mem, map_zero Q⟩
  · rw [codisjoint_iff]
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_sup]
    change U.toSubmodule ⊔ V.toSubmodule = ⊤
    rw [eq_top_iff]
    intro x _
    simp only [Submodule.mem_sup, V, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨Q x, hQ_mem x, x - Q x, ?_, by abel⟩
    rw [map_sub, hQ_id (Q x) (hQ_mem x), sub_self]

lemma branching_eq_finrank {n m : ℕ}
    (ρ : Representation ℂ H (Fin n → ℂ)) (hρ : ContinuousAction ρ)
    (σ : Representation ℂ H (Fin m → ℂ)) (hσ : ContinuousAction σ) :
    branchingCoefficient ρ σ =
      (Module.finrank ℂ (Representation.IntertwiningMap σ ρ) : ℂ) := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have : IsProbabilityMeasure (compactHaar H) := compactHaar_isProb
  have : (compactHaar H).IsMulLeftInvariant := compactHaar_leftInv
  let Hom := (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)
  let conjFn : H → Hom → Hom := fun h T =>
    (ρ h).toContinuousLinearMap.comp (T.comp (σ h⁻¹).toContinuousLinearMap)
  have hconj_int : ∀ T : Hom, Integrable (fun h => conjFn h T) (compactHaar H) := fun T => by
    have hcont : Continuous (fun h => conjFn h T) :=
      hρ.clm_comp (continuous_const.clm_comp (continuous_toCLM_inv σ hσ))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Av : Hom →ₗ[ℂ] Hom :=
    { toFun := fun T => ∫ h, conjFn h T ∂compactHaar H
      map_add' := fun T1 T2 => by
        have hadd : (fun h => conjFn h (T1 + T2)) = fun h => conjFn h T1 + conjFn h T2 := by
          funext h; ext x; simp [conjFn]
        rw [hadd, integral_add (hconj_int T1) (hconj_int T2)]
      map_smul' := fun c T => by
        have hsmul : (fun h => conjFn h (c • T)) = fun h => c • conjFn h T := by
          funext h; ext x; simp [conjFn]
        rw [hsmul, integral_smul]; rfl }
  have hAv_equiv : ∀ (T : Hom) (g : H), conjFn g (Av T) = Av T := by
    intro T g
    let L : Hom →L[ℂ] Hom :=
      (ContinuousLinearMap.compL ℂ (Fin m → ℂ) (Fin n → ℂ) (Fin n → ℂ) (ρ g).toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℂ (Fin m → ℂ) (Fin m → ℂ) (Fin n → ℂ)).flip (σ g⁻¹).toContinuousLinearMap)
    have h1 := ContinuousLinearMap.integral_comp_comm L (hconj_int T)
    change L (∫ h, conjFn h T ∂compactHaar H) = ∫ h, conjFn h T ∂compactHaar H
    rw [← h1]
    rw [← integral_mul_left_eq_self (fun h => conjFn h T) g]
    congr 1; funext h
    apply ContinuousLinearMap.ext; intro x
    simp [L, conjFn, mul_inv_rev, map_mul]; rfl
  have hAv_fix : ∀ T : Hom, (∀ g : H, conjFn g T = T) → Av T = T := by
    intro T hT
    change ∫ h, conjFn h T ∂compactHaar H = T
    have hconst : (fun h => conjFn h T) = fun _ => T := funext hT
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hAv_idemp : Av ∘ₗ Av = Av := by
    apply LinearMap.ext; intro T
    exact hAv_fix (Av T) (hAv_equiv T)
  have htrace1 : LinearMap.trace ℂ Hom Av = (Module.finrank ℂ (LinearMap.range Av) : ℂ) :=
    trace_eq_finrank_range_of_idemp Av hAv_idemp
  have htrace2 : LinearMap.trace ℂ Hom Av = branchingCoefficient ρ σ := by
    let eHom : Hom ≃ₗ[ℂ] (Fin n × Fin m → ℂ) :=
      { toFun := fun T p => T (Pi.single p.2 1) p.1
        invFun := fun v =>
          LinearMap.toContinuousLinearMap
            { toFun := fun x i => ∑ j : Fin m, v (i, j) * x j
              map_add' := fun x y => by ext i; simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c x => by ext i; simp [Finset.mul_sum, mul_left_comm] }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun T => by
          apply ContinuousLinearMap.ext; intro x; ext i
          have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℂ) := by
            ext k; simp [Pi.single_apply]
          conv_rhs => rw [hx]
          simp [map_sum, map_smul, mul_comm]
        right_inv := fun v => by
          ext ⟨i, j⟩
          change ∑ k : Fin m, v (i, k) * (Pi.single j (1 : ℂ) : Fin m → ℂ) k = v (i, j)
          simp [Pi.single_apply] }
    let b : Module.Basis (Fin n × Fin m) ℂ Hom := (Pi.basisFun ℂ (Fin n × Fin m)).map eHom.symm
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    have hterm : ∀ p : Fin n × Fin m,
        LinearMap.toMatrix b b Av p p =
          ∫ h, (ρ h (Pi.single p.1 1) p.1 * σ h⁻¹ (Pi.single p.2 1) p.2) ∂compactHaar H := by
      intro ⟨i, j⟩
      rw [LinearMap.toMatrix_apply]
      let eval_ij : Hom →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ (Fin n → ℂ) (Pi.single j 1))
      have hrepr : ∀ T : Hom, b.repr T (i, j) = eval_ij T := fun _ => rfl
      rw [hrepr (Av (b (i, j)))]
      have hcomm := ContinuousLinearMap.integral_comp_comm eval_ij (hconj_int (b (i, j)))
      change eval_ij (∫ h, conjFn h (b (i, j)) ∂compactHaar H) = _
      rw [← hcomm]
      congr 1; funext h
      have hbij : ∀ x : Fin m → ℂ, b (i, j) x = x j • Pi.single i 1 := fun x => by
        ext k
        simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, eHom, LinearEquiv.coe_symm_mk]
        change ∑ l : Fin m, (Pi.single (i, j) (1 : ℂ) : Fin n × Fin m → ℂ) (k, l) * x l =
          x j * (Pi.single i (1 : ℂ) : Fin n → ℂ) k
        by_cases hki : k = i <;> simp [hki, Pi.single_apply]
      change (ρ h (b (i, j) (σ h⁻¹ (Pi.single j 1)))) i = _
      rw [hbij, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [Matrix.diag_apply]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    rw [← integral_finset_sum]
    · unfold branchingCoefficient
      congr 1; funext h
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Representation.character, Representation.character,
        LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
        LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m)), Matrix.trace, Matrix.trace]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => by
        simp [LinearMap.toMatrix_apply]
    · intro p _
      have hcont : Continuous (fun h => ρ h (Pi.single p.1 1) p.1 * σ h⁻¹ (Pi.single p.2 1) p.2) := by
        have h1 : Continuous (fun h => ((ρ h).toContinuousLinearMap (Pi.single p.1 (1 : ℂ))) p.1) :=
          (continuous_apply p.1).comp
            (ContinuousLinearMap.apply ℂ (Fin n → ℂ) (Pi.single p.1 (1 : ℂ) : Fin n → ℂ) |>.continuous.comp hρ)
        have h2 : Continuous (fun h => ((σ h⁻¹).toContinuousLinearMap (Pi.single p.2 (1 : ℂ))) p.2) :=
          (continuous_apply p.2).comp
            (ContinuousLinearMap.apply ℂ (Fin m → ℂ) (Pi.single p.2 (1 : ℂ) : Fin m → ℂ) |>.continuous.comp
              (continuous_toCLM_inv σ hσ))
        exact h1.mul h2
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let eRange : LinearMap.range Av ≃ₗ[ℂ] Representation.IntertwiningMap σ ρ :=
    { toFun := fun T =>
        { toLinearMap := T.1.toLinearMap
          isIntertwining' := fun g => by
            rcases T.2 with ⟨S, hS⟩
            have h1 : conjFn g T.1 = T.1 := by rw [← hS]; exact hAv_equiv S g
            apply LinearMap.ext; intro x
            have h2 := congrArg (fun f : Hom => f (σ g x)) h1
            change ρ g (T.1 (σ g⁻¹ (σ g x))) = T.1 (σ g x) at h2
            rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2
            exact h2.symm }
      invFun := fun f =>
        ⟨f.toLinearMap.toContinuousLinearMap, ⟨f.toLinearMap.toContinuousLinearMap,
          hAv_fix f.toLinearMap.toContinuousLinearMap fun g => by
            apply ContinuousLinearMap.ext; intro x
            simp only [conjFn, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
            have h1 := DFunLike.congr_fun (f.isIntertwining' g) (σ g⁻¹ x)
            simp only [LinearMap.comp_apply] at h1
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h1
            exact h1.symm⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun T => by apply Subtype.ext; ext x; rfl
      right_inv := fun f => by ext x; rfl }
  rw [← htrace2, htrace1, eRange.finrank_eq]

end Averaging

end OMA.P_mo_303540

theorem OMA.solution : type_of% @OMA.S_mo_303540.main := by
  intro G H _ _ _ _ _ _ i n ρ hρ
  refine ⟨OMA.P_mo_303540.isSemisimple_of_continuous (ρ.comp i) hρ, fun {_} σ hσ _ => ?_⟩
  exact OMA.P_mo_303540.branching_eq_finrank (ρ.comp i) hρ σ hσ

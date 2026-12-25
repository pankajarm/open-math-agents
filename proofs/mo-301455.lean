import OMAStatements.S_mo_301455

noncomputable section

open MeasureTheory Filter OMA.S_mo_301455

private lemma graph_injective {X : Type} : Function.Injective (@graph X) := by
  intro g₁ g₂ h
  funext x
  have hx : Sum.inl (x, g₁ x) ∈ graph g₂ := by
    rw [← h]
    exact ⟨x, rfl⟩
  rcases hx with ⟨x', hx'⟩
  have hpair := Sum.inl.inj hx'
  have h1 : x' = x := congrArg Prod.fst hpair
  have h2 : g₂ x' = g₁ x := congrArg Prod.snd hpair
  simpa [h1] using h2.symm

private lemma pointCode_injective {X : Type} : Function.Injective (@pointCode X) := by
  intro g₁ g₂ h
  have h2 : graph g₁ = graph g₂ := by
    have := Sigma.mk.inj h
    exact eq_of_heq this.2
  exact graph_injective h2

private lemma dualGraph_injective {X : Type} {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {f : V →ₗ[ℝ] (X → ℝ)} (hf : Function.Injective f) :
    Function.Injective (dualGraph f) := by
  intro T₁ T₂ h
  have hset :
      Set.range (fun v => (insert (Sum.inr (T₁ v)) (graph (f v)) : Set ((X × ℝ) ⊕ ℝ))) =
      Set.range (fun v => (insert (Sum.inr (T₂ v)) (graph (f v)) : Set ((X × ℝ) ⊕ ℝ))) := by
    exact eq_of_heq (Sigma.mk.inj h).2
  ext v
  have hv : insert (Sum.inr (T₁ v)) (graph (f v)) ∈
      Set.range (fun w => (insert (Sum.inr (T₂ w)) (graph (f w)) : Set ((X × ℝ) ⊕ ℝ))) := by
    rw [← hset]
    exact ⟨v, rfl⟩
  rcases hv with ⟨w, hw⟩
  dsimp only at hw
  have hgraph : graph (f v) = graph (f w) := by
    ext z
    cases z with
    | inl p =>
      have hz : (Sum.inl p : (X × ℝ) ⊕ ℝ) ∈ insert (Sum.inr (T₂ w)) (graph (f w)) ↔
          (Sum.inl p : (X × ℝ) ⊕ ℝ) ∈ insert (Sum.inr (T₁ v)) (graph (f v)) := by
        rw [hw]
      simpa using hz.symm
    | inr r =>
      constructor
      · rintro ⟨x, hx⟩; cases hx
      · rintro ⟨x, hx⟩; cases hx
  have hvw : v = w := hf (graph_injective hgraph)
  subst hvw
  have hr : (Sum.inr (T₁ v) : (X × ℝ) ⊕ ℝ) ∈ insert (Sum.inr (T₂ v)) (graph (f v)) := by
    rw [hw]
    exact Set.mem_insert _ _
  rcases hr with hr | ⟨x, hx⟩
  · exact Sum.inr.inj hr
  · cases hx

private lemma pairing_injective {X : Type} [MeasurableSpace X] {μ : Measure X}
    {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {j : V →L[ℝ] Lp ℝ 2 μ} (hdense : DenseRange j) :
    Function.Injective (pairing j) := by
  intro h₁ h₂ h
  have h0 : ∀ v : V, inner ℝ (h₁ - h₂) (j v) = 0 := by
    intro v
    have hv := DFunLike.congr_fun h v
    simp only [pairing, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] at hv
    rw [inner_sub_left, hv, sub_self]
  have hall : ∀ y : Lp ℝ 2 μ, inner ℝ (h₁ - h₂) y = 0 := by
    have hcont : Continuous (fun y : Lp ℝ 2 μ => inner ℝ (h₁ - h₂) y) :=
      continuous_const.inner continuous_id
    have heq : (fun y : Lp ℝ 2 μ => inner ℝ (h₁ - h₂) y) = fun _ => (0 : ℝ) :=
      hdense.equalizer hcont continuous_const (funext h0)
    exact congrFun heq
  have hself : inner ℝ (h₁ - h₂) (h₁ - h₂) = 0 := hall (h₁ - h₂)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private lemma exists_linear_section {X : Type} [MeasurableSpace X] {μ : Measure X}
    {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (f : V →ₗ[ℝ] (X → ℝ)) (j : V →L[ℝ] Lp ℝ 2 μ)
    (hj : Function.Injective j) (hfj : ∀ v, f v =ᵐ[μ] (j v : X → ℝ)) :
    ∃ s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ),
      (∀ a, s a =ᵐ[μ] (a : X → ℝ)) ∧ (∀ v, s (j v).val = f v) := by
  let jA : V →ₗ[ℝ] (X →ₘ[μ] ℝ) :=
    { toFun := fun v => (j v).val
      map_add' := fun u v => by rw [map_add]; rfl
      map_smul' := fun r v => by rw [map_smul]; rfl }
  have hjA : Function.Injective jA := fun u v h => hj (Subtype.ext h)
  let W : Submodule ℝ (X →ₘ[μ] ℝ) := LinearMap.range jA
  let eW : V ≃ₗ[ℝ] W := LinearEquiv.ofInjective jA hjA
  let sW : W →ₗ[ℝ] (X → ℝ) := f.comp eW.symm.toLinearMap
  have hsW_apply : ∀ v : V, sW ⟨jA v, ⟨v, rfl⟩⟩ = f v := by
    intro v
    change f (eW.symm (eW v)) = f v
    simp
  have hsW_ae : ∀ w : W, sW w =ᵐ[μ] ((w : X →ₘ[μ] ℝ) : X → ℝ) := by
    intro w
    rcases w.2 with ⟨v, hv⟩
    have hw : w = ⟨jA v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
    rw [hw, hsW_apply]
    exact hfj v
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let b := Module.Basis.ofVectorSpace ℝ W'
  let sW' : W' →ₗ[ℝ] (X → ℝ) := b.constr ℝ (fun i => ((b i : X →ₘ[μ] ℝ) : X → ℝ))
  have hsW'_ae : ∀ w' : W', sW' w' =ᵐ[μ] ((w' : X →ₘ[μ] ℝ) : X → ℝ) := by
    let G : Submodule ℝ W' :=
      { carrier := {w' | sW' w' =ᵐ[μ] ((w' : X →ₘ[μ] ℝ) : X → ℝ)}
        zero_mem' := by
          change sW' 0 =ᵐ[μ] ((0 : X →ₘ[μ] ℝ) : X → ℝ)
          rw [map_zero]
          exact AEEqFun.coeFn_zero.symm
        add_mem' := by
          intro x y hx hy
          change sW' x =ᵐ[μ] ((x : X →ₘ[μ] ℝ) : X → ℝ) at hx
          change sW' y =ᵐ[μ] ((y : X →ₘ[μ] ℝ) : X → ℝ) at hy
          change sW' (x + y) =ᵐ[μ] (((x + y : W') : X →ₘ[μ] ℝ) : X → ℝ)
          rw [map_add]
          exact (hx.add hy).trans (AEEqFun.coeFn_add (x : X →ₘ[μ] ℝ) (y : X →ₘ[μ] ℝ)).symm
        smul_mem' := by
          intro r x hx
          change sW' x =ᵐ[μ] ((x : X →ₘ[μ] ℝ) : X → ℝ) at hx
          change sW' (r • x) =ᵐ[μ] (((r • x : W') : X →ₘ[μ] ℝ) : X → ℝ)
          rw [map_smul]
          exact (hx.const_smul r).trans (AEEqFun.coeFn_smul r (x : X →ₘ[μ] ℝ)).symm }
    have htop : (⊤ : Submodule ℝ W') ≤ G := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change sW' (b i) =ᵐ[μ] ((b i : X →ₘ[μ] ℝ) : X → ℝ)
      rw [b.constr_basis]
    intro w'
    exact htop trivial
  let e : (W × W') ≃ₗ[ℝ] (X →ₘ[μ] ℝ) := Submodule.prodEquivOfIsCompl W W' hcompl
  let s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ) := (sW.coprod sW').comp e.symm.toLinearMap
  refine ⟨s, ?_, ?_⟩
  · intro a
    have hsplit : (e.symm a).1.val + (e.symm a).2.val = a := e.apply_symm_apply a
    have h1 := hsW_ae (e.symm a).1
    have h2 := hsW'_ae (e.symm a).2
    have hadd : s a = sW (e.symm a).1 + sW' (e.symm a).2 := rfl
    have h3 : (((e.symm a).1.val : X → ℝ) + ((e.symm a).2.val : X → ℝ)) =ᵐ[μ] (a : X → ℝ) := by
      have h3' := (AEEqFun.coeFn_add (e.symm a).1.val (e.symm a).2.val).symm
      rw [hsplit] at h3'
      exact h3'
    rw [hadd]
    exact (h1.add h2).trans h3
  · intro v
    let w : W := ⟨jA v, ⟨v, rfl⟩⟩
    have he : e (w, 0) = jA v := by
      change w.val + (0 : W').val = jA v
      simp [w]
    have hsymm : e.symm (jA v) = (w, 0) := by
      apply e.injective
      rw [e.apply_symm_apply, he]
    change sW (e.symm (jA v)).1 + sW' (e.symm (jA v)).2 = f v
    rw [hsymm]
    simp [w, hsW_apply]

private lemma germ_map_injective {I α β : Type} {U : Filter I} {g : α → β}
    (hg : Function.Injective g) : Function.Injective (Germ.map (l := U) g) := by
  intro x y h
  refine Germ.inductionOn₂ x y (fun a b hab => ?_) h
  rw [Germ.map_coe, Germ.map_coe, Germ.coe_eq] at hab
  rw [Germ.coe_eq]
  exact hab.mono fun i hi => hg hi

private lemma evalStar_injective {I X : Type} [MeasurableSpace X] {μ : Measure X}
    (U : Filter I) (s : (X →ₘ[μ] ℝ) →ₗ[ℝ] (X → ℝ)) (hs_inj : Function.Injective s) :
    Function.Injective (evalStar U s) := by
  classical
  intro x y h
  refine Germ.inductionOn₂ x y (fun a b hab => ?_) h
  rw [Germ.coe_eq]
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let u : I → X := fun i =>
      if hex : ∃ u0 : X, s (a i).val u0 ≠ s (b i).val u0 then hex.choose else x₀
    have hu := congrFun hab (u : Germ U X)
    simp only [evalStar, Germ.map₂_coe, Germ.coe_eq] at hu
    refine hu.mono fun i hi => ?_
    have hfun : s (a i).val = s (b i).val := by
      funext x1
      by_contra hne
      have hex : ∃ u0 : X, s (a i).val u0 ≠ s (b i).val u0 := ⟨x1, hne⟩
      have hbad : s (a i).val (u i) ≠ s (b i).val (u i) := by
        simpa [u, hex] using hex.choose_spec
      exact hbad hi
    exact Subtype.ext (hs_inj hfun)
  · refine Filter.Eventually.of_forall fun i => ?_
    have hfun : s (a i).val = s (b i).val := by
      funext x1
      exact (hX ⟨x1⟩).elim
    exact Subtype.ext (hs_inj hfun)

private lemma starSet_inter {I A : Type} (U : Filter I) (B C : Set A) :
    starSet U (B ∩ C) = starSet U B ∩ starSet U C := by
  ext x
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ⟨⟨a, rfl, ha.mono fun _ hi => hi.1⟩, ⟨a, rfl, ha.mono fun _ hi => hi.2⟩⟩
  · rintro ⟨⟨a, rfl, ha⟩, ⟨b, hb_eq, hb⟩⟩
    have hab : a =ᶠ[U] b := Germ.coe_eq.mp hb_eq.symm
    refine ⟨a, rfl, ?_⟩
    filter_upwards [ha, hb, hab] with i hai hbi habi
    exact ⟨hai, habi ▸ hbi⟩

private lemma canonical_of_injective {S E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : E → S) (he : Function.Injective e)
    (j : E →ₗ[ℝ] H) (U : Ultrafilter (Finset S)) (hU : U.toFilter ≤ atTop) :
    canonical e j U.toFilter := by
  classical
  have hfd : ∀ l : Finset S, FiniteDimensional ℝ (stage e j l) := by
    intro l
    have hfin1 : {v : E | e v ∈ l}.Finite :=
      l.finite_toSet.preimage (he.injOn)
    have hfin2 : (j '' {v : E | e v ∈ l}).Finite := hfin1.image j
    exact FiniteDimensional.span_of_finite ℝ hfin2
  have hle_range : ∀ l : Finset S, stage e j l ≤ LinearMap.range j := by
    intro l
    rw [stage, Submodule.span_le]
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  refine ⟨hfd, ?_, ?_, ?_⟩
  · intro h
    constructor
    · rintro ⟨a, ha_eq, ha_mem⟩
      have hconst : a =ᶠ[U.toFilter] fun _ => h := Germ.coe_eq.mp ha_eq
      have hboth : ∀ᶠ l in U.toFilter, a l = h ∧ a l ∈ stage e j l := hconst.and ha_mem
      obtain ⟨l, hl1, hl2⟩ := hboth.exists
      have hmem : h ∈ LinearMap.range j := hl1 ▸ hle_range l hl2
      rcases hmem with ⟨v, hv⟩
      exact ⟨v, hv⟩
    · rintro ⟨v, rfl⟩
      have hat : ∀ᶠ l in (atTop : Filter (Finset S)), j v ∈ stage e j l :=
        Filter.eventually_atTop.mpr ⟨{e v}, fun l hl =>
          Submodule.subset_span ⟨v, hl (Finset.mem_singleton_self (e v)), rfl⟩⟩
      exact ⟨fun _ => j v, rfl, hU hat⟩
  · intro x hx
    rcases hx with ⟨a, rfl, ha⟩
    let b : Finset S → E := fun l =>
      if h : ∃ v : E, j v = a l then h.choose else 0
    refine ⟨(b : Germ U.toFilter E), ?_⟩
    rw [Germ.map_coe, Germ.coe_eq]
    refine ha.mono fun l hl => ?_
    have hex : ∃ v : E, j v = a l := hle_range l hl
    simpa [b, hex] using hex.choose_spec
  · have hproj_exists : ∀ l : Finset S, (stage e j l).HasOrthogonalProjection := fun l => by
      have : FiniteDimensional ℝ (stage e j l) := hfd l
      have : CompleteSpace (stage e j l) := FiniteDimensional.complete ℝ (stage e j l)
      exact Submodule.HasOrthogonalProjection.ofCompleteSpace (stage e j l)
    let proj : Finset S → (H →ₗ[ℝ] H) := fun l =>
      @Submodule.starProjection ℝ H _ _ _ (stage e j l) (hproj_exists l) |>.toLinearMap
    have hproj_mem : ∀ l h, proj l h ∈ stage e j l := fun l h =>
      @Submodule.starProjection_apply_mem ℝ H _ _ _ (stage e j l) (hproj_exists l) h
    have hproj_inner : ∀ l h w, w ∈ stage e j l → inner ℝ (proj l h) w = inner ℝ h w := by
      intro l h w hw
      have h0 := @Submodule.starProjection_inner_eq_zero ℝ H _ _ _ (stage e j l) (hproj_exists l) h w hw
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0.symm
    let P : Germ U.toFilter H →ₗ[ℝ] Germ U.toFilter H :=
      { toFun := fun x => Germ.map₂ (fun (f : H →ₗ[ℝ] H) (h : H) => f h) (proj : Germ U.toFilter (H →ₗ[ℝ] H)) x
        map_add' := fun x y => by
          refine Germ.inductionOn₂ x y fun a b => ?_
          change (fun l => proj l (a l + b l) : Germ U.toFilter H) =
            (fun l => proj l (a l) + proj l (b l) : Germ U.toFilter H)
          rw [Germ.coe_eq]
          exact Filter.Eventually.of_forall fun l => (proj l).map_add (a l) (b l)
        map_smul' := fun r x => by
          refine Germ.inductionOn x fun a => ?_
          change (fun l => proj l (r • a l) : Germ U.toFilter H) =
            (fun l => r • proj l (a l) : Germ U.toFilter H)
          rw [Germ.coe_eq]
          exact Filter.Eventually.of_forall fun l => (proj l).map_smul r (a l) }
    refine ⟨P, fun x y => ?_⟩
    refine Germ.inductionOn₂ x y fun a b => ?_
    have hPa : P (a : Germ U.toFilter H) = (fun l => proj l (a l) : Germ U.toFilter H) := rfl
    have hP_inside : inside U.toFilter (stage e j) (P (a : Germ U.toFilter H)) :=
      ⟨fun l => proj l (a l), hPa.symm, Filter.Eventually.of_forall fun l => hproj_mem l (a l)⟩
    have hP_orth : ∀ z, inside U.toFilter (stage e j) z →
        Germ.map₂ (inner ℝ) (P (a : Germ U.toFilter H)) z =
        Germ.map₂ (inner ℝ) (a : Germ U.toFilter H) z := by
      rintro z ⟨c, rfl, hc⟩
      rw [hPa, Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq]
      exact hc.mono fun l hl => hproj_inner l (a l) (c l) hl
    constructor
    · intro hEq
      rw [← hEq]
      exact ⟨hP_inside, hP_orth⟩
    · rintro ⟨⟨b', hb'_eq, hb'_mem⟩, horth⟩
      have hbb' : b =ᶠ[U.toFilter] b' := Germ.coe_eq.mp hb'_eq.symm
      have hb_mem : ∀ᶠ l in U.toFilter, b l ∈ stage e j l := by
        filter_upwards [hbb', hb'_mem] with l h1 h2
        exact h1 ▸ h2
      let c : Finset S → H := fun l => proj l (a l) - b l
      have hc_inside : inside U.toFilter (stage e j) (c : Germ U.toFilter H) := by
        refine ⟨c, rfl, ?_⟩
        filter_upwards [hb_mem] with l hl
        exact (stage e j l).sub_mem (hproj_mem l (a l)) hl
      have h1 := hP_orth (c : Germ U.toFilter H) hc_inside
      have h2 := horth (c : Germ U.toFilter H) hc_inside
      have h12 : Germ.map₂ (inner ℝ) (P (a : Germ U.toFilter H)) (c : Germ U.toFilter H) =
          Germ.map₂ (inner ℝ) (b : Germ U.toFilter H) (c : Germ U.toFilter H) :=
        h1.trans h2.symm
      rw [hPa, Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq] at h12
      rw [hPa, Germ.coe_eq]
      refine h12.mono fun l hl => ?_
      have h0 : inner ℝ (proj l (a l) - b l) (proj l (a l) - b l) = 0 := by
        rw [inner_sub_left]
        exact sub_eq_zero.mpr hl
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem OMA.solution : type_of% @OMA.S_mo_301455.main := by
  classical
  intro X _ μ V _ _ _ _ f j hf hdense hfj
  constructor
  · intro hj
    obtain ⟨s, hs_ae, hsj⟩ := exists_linear_section f j hj hfj
    have hs_inj : Function.Injective s := by
      intro a₁ a₂ h
      exact AEEqFun.ext ((hs_ae a₁).symm.trans (h ▸ hs_ae a₂))
    have hclass_inj : Function.Injective (classCode s) :=
      pointCode_injective.comp hs_inj
    have hhilb_inj : Function.Injective (hilbertCode s) :=
      hclass_inj.comp Subtype.val_injective
    have hpair_inj : Function.Injective (pairing j) := pairing_injective hdense
    have hdual_inj : Function.Injective (dualGraph f) := dualGraph_injective hf
    let d : (V →L[ℝ] ℝ) → UniverseOf X := fun T =>
      if h : ∃ h0, pairing j h0 = T then hilbertCode s h.choose else dualGraph f T
    have hd_pair : ∀ h : Lp ℝ 2 μ, d (pairing j h) = hilbertCode s h := by
      intro h
      have hex : ∃ h0, pairing j h0 = pairing j h := ⟨h, rfl⟩
      simp only [d, dif_pos hex]
      congr 1
      exact hpair_inj hex.choose_spec
    have hd_not : ∀ T, T ∉ Set.range (pairing j) → d T = dualGraph f T := by
      intro T hT
      have hnex : ¬ ∃ h0, pairing j h0 = T := hT
      simp only [d, dif_neg hnex]
    have hd_inj : Function.Injective d := by
      intro T₁ T₂ hEq
      by_cases h1 : ∃ h0, pairing j h0 = T₁ <;> by_cases h2 : ∃ h0, pairing j h0 = T₂
      · simp only [d, dif_pos h1, dif_pos h2] at hEq
        have hc := hhilb_inj hEq
        rw [← h1.choose_spec, ← h2.choose_spec, hc]
      · simp only [d, dif_pos h1, dif_neg h2] at hEq
        have hfst : (1 : ℕ) = 2 := congrArg Sigma.fst hEq
        omega
      · simp only [d, dif_neg h1, dif_pos h2] at hEq
        have hfst : (2 : ℕ) = 1 := congrArg Sigma.fst hEq
        omega
      · simp only [d, dif_neg h1, dif_neg h2] at hEq
        exact hdual_inj hEq
    refine ⟨s, d, hs_ae, hsj, hclass_inj, hhilb_inj, hd_inj, ?_, hd_pair, hd_not, ?_, ?_, ?_⟩
    · intro v
      simp only [hilbertCode, classCode, hsj]
    · intro h
      constructor
      · rintro ⟨a, ha_loc, ha_eq⟩
        have hEq : a = h.val := hclass_inj ha_eq
        simpa [localClasses, hEq] using ha_loc
      · intro hloc
        exact ⟨h.val, hloc, rfl⟩
    · exact ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
    · intro U hU
      refine ⟨germ_map_injective hhilb_inj, germ_map_injective hd_inj,
        evalStar_injective U.toFilter s hs_inj, ?_, ?_, ?_, ?_⟩
      · intro a
        refine Germ.inductionOn a fun av => ?_
        funext z
        refine Germ.inductionOn z fun zv => ?_
        simp only [evalStar, Germ.map_coe, Germ.map₂_coe]
        rw [Germ.coe_eq]
        exact Filter.Eventually.of_forall fun i => congrFun (hsj (av i)) (zv i)
      · intro x
        refine Germ.inductionOn x fun xv => ?_
        simp only [Germ.map_coe]
        rw [Germ.coe_eq]
        exact Filter.Eventually.of_forall fun i => hd_pair (xv i)
      · exact starSet_inter U.toFilter (classCode s '' localClasses μ) (Set.range (hilbertCode s))
      · exact canonical_of_injective (fun v => pointCode (f v))
          (pointCode_injective.comp hf) j.toLinearMap U hU
  · rintro ⟨s, _, _, hsj, _⟩ v₁ v₂ h
    apply hf
    rw [← hsj v₁, ← hsj v₂, h]

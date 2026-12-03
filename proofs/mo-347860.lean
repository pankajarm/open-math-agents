import OMAStatements.S_mo_347860

open CategoryTheory Opposite TopologicalSpace OMA.S_mo_347860

private lemma restrictSection_comp {X : TopCat} (S : X.Sheaf (Type _))
    {U V W : Opens X} (h₁ : W ≤ V) (h₂ : V ≤ U) (s : S.1.obj (op U)) :
    restrictSection S h₁ (restrictSection S h₂ s) = restrictSection S (h₁.trans h₂) s := by
  simp only [restrictSection, ← FunctorToTypes.map_comp_apply]
  rfl

private lemma restrictSection_self {X : TopCat} (S : X.Sheaf (Type _))
    {V : Opens X} (s : S.1.obj (op V)) :
    restrictSection S le_rfl s = s := by
  simp only [restrictSection]
  change S.1.map (𝟙 (op V)) s = s
  rw [S.1.map_id]
  rfl

private lemma eq_of_locally_eq_types {X : TopCat} (S : X.Sheaf (Type _))
    (D : Set (Opens X)) (s t : S.1.obj (op (⨆ W : D, W.1)))
    (h : ∀ W : D,
      restrictSection S (le_iSup (fun T : D => T.1) W) s =
      restrictSection S (le_iSup (fun T : D => T.1) W) t) :
    s = t := by
  let U : D → Opens X := fun W => W.1
  let sf : ∀ W : D, S.1.obj (op (U W)) := fun W => S.1.map (Opens.leSupr U W).op s
  have hcompat : TopCat.Presheaf.IsCompatible S.1 U sf := by
    intro W₁ W₂
    simp only [sf, ← FunctorToTypes.map_comp_apply]
    rfl
  obtain ⟨gl, -, huniq⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.cond sf hcompat
  have hs : s = gl := huniq s (fun _ => rfl)
  have ht : t = gl := huniq t (fun W => (h W).symm)
  exact hs.trans ht.symm

private def fromPartial {X : TopCat} (S : X.Sheaf (Type _)) (U : Opens X)
    (p : PartialSection S U) : SubsingletonSections S U where
  sections W := {t | ∃ h : W ≤ p.1.1, restrictSection S h p.2 = t}
  within := fun ⟨h, _⟩ => h.trans p.1.2
  unique := fun _ _ ⟨_, e₁⟩ _ ⟨_, e₂⟩ => by rw [← e₁, ← e₂]
  restrict := fun h' _ ⟨h, e⟩ => ⟨h'.trans h, by rw [← e, restrictSection_comp]⟩
  local_mem := fun D s hs => by
    have hle : (⨆ W : D, W.1) ≤ p.1.1 := iSup_le fun W => (hs W).choose
    refine ⟨hle, eq_of_locally_eq_types S D (restrictSection S hle p.2) s fun W => ?_⟩
    rw [restrictSection_comp]
    exact (hs W).choose_spec

private lemma describes_fromPartial {X : TopCat} (S : X.Sheaf (Type _)) (U : Opens X)
    (p : PartialSection S U) : Describes (fromPartial S U p) p :=
  fun _ _ => Iff.rfl

private lemma fromPartial_eq_of_describes {X : TopCat} {S : X.Sheaf (Type _)} {U : Opens X}
    {A : SubsingletonSections S U} {p : PartialSection S U} (h : Describes A p) :
    fromPartial S U p = A := by
  rcases A with ⟨secs, _, _, _, _⟩
  change SubsingletonSections.mk _ _ _ _ _ = SubsingletonSections.mk _ _ _ _ _
  congr 1
  funext W
  ext t
  exact (h W t).symm

private lemma describes_unique {X : TopCat} {S : X.Sheaf (Type _)} {U : Opens X}
    {A : SubsingletonSections S U} {p₁ p₂ : PartialSection S U}
    (h₁ : Describes A p₁) (h₂ : Describes A p₂) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨V₁, hV₁⟩, s₁⟩
  rcases p₂ with ⟨⟨V₂, hV₂⟩, s₂⟩
  have hm₁ : s₁ ∈ A.sections V₁ := (h₁ V₁ s₁).mpr ⟨le_rfl, restrictSection_self S s₁⟩
  have hm₂ : s₂ ∈ A.sections V₂ := (h₂ V₂ s₂).mpr ⟨le_rfl, restrictSection_self S s₂⟩
  obtain ⟨h12, e12⟩ := (h₂ V₁ s₁).mp hm₁
  obtain ⟨h21, _⟩ := (h₁ V₂ s₂).mp hm₂
  have hVeq : V₁ = V₂ := le_antisymm h12 h21
  subst hVeq
  have hs : s₂ = s₁ := by
    rw [← restrictSection_self S s₂]
    exact e12
  subst hs
  rfl

private lemma exists_describes {X : TopCat} (S : X.Sheaf (Type _)) (U : Opens X)
    (A : SubsingletonSections S U) : ∃ p : PartialSection S U, Describes A p := by
  let D : Set (Opens X) := {W : Opens X | (A.sections W).Nonempty}
  let V : Opens X := ⨆ W : D, W.1
  have hVU : V ≤ U := iSup_le fun W => by
    obtain ⟨s, hs⟩ := W.2
    exact A.within hs
  let sf : ∀ W : D, S.1.obj (op W.1) := fun W => Classical.choose W.2
  have hsf : ∀ W : D, sf W ∈ A.sections W.1 := fun W => Classical.choose_spec W.2
  have hcompat : TopCat.Presheaf.IsCompatible S.1 (fun W : D => W.1) sf := by
    intro W₁ W₂
    have hm₁ : restrictSection S (inf_le_left : W₁.1 ⊓ W₂.1 ≤ W₁.1) (sf W₁) ∈
        A.sections (W₁.1 ⊓ W₂.1) := A.restrict inf_le_left (hsf W₁)
    have hm₂ : restrictSection S (inf_le_right : W₁.1 ⊓ W₂.1 ≤ W₂.1) (sf W₂) ∈
        A.sections (W₁.1 ⊓ W₂.1) := A.restrict inf_le_right (hsf W₂)
    exact A.unique (W₁.1 ⊓ W₂.1) hm₁ hm₂
  obtain ⟨s, hs_glue, -⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.cond sf hcompat
  have hs_mem : s ∈ A.sections V := by
    refine A.local_mem D s fun W => ?_
    have hgw : restrictSection S (le_iSup (fun T : D => T.1) W) s = sf W := hs_glue W
    rw [hgw]
    exact hsf W
  refine ⟨⟨⟨V, hVU⟩, s⟩, fun W t => ⟨fun ht => ?_, fun ⟨hWV, e⟩ => by
    rw [← e]; exact A.restrict hWV hs_mem⟩⟩
  have hWD : W ∈ D := ⟨t, ht⟩
  have hWV : W ≤ V := le_iSup (fun T : D => T.1) ⟨W, hWD⟩
  refine ⟨hWV, A.unique W (A.restrict hWV hs_mem) ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_347860.main := by
  intro X S U
  classical
  refine ⟨{
    toFun := fun A => Classical.choose (exists_describes S U A)
    invFun := fun p => fromPartial S U p
    left_inv := fun A => fromPartial_eq_of_describes (Classical.choose_spec (exists_describes S U A))
    right_inv := fun p =>
      describes_unique (Classical.choose_spec (exists_describes S U (fromPartial S U p)))
        (describes_fromPartial S U p)
  }, fun A => Classical.choose_spec (exists_describes S U A)⟩

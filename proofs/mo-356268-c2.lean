import OMAStatements.S_mo_356268_c2

/-!
Proof of `OMA.S_mo_356268_c2.main`:
1. Verbatim parent proof of `OMA.S_mo_356268.main` (from `proofs/mo-356268.lean` by @yhay81,
   site receipt 44083).
2. For every locally small complete, cocomplete, cartesian closed category `C`:
   - `HasLimits (Grp C)` from Mathlib's `GrpLimits` (`Grp.forget C` creates small limits).
   - `HasZeroObject (Grp C)` because `Grp.trivial C` is both initial and terminal in `Grp C`.
   - `(Grp.forget C).IsRightAdjoint` via explicit construction of the free group object `F(X)`:
     take `S = X ⨐ X` with swap involution `σ`, form the free monoid `W = ∐ (n : ℕ), S^n`
     (using colimit preservation of `tensorLeft` and `tensorRight`), equip `W` with the
     anti-homomorphic word-reversal involution `inv_W`, and take the coequalizer `G` of
     `d₀, d₁ : (W ⊗ S) ⊗ W ⇉ W` inserting `s · σ(s)`. Colimit preservation of `⊗` descends
     `μ_W` and `inv_W` to `G`, making `G` a group object with the universal property of `F(X)`.
   - `HasCoequalizers (Grp C)` via the coequalizer in `C` of `d₀, d₁ : (B.X ⊗ A.X) ⊗ B.X ⇉ B.X`
     sending `(b₁, a, b₂)` to `b₁ · f(a) · b₂` and `b₁ · g(a) · b₂`.
   - `HasCoproducts.{0} (Grp C)` from free group objects and coequalizers in `Grp C` (using the
     automatic unit-preservation of multiplicative morphisms between internal group objects),
     yielding `HasColimits (Grp C)` via `has_colimits_of_hasCoequalizers_and_coproducts`.
3. Exact characterization of cartesian closedness of `Grp C`:
   - Since `Grp C` has a zero object, `uniqueHomsetOfZero` forces every Hom-set to be a singleton
     if `Grp C` is cartesian closed; conversely, singleton Hom-sets make the constant functor
     `Grp.trivial C` right adjoint to every `tensorLeft A`.
   - Failure for `C = Type 0` via `Multiplicative ℤ` under `grpTypeEquivalenceGrp`.
   - Realization by the nontrivial complete, cocomplete, cartesian closed category `ULift.{1} Bool`
     (the two-element Boolean algebra), where `Grp C` is thin and pointed, hence cartesian closed.

Credit: @pankajarm (corrected edition and proofs of general completeness, cocompleteness,
pointedness, left adjoint to `Grp.forget C`, exact cartesian closedness characterization, and
examples); preserves the `GrpCat.{0}` proof from `proofs/mo-356268.lean` by @yhay81
(site receipt 44083).
-/

noncomputable section

namespace OMA.Mo356268C2

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

section Part1

private lemma part1 :
    ∀ [CartesianMonoidalCategory GrpCat.{0}], IsEmpty (MonoidalClosed GrpCat.{0}) := by
  intro _
  refine ⟨fun hc => ?_⟩
  let X : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  have hU := uniqueHomsetOfZero (C := GrpCat.{0}) X X
  have h : (𝟙 X : X ⟶ X) = GrpCat.ofHom (1 : Multiplicative ℤ →* Multiplicative ℤ) :=
    (hU.uniq _).trans (hU.uniq _).symm
  have h1 := congrArg (fun f : X ⟶ X => f.hom (Multiplicative.ofAdd (1 : ℤ))) h
  change Multiplicative.ofAdd (1 : ℤ) = 1 at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp at h2

end Part1

section InternalAlgebraHelpers

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]

private def mMul {T M : C} [MonObj M] (f g : T ⟶ M) : T ⟶ M :=
  lift f g ≫ MonObj.mul

private def mOne (T M : C) [MonObj M] : T ⟶ M :=
  toUnit T ≫ MonObj.one

private def gInv {T G : C} [GrpObj G] (f : T ⟶ G) : T ⟶ G :=
  f ≫ GrpObj.inv

private lemma comp_mMul {T' T M : C} [MonObj M] (h : T' ⟶ T) (f g : T ⟶ M) :
    h ≫ mMul f g = mMul (h ≫ f) (h ≫ g) := by
  simp [mMul, comp_lift_assoc]

private lemma comp_mOne {T' T M : C} [MonObj M] (h : T' ⟶ T) :
    h ≫ mOne T M = mOne T' M := by
  simp [mOne]

private lemma mMul_comp {T M N : C} [MonObj M] [MonObj N] (f g : T ⟶ M) (h : M ⟶ N)
    [IsMonHom h] :
    mMul f g ≫ h = mMul (f ≫ h) (g ≫ h) := by
  simp [mMul, IsMonHom.mul_hom, lift_map_assoc]

private lemma mOne_comp {T M N : C} [MonObj M] [MonObj N] (h : M ⟶ N) [IsMonHom h] :
    mOne T M ≫ h = mOne T N := by
  simp [mOne, IsMonHom.one_hom]

private lemma mMul_assoc {T M : C} [MonObj M] (f g h : T ⟶ M) :
    mMul (mMul f g) h = mMul f (mMul g h) := by
  let _ : Monoid (T ⟶ M) := CategoryTheory.Hom.monoid
  exact _root_.mul_assoc f g h

private lemma mOne_mul {T M : C} [MonObj M] (f : T ⟶ M) :
    mMul (mOne T M) f = f := by
  let _ : Monoid (T ⟶ M) := CategoryTheory.Hom.monoid
  exact _root_.one_mul f

private lemma mMul_one {T M : C} [MonObj M] (f : T ⟶ M) :
    mMul f (mOne T M) = f := by
  let _ : Monoid (T ⟶ M) := CategoryTheory.Hom.monoid
  exact _root_.mul_one f

private lemma gInv_mul {T G : C} [GrpObj G] (f : T ⟶ G) :
    mMul (gInv f) f = mOne T G := by
  let _ : Group (T ⟶ G) := CategoryTheory.Hom.group
  exact inv_mul_cancel f

private lemma mMul_gInv {T G : C} [GrpObj G] (f : T ⟶ G) :
    mMul f (gInv f) = mOne T G := by
  let _ : Group (T ⟶ G) := CategoryTheory.Hom.group
  exact mul_inv_cancel f

private lemma comp_gInv {T' T G : C} [GrpObj G] (h : T' ⟶ T) (f : T ⟶ G) :
    h ≫ gInv f = gInv (h ≫ f) := by
  simp [gInv, Category.assoc]

private lemma gInv_comp {T G H : C} [GrpObj G] [GrpObj H] (f : T ⟶ G) (h : G ⟶ H)
    [IsMonHom h] :
    gInv f ≫ h = gInv (f ≫ h) := by
  let _ : Group (T ⟶ G) := CategoryTheory.Hom.group
  let _ : Group (T ⟶ H) := CategoryTheory.Hom.group
  exact GrpObj.inv_comp f h

private lemma gInv_mMul {T G : C} [GrpObj G] (f g : T ⟶ G) :
    gInv (mMul f g) = mMul (gInv g) (gInv f) := by
  let _ : Group (T ⟶ G) := CategoryTheory.Hom.group
  exact mul_inv_rev f g

private lemma mMul_eq_self_imp_one {T G : C} [GrpObj G] {e : T ⟶ G}
    (he : mMul e e = e) : e = mOne T G := by
  have h1 : mMul (mMul e e) (gInv e) = mMul e (gInv e) := congrArg (fun x => mMul x (gInv e)) he
  rw [mMul_assoc, mMul_gInv, mMul_one] at h1
  exact h1

private lemma one_hom_of_mul_hom {G H : C} [GrpObj G] [GrpObj H] (h : G ⟶ H)
    (hmul : MonObj.mul ≫ h = (h ⊗ₘ h) ≫ MonObj.mul) :
    MonObj.one ≫ h = MonObj.one := by
  have he : mMul (MonObj.one (X := G) ≫ h) (MonObj.one (X := G) ≫ h) = MonObj.one ≫ h := by
    calc mMul (MonObj.one ≫ h) (MonObj.one ≫ h)
        = lift MonObj.one MonObj.one ≫ (h ⊗ₘ h) ≫ MonObj.mul := by
          simp [mMul, lift_map_assoc]
      _ = lift MonObj.one MonObj.one ≫ MonObj.mul ≫ h := by rw [hmul]
      _ = mMul (mOne (𝟙_ C) G) (mOne (𝟙_ C) G) ≫ h := by
          have h1 : mOne (𝟙_ C) G = MonObj.one := by
            simp [mOne, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C))]
          simp [mMul, h1]
      _ = mOne (𝟙_ C) G ≫ h := by rw [mOne_mul]
      _ = MonObj.one ≫ h := by
          simp [mOne, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C))]
  have h0 := mMul_eq_self_imp_one he
  simpa [mOne, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C))] using h0

end InternalAlgebraHelpers

section ZeroAndCartesianClosed

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]

private def grpFromTrivial (B : Grp C) : Grp.trivial C ⟶ B :=
  Grp.homMk'' MonObj.one
    (Category.id_comp _)
    (by
      change (λ_ (𝟙_ C)).hom ≫ MonObj.one = (MonObj.one ⊗ₘ MonObj.one) ≫ MonObj.mul
      rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one,
        rightUnitor_naturality, unitors_equal])

private def grpToTrivial (A : Grp C) : A ⟶ Grp.trivial C :=
  Grp.homMk'' (toUnit A.X) (toUnit_unique _ _) (toUnit_unique _ _)

private lemma isZero_grpTrivial (C : Type 1) [Category.{0} C] [CartesianMonoidalCategory C] :
    IsZero (Grp.trivial C) := by
  refine ⟨fun B => ⟨⟨⟨grpFromTrivial B⟩, fun f => ?_⟩⟩,
    fun A => ⟨⟨⟨grpToTrivial A⟩, fun f => ?_⟩⟩⟩
  · ext
    have h1 : MonObj.one (X := 𝟙_ C) ≫ f.hom.hom = MonObj.one := IsMonHom.one_hom f.hom.hom
    exact (Category.id_comp _).symm.trans h1
  · ext
    exact toUnit_unique _ _

private lemma hasZeroObject_grp (C : Type 1) [Category.{0} C] [CartesianMonoidalCategory C] :
    HasZeroObject (Grp C) :=
  ⟨⟨Grp.trivial C, isZero_grpTrivial C⟩⟩

private lemma cartesianClosed_grp_iff (C : Type 1) [Category.{0} C]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory (Grp C)] :
    Nonempty (MonoidalClosed (Grp C)) ↔ ∀ A B : Grp C, Nonempty (Unique (A ⟶ B)) := by
  have _ : HasZeroObject (Grp C) := hasZeroObject_grp C
  constructor
  · rintro ⟨hc⟩ A B
    exact ⟨uniqueHomsetOfZero (C := Grp C) A B⟩
  · intro hU
    refine ⟨⟨fun X => ?_⟩⟩
    let R : Grp C ⥤ Grp C := (Functor.const (Grp C)).obj (Grp.trivial C)
    refine ⟨R, Adjunction.mkOfHomEquiv
      { homEquiv := fun Y Z =>
          let _ : Unique (X ⊗ Y ⟶ Z) := Classical.choice (hU (X ⊗ Y) Z)
          let _ : Unique (Y ⟶ R.obj Z) := Classical.choice (hU Y (R.obj Z))
          Equiv.ofUnique (X ⊗ Y ⟶ Z) (Y ⟶ R.obj Z)
        homEquiv_naturality_left_symm := fun {Y' Y Z} f g => by
          exact ((Classical.choice (hU (X ⊗ Y') Z)).uniq _).trans
            ((Classical.choice (hU (X ⊗ Y') Z)).uniq _).symm
        homEquiv_naturality_right := fun {Y Z Z'} f g => by
          exact ((Classical.choice (hU Y (R.obj Z'))).uniq _).trans
            ((Classical.choice (hU Y (R.obj Z'))).uniq _).symm }⟩

private lemma not_closed_grp_type :
    ∀ [CartesianMonoidalCategory (Grp (Type 0))], IsEmpty (MonoidalClosed (Grp (Type 0))) := by
  intro hinst
  clear hinst
  refine ⟨fun hc => ?_⟩
  have hU := (cartesianClosed_grp_iff (Type 0)).mp ⟨hc⟩
  let A : Grp (Type 0) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Multiplicative ℤ))
  have _ : Unique (A ⟶ A) := Classical.choice (hU A A)
  let zeroHom : A ⟶ A := grpToTrivial A ≫ grpFromTrivial A
  have heq : (𝟙 A : A ⟶ A) = zeroHom := Subsingleton.elim _ _
  have hval := congrArg (fun f : A ⟶ A => f.hom.hom (Multiplicative.ofAdd (1 : ℤ))) heq
  change Multiplicative.ofAdd (1 : ℤ) = (1 : Multiplicative ℤ) at hval
  have h2 := congrArg Multiplicative.toAdd hval
  simp at h2

end ZeroAndCartesianClosed

section NontrivialWitness

private lemma nontrivial_ccc_with_closed_grp :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : CartesianMonoidalCategory C)
      (_ : MonoidalClosed C) (_ : HasLimits C) (_ : HasColimits C),
      (∃ X Y : C, IsEmpty (X ≅ Y)) ∧
      ∀ [CartesianMonoidalCategory (Grp C)], Nonempty (MonoidalClosed (Grp C)) := by
  let C : Type 1 := ULift.{1} Bool
  let hCat : Category.{0} C :=
    { Hom := fun X Y => PLift (X.down ≤ Y.down)
      id := fun _ => ⟨le_rfl⟩
      comp := fun f g => ⟨f.down.trans g.down⟩
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  let _ : Category.{0} C := hCat
  have hHasLimits : HasLimits C := by
    refine ⟨fun J _ => ⟨fun F => ?_⟩⟩
    classical
    let pt : C := ULift.up (decide (∀ j : J, (F.obj j).down = true))
    have hpt_le : ∀ j : J, pt.down ≤ (F.obj j).down := by
      intro j
      dsimp only [pt]
      by_cases h : ∀ k : J, (F.obj k).down = true
      · simp [h]
      · simp [h]
    refine ⟨⟨⟨pt, ⟨fun j => ⟨hpt_le j⟩, fun _ _ _ => rfl⟩⟩,
      { lift := fun s => ⟨by
          dsimp only [pt]
          by_cases h : ∀ k : J, (F.obj k).down = true
          · simp [h]
          · have hnot : ¬ ∀ k : J, (F.obj k).down = true := h
            push Not at h
            obtain ⟨k, hk⟩ := h
            have hs : s.pt.down ≤ (F.obj k).down := (s.π.app k).down
            cases hsp : s.pt.down
            · simp [hnot]
            · rw [hsp] at hs
              cases hfk : (F.obj k).down
              · rw [hfk] at hs; exact absurd (hs rfl) Bool.false_ne_true
              · exact absurd hfk hk⟩
        fac := fun _ _ => rfl
        uniq := fun _ _ _ => rfl }⟩⟩
  have hHasColimits : HasColimits C := by
    refine ⟨fun J _ => ⟨fun F => ?_⟩⟩
    classical
    let pt : C := ULift.up (decide (∃ j : J, (F.obj j).down = true))
    have hle_pt : ∀ j : J, (F.obj j).down ≤ pt.down := by
      intro j
      dsimp only [pt]
      cases hfj : (F.obj j).down
      · exact Bool.false_le _
      · have hex : ∃ k : J, (F.obj k).down = true := ⟨j, hfj⟩
        simp [hex]
    refine ⟨⟨⟨pt, ⟨fun j => ⟨hle_pt j⟩, fun _ _ _ => rfl⟩⟩,
      { desc := fun s => ⟨by
          dsimp only [pt]
          by_cases h : ∃ k : J, (F.obj k).down = true
          · obtain ⟨k, hk⟩ := h
            have hs : (F.obj k).down ≤ s.pt.down := (s.ι.app k).down
            rw [hk] at hs
            simp [show ∃ k : J, (F.obj k).down = true from ⟨k, hk⟩, hs]
          · simp [h]⟩
        fac := fun _ _ => rfl
        uniq := fun _ _ _ => rfl }⟩⟩
  let _ : HasLimits C := hHasLimits
  let _ : HasColimits C := hHasColimits
  let hCart : CartesianMonoidalCategory C := CartesianMonoidalCategory.ofHasFiniteProducts
  let _ : CartesianMonoidalCategory C := hCart
  have htensor_down : ∀ X Z : C, (X ⊗ Z).down = (X.down && Z.down) := by
    intro X Z
    have hleX : (X ⊗ Z).down ≤ X.down := (fst X Z).down
    have hleZ : (X ⊗ Z).down ≤ Z.down := (snd X Z).down
    have hge : (X.down && Z.down) ≤ (X ⊗ Z).down := by
      let W : C := ULift.up (X.down && Z.down)
      have hWX : W ⟶ X := ⟨by
        change (X.down && Z.down) ≤ X.down
        cases X.down <;> cases Z.down <;> decide⟩
      have hWZ : W ⟶ Z := ⟨by
        change (X.down && Z.down) ≤ Z.down
        cases X.down <;> cases Z.down <;> decide⟩
      exact (lift hWX hWZ).down
    revert hleX hleZ hge
    cases (X ⊗ Z).down <;> cases X.down <;> cases Z.down <;> decide
  have hClosed : MonoidalClosed C := by
    refine ⟨fun X => ?_⟩
    let R : C ⥤ C :=
      { obj := fun Y => ULift.up (!X.down || Y.down)
        map := fun {Y₁ Y₂} f => ⟨by
          have hf : Y₁.down ≤ Y₂.down := f.down
          change (!X.down || Y₁.down) ≤ (!X.down || Y₂.down)
          revert hf
          cases X.down <;> cases Y₁.down <;> cases Y₂.down <;> decide⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨R, Adjunction.mkOfHomEquiv
      { homEquiv := fun Z Y =>
          { toFun := fun f => ⟨by
              have hf : (X ⊗ Z).down ≤ Y.down := f.down
              rw [htensor_down] at hf
              change Z.down ≤ (!X.down || Y.down)
              revert hf
              cases X.down <;> cases Z.down <;> cases Y.down <;> decide⟩
            invFun := fun g => ⟨by
              have hg : Z.down ≤ (!X.down || Y.down) := g.down
              change (X ⊗ Z).down ≤ Y.down
              rw [htensor_down]
              revert hg
              cases X.down <;> cases Z.down <;> cases Y.down <;> decide⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := fun _ _ => rfl
        homEquiv_naturality_right := fun _ _ => rfl }⟩
  refine ⟨C, hCat, hCart, hClosed, hHasLimits, hHasColimits, ?_, ?_⟩
  · refine ⟨ULift.up false, ULift.up true, ⟨fun e => ?_⟩⟩
    have hinv : true ≤ false := e.inv.down
    exact Bool.noConfusion (hinv rfl)
  · intro _
    rw [cartesianClosed_grp_iff C]
    intro A B
    have _ : Subsingleton (A ⟶ B) := ⟨fun f g => by
      refine Grp.hom_ext f g ?_
      have h1 : ∀ x y : PLift (A.X.down ≤ B.X.down), x = y := fun ⟨_⟩ ⟨_⟩ => rfl
      exact h1 f.hom.hom g.hom.hom⟩
    let z : A ⟶ B := grpToTrivial A ≫ grpFromTrivial B
    exact ⟨⟨⟨z⟩, fun _ => Subsingleton.elim _ _⟩⟩

end NontrivialWitness

section CoequalizerDescent

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasColimits C]

private lemma epi_whiskerRight_coeq {R B : C} (d₀ d₁ : R ⟶ B) (Y : C) :
    Epi (coequalizer.π d₀ d₁ ▷ Y) := by
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  exact Functor.map_epi (tensorRight Y) (coequalizer.π d₀ d₁)

private lemma epi_whiskerLeft_coeq {R B : C} (d₀ d₁ : R ⟶ B) (X : C) :
    Epi (X ◁ coequalizer.π d₀ d₁) :=
  Functor.map_epi (tensorLeft X) (coequalizer.π d₀ d₁)

private lemma epi_tensor_coeq {R B : C} (d₀ d₁ : R ⟶ B) :
    Epi (coequalizer.π d₀ d₁ ⊗ₘ coequalizer.π d₀ d₁) := by
  rw [MonoidalCategory.tensorHom_def]
  have _ := epi_whiskerRight_coeq d₀ d₁ B
  have _ := epi_whiskerLeft_coeq d₀ d₁ (coequalizer d₀ d₁)
  exact epi_comp _ _

private lemma epi_tensor3_coeq {R B : C} (d₀ d₁ : R ⟶ B) :
    Epi ((coequalizer.π d₀ d₁ ⊗ₘ coequalizer.π d₀ d₁) ⊗ₘ coequalizer.π d₀ d₁) := by
  rw [MonoidalCategory.tensorHom_def]
  have _ : Epi (coequalizer.π d₀ d₁ ⊗ₘ coequalizer.π d₀ d₁) := epi_tensor_coeq d₀ d₁
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  have _ : Epi ((coequalizer.π d₀ d₁ ⊗ₘ coequalizer.π d₀ d₁) ▷ B) :=
    Functor.map_epi (tensorRight B) _
  have _ := epi_whiskerLeft_coeq d₀ d₁ (coequalizer d₀ d₁ ⊗ coequalizer d₀ d₁)
  exact epi_comp _ _

private structure QuotientMonData {R B : C} [MonObj B] (d₀ d₁ : R ⟶ B) where
  mon : MonObj (coequalizer d₀ d₁)
  isHom : letI := mon; IsMonHom (coequalizer.π d₀ d₁)

/-- Descend a monoid structure along a coequalizer `q : B ⟶ Q` of `d₀, d₁ : R ⇉ B`
whenever `d₀, d₁` are preserved by right and left multiplication in `B` up to `q`. -/
private def mkQuotientMon {R B : C} [MonObj B] (d₀ d₁ : R ⟶ B)
    (hR : (d₀ ▷ B) ≫ MonObj.mul ≫ coequalizer.π d₀ d₁ =
      (d₁ ▷ B) ≫ MonObj.mul ≫ coequalizer.π d₀ d₁)
    (hL : (B ◁ d₀) ≫ MonObj.mul ≫ coequalizer.π d₀ d₁ =
      (B ◁ d₁) ≫ MonObj.mul ≫ coequalizer.π d₀ d₁) :
    QuotientMonData d₀ d₁ := by
  let Q := coequalizer d₀ d₁
  let q : B ⟶ Q := coequalizer.π d₀ d₁
  letI : BraidedCategory C := .ofCartesianMonoidalCategory
  let hcR := isColimitCoforkMapOfIsColimit (tensorRight B) (coequalizer.condition d₀ d₁)
    (coequalizerIsCoequalizer d₀ d₁)
  let m₁ : Q ⊗ B ⟶ Q := Cofork.IsColimit.desc hcR (MonObj.mul ≫ q) (by simpa using hR)
  have hm₁ : (q ▷ B) ≫ m₁ = MonObj.mul ≫ q :=
    Cofork.IsColimit.π_desc' hcR (MonObj.mul ≫ q) (by simpa using hR)
  let hcL := isColimitCoforkMapOfIsColimit (tensorLeft Q) (coequalizer.condition d₀ d₁)
    (coequalizerIsCoequalizer d₀ d₁)
  have hm₁_cond : (Q ◁ d₀) ≫ m₁ = (Q ◁ d₁) ≫ m₁ := by
    have _ : Epi (q ▷ R) := epi_whiskerRight_coeq d₀ d₁ R
    rw [← cancel_epi (q ▷ R)]
    calc (q ▷ R) ≫ (Q ◁ d₀) ≫ m₁
        = ((q ▷ R) ≫ (Q ◁ d₀)) ≫ m₁ := by rw [Category.assoc]
      _ = ((B ◁ d₀) ≫ (q ▷ B)) ≫ m₁ := by rw [whisker_exchange]
      _ = (B ◁ d₀) ≫ MonObj.mul ≫ q := by rw [Category.assoc, hm₁]
      _ = (B ◁ d₁) ≫ MonObj.mul ≫ q := hL
      _ = ((B ◁ d₁) ≫ (q ▷ B)) ≫ m₁ := by rw [← hm₁, Category.assoc]
      _ = ((q ▷ R) ≫ (Q ◁ d₁)) ≫ m₁ := by rw [whisker_exchange]
      _ = (q ▷ R) ≫ (Q ◁ d₁) ≫ m₁ := by rw [Category.assoc]
  let μQ : Q ⊗ Q ⟶ Q := Cofork.IsColimit.desc hcL m₁ hm₁_cond
  have hμQ_half : (Q ◁ q) ≫ μQ = m₁ :=
    Cofork.IsColimit.π_desc' hcL m₁ hm₁_cond
  have hμQ : (q ⊗ₘ q) ≫ μQ = MonObj.mul ≫ q := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hμQ_half, hm₁]
  let hMon : MonObj Q :=
    { one := MonObj.one ≫ q
      mul := μQ
      one_mul := by
        have _ : Epi (𝟙_ C ◁ q) := epi_whiskerLeft_coeq d₀ d₁ (𝟙_ C)
        rw [← cancel_epi (𝟙_ C ◁ q)]
        have hstep : (𝟙_ C ◁ q) ≫ ((MonObj.one ≫ q) ▷ Q) = (MonObj.one ▷ B) ≫ (q ⊗ₘ q) := by
          rw [comp_whiskerRight, ← Category.assoc, whisker_exchange, Category.assoc,
            ← MonoidalCategory.tensorHom_def']
        calc (𝟙_ C ◁ q) ≫ ((MonObj.one ≫ q) ▷ Q) ≫ μQ
            = (MonObj.one ▷ B) ≫ (q ⊗ₘ q) ≫ μQ := by rw [← Category.assoc, hstep, Category.assoc]
          _ = (MonObj.one ▷ B) ≫ MonObj.mul ≫ q := by rw [hμQ]
          _ = ((MonObj.one ▷ B) ≫ MonObj.mul) ≫ q := by rw [Category.assoc]
          _ = (λ_ B).hom ≫ q := by rw [MonObj.one_mul]
          _ = (𝟙_ C ◁ q) ≫ (λ_ Q).hom := by simp
      mul_one := by
        have _ : Epi (q ▷ 𝟙_ C) := epi_whiskerRight_coeq d₀ d₁ (𝟙_ C)
        rw [← cancel_epi (q ▷ 𝟙_ C)]
        have hstep : (q ▷ 𝟙_ C) ≫ (Q ◁ (MonObj.one ≫ q)) = (B ◁ MonObj.one) ≫ (q ⊗ₘ q) := by
          rw [whiskerLeft_comp, ← Category.assoc, ← whisker_exchange, Category.assoc,
            ← MonoidalCategory.tensorHom_def]
        calc (q ▷ 𝟙_ C) ≫ (Q ◁ (MonObj.one ≫ q)) ≫ μQ
            = (B ◁ MonObj.one) ≫ (q ⊗ₘ q) ≫ μQ := by rw [← Category.assoc, hstep, Category.assoc]
          _ = (B ◁ MonObj.one) ≫ MonObj.mul ≫ q := by rw [hμQ]
          _ = ((B ◁ MonObj.one) ≫ MonObj.mul) ≫ q := by rw [Category.assoc]
          _ = (ρ_ B).hom ≫ q := by rw [MonObj.mul_one]
          _ = (q ▷ 𝟙_ C) ≫ (ρ_ Q).hom := by simp
      mul_assoc := by
        have _ : Epi ((q ⊗ₘ q) ⊗ₘ q) := epi_tensor3_coeq d₀ d₁
        rw [← cancel_epi ((q ⊗ₘ q) ⊗ₘ q)]
        have hL1 : ((q ⊗ₘ q) ⊗ₘ q) ≫ (μQ ▷ Q) ≫ μQ =
            (MonObj.mul ▷ B) ≫ MonObj.mul ≫ q := by
          calc ((q ⊗ₘ q) ⊗ₘ q) ≫ (μQ ▷ Q) ≫ μQ
              = (((q ⊗ₘ q) ≫ μQ) ⊗ₘ (q ≫ 𝟙 Q)) ≫ μQ := by
                rw [← Category.assoc, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
            _ = ((MonObj.mul ≫ q) ⊗ₘ (𝟙 B ≫ q)) ≫ μQ := by
                rw [hμQ, Category.comp_id, Category.id_comp]
            _ = (MonObj.mul ▷ B) ≫ (q ⊗ₘ q) ≫ μQ := by
                rw [← Category.assoc, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
            _ = (MonObj.mul ▷ B) ≫ MonObj.mul ≫ q := by rw [hμQ]
        have hR1 : ((q ⊗ₘ q) ⊗ₘ q) ≫ (α_ Q Q Q).hom ≫ (Q ◁ μQ) ≫ μQ =
            (α_ B B B).hom ≫ (B ◁ MonObj.mul) ≫ MonObj.mul ≫ q := by
          calc ((q ⊗ₘ q) ⊗ₘ q) ≫ (α_ Q Q Q).hom ≫ (Q ◁ μQ) ≫ μQ
              = (α_ B B B).hom ≫ (q ⊗ₘ (q ⊗ₘ q)) ≫ (Q ◁ μQ) ≫ μQ := by
                rw [← Category.assoc, associator_naturality, Category.assoc]
            _ = (α_ B B B).hom ≫ ((q ≫ 𝟙 Q) ⊗ₘ ((q ⊗ₘ q) ≫ μQ)) ≫ μQ := by
                rw [← Category.assoc (q ⊗ₘ (q ⊗ₘ q)), ← id_tensorHom,
                  MonoidalCategory.tensorHom_comp_tensorHom]
            _ = (α_ B B B).hom ≫ ((𝟙 B ≫ q) ⊗ₘ (MonObj.mul ≫ q)) ≫ μQ := by
                rw [hμQ, Category.comp_id, Category.id_comp]
            _ = (α_ B B B).hom ≫ (B ◁ MonObj.mul) ≫ (q ⊗ₘ q) ≫ μQ := by
                rw [← Category.assoc (B ◁ MonObj.mul), ← id_tensorHom,
                  MonoidalCategory.tensorHom_comp_tensorHom]
            _ = (α_ B B B).hom ≫ (B ◁ MonObj.mul) ≫ MonObj.mul ≫ q := by rw [hμQ]
        rw [hL1, hR1]
        have hass := MonObj.mul_assoc (X := B)
        calc (MonObj.mul ▷ B) ≫ MonObj.mul ≫ q
            = ((MonObj.mul ▷ B) ≫ MonObj.mul) ≫ q := by rw [Category.assoc]
          _ = ((α_ B B B).hom ≫ (B ◁ MonObj.mul) ≫ MonObj.mul) ≫ q := by rw [hass]
          _ = (α_ B B B).hom ≫ (B ◁ MonObj.mul) ≫ MonObj.mul ≫ q := by
                simp only [Category.assoc] }
  exact ⟨hMon, ⟨rfl, hμQ.symm⟩⟩

end CoequalizerDescent

section CoequalizersInGrp

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasColimits C]

private lemma hasCoequalizers_grp : HasCoequalizers (Grp C) := by
  have hpair : ∀ {A B : Grp C} (f g : A ⟶ B), HasCoequalizer f g := by
    intro A B f g
    let R : C := (B.X ⊗ A.X) ⊗ B.X
    let d₀ : R ⟶ B.X :=
      mMul (mMul (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) ≫ f.hom.hom)) (snd _ _)
    let d₁ : R ⟶ B.X :=
      mMul (mMul (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) ≫ g.hom.hom)) (snd _ _)
    have hd₀_eval : ∀ {T : C} (b₁ : T ⟶ B.X) (a : T ⟶ A.X) (b₂ : T ⟶ B.X),
        lift (lift b₁ a) b₂ ≫ d₀ = mMul (mMul b₁ (a ≫ f.hom.hom)) b₂ := by
      intro T b₁ a b₂
      simp [d₀, comp_mMul, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
    have hd₁_eval : ∀ {T : C} (b₁ : T ⟶ B.X) (a : T ⟶ A.X) (b₂ : T ⟶ B.X),
        lift (lift b₁ a) b₂ ≫ d₁ = mMul (mMul b₁ (a ≫ g.hom.hom)) b₂ := by
      intro T b₁ a b₂
      simp [d₁, comp_mMul, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
    let Q : C := coequalizer d₀ d₁
    let q : B.X ⟶ Q := coequalizer.π d₀ d₁
    have hcond : d₀ ≫ q = d₁ ≫ q := coequalizer.condition d₀ d₁
    have hR : (d₀ ▷ B.X) ≫ MonObj.mul ≫ q = (d₁ ▷ B.X) ≫ MonObj.mul ≫ q := by
      let b₁ : R ⊗ B.X ⟶ B.X := fst _ _ ≫ fst _ _ ≫ fst _ _
      let a : R ⊗ B.X ⟶ A.X := fst _ _ ≫ fst _ _ ≫ snd _ _
      let b₂ : R ⊗ B.X ⟶ B.X := fst _ _ ≫ snd _ _
      let b₃ : R ⊗ B.X ⟶ B.X := snd _ _
      have hL0 : (d₀ ▷ B.X) ≫ MonObj.mul = lift (lift b₁ a) (mMul b₂ b₃) ≫ d₀ := by
        rw [hd₀_eval, ← mMul_assoc]
        have h1 : (d₀ ▷ B.X) ≫ MonObj.mul = mMul (fst R B.X ≫ d₀) b₃ := by
          unfold mMul; congr 1; ext <;> simp [b₃]
        rw [h1]
        have h2 : fst R B.X ≫ d₀ = mMul (mMul b₁ (a ≫ f.hom.hom)) b₂ := by
          simp [d₀, b₁, a, b₂, comp_mMul, Category.assoc]
        rw [h2]
      have hL1 : (d₁ ▷ B.X) ≫ MonObj.mul = lift (lift b₁ a) (mMul b₂ b₃) ≫ d₁ := by
        rw [hd₁_eval, ← mMul_assoc]
        have h1 : (d₁ ▷ B.X) ≫ MonObj.mul = mMul (fst R B.X ≫ d₁) b₃ := by
          unfold mMul; congr 1; ext <;> simp [b₃]
        rw [h1]
        have h2 : fst R B.X ≫ d₁ = mMul (mMul b₁ (a ≫ g.hom.hom)) b₂ := by
          simp [d₁, b₁, a, b₂, comp_mMul, Category.assoc]
        rw [h2]
      rw [← Category.assoc, hL0, Category.assoc, hcond, ← Category.assoc, ← hL1, Category.assoc]
    have hL : (B.X ◁ d₀) ≫ MonObj.mul ≫ q = (B.X ◁ d₁) ≫ MonObj.mul ≫ q := by
      let b₀ : B.X ⊗ R ⟶ B.X := fst _ _
      let b₁ : B.X ⊗ R ⟶ B.X := snd _ _ ≫ fst _ _ ≫ fst _ _
      let a : B.X ⊗ R ⟶ A.X := snd _ _ ≫ fst _ _ ≫ snd _ _
      let b₂ : B.X ⊗ R ⟶ B.X := snd _ _ ≫ snd _ _
      have hL0 : (B.X ◁ d₀) ≫ MonObj.mul = lift (lift (mMul b₀ b₁) a) b₂ ≫ d₀ := by
        rw [hd₀_eval, mMul_assoc, mMul_assoc]
        have h1 : (B.X ◁ d₀) ≫ MonObj.mul = mMul b₀ (snd B.X R ≫ d₀) := by
          unfold mMul; congr 1; ext <;> simp [b₀]
        rw [h1]
        have h2 : snd B.X R ≫ d₀ = mMul (mMul b₁ (a ≫ f.hom.hom)) b₂ := by
          simp [d₀, b₁, a, b₂, comp_mMul, Category.assoc]
        rw [h2, mMul_assoc]
      have hL1 : (B.X ◁ d₁) ≫ MonObj.mul = lift (lift (mMul b₀ b₁) a) b₂ ≫ d₁ := by
        rw [hd₁_eval, mMul_assoc, mMul_assoc]
        have h1 : (B.X ◁ d₁) ≫ MonObj.mul = mMul b₀ (snd B.X R ≫ d₁) := by
          unfold mMul; congr 1; ext <;> simp [b₀]
        rw [h1]
        have h2 : snd B.X R ≫ d₁ = mMul (mMul b₁ (a ≫ g.hom.hom)) b₂ := by
          simp [d₁, b₁, a, b₂, comp_mMul, Category.assoc]
        rw [h2, mMul_assoc]
      rw [← Category.assoc, hL0, Category.assoc, hcond, ← Category.assoc, ← hL1, Category.assoc]
    let qdata := mkQuotientMon d₀ d₁ hR hL
    let _ : MonObj Q := qdata.mon
    have _ : IsMonHom q := qdata.isHom
    have hinv_cond : d₀ ≫ GrpObj.inv ≫ q = d₁ ≫ GrpObj.inv ≫ q := by
      let b₁ : R ⟶ B.X := fst _ _ ≫ fst _ _
      let a : R ⟶ A.X := fst _ _ ≫ snd _ _
      let b₂ : R ⟶ B.X := snd _ _
      have h0 : d₀ ≫ GrpObj.inv = lift (lift (gInv b₂) (gInv a)) (gInv b₁) ≫ d₀ := by
        rw [hd₀_eval]
        change gInv (mMul (mMul b₁ (a ≫ f.hom.hom)) b₂) = _
        rw [gInv_mMul, gInv_mMul, gInv_comp, ← mMul_assoc]
      have h1 : d₁ ≫ GrpObj.inv = lift (lift (gInv b₂) (gInv a)) (gInv b₁) ≫ d₁ := by
        rw [hd₁_eval]
        change gInv (mMul (mMul b₁ (a ≫ g.hom.hom)) b₂) = _
        rw [gInv_mMul, gInv_mMul, gInv_comp, ← mMul_assoc]
      rw [← Category.assoc, h0, Category.assoc, hcond, ← Category.assoc, ← h1, Category.assoc]
    let ιQ : Q ⟶ Q := coequalizer.desc (GrpObj.inv ≫ q) (by simpa [Category.assoc] using hinv_cond)
    have hιQ : q ≫ ιQ = GrpObj.inv ≫ q := coequalizer.π_desc _ _
    let hGrpQ : GrpObj Q :=
      { toMonObj := qdata.mon
        inv := ιQ
        left_inv := by
          rw [← cancel_epi q]
          calc q ≫ lift ιQ (𝟙 Q) ≫ MonObj.mul
              = lift (q ≫ ιQ) q ≫ MonObj.mul := by simp [comp_lift_assoc]
            _ = lift (GrpObj.inv ≫ q) q ≫ MonObj.mul := by rw [hιQ]
            _ = mMul (gInv (𝟙 B.X) ≫ q) (𝟙 B.X ≫ q) := by simp [mMul, gInv]
            _ = mMul (gInv (𝟙 B.X)) (𝟙 B.X) ≫ q := by rw [mMul_comp]
            _ = mOne B.X B.X ≫ q := by rw [gInv_mul]
            _ = mOne B.X Q := mOne_comp q
            _ = q ≫ toUnit Q ≫ MonObj.one := by simp [mOne]
        right_inv := by
          rw [← cancel_epi q]
          calc q ≫ lift (𝟙 Q) ιQ ≫ MonObj.mul
              = lift q (q ≫ ιQ) ≫ MonObj.mul := by simp [comp_lift_assoc]
            _ = lift q (GrpObj.inv ≫ q) ≫ MonObj.mul := by rw [hιQ]
            _ = mMul (𝟙 B.X ≫ q) (gInv (𝟙 B.X) ≫ q) := by simp [mMul, gInv]
            _ = mMul (𝟙 B.X) (gInv (𝟙 B.X)) ≫ q := by rw [mMul_comp]
            _ = mOne B.X B.X ≫ q := by rw [mMul_gInv]
            _ = mOne B.X Q := mOne_comp q
            _ = q ≫ toUnit Q ≫ MonObj.one := by simp [mOne] }
    let Qgrp : Grp C := @Grp.mk C _ _ Q hGrpQ
    let qgrp : B ⟶ Qgrp := @Grp.homMk C _ _ B Qgrp q qdata.isHom
    have hfg : f ≫ qgrp = g ≫ qgrp := by
      ext
      change f.hom.hom ≫ q = g.hom.hom ≫ q
      have hf0 : f.hom.hom = lift (lift (mOne A.X B.X) (𝟙 A.X)) (mOne A.X B.X) ≫ d₀ := by
        rw [hd₀_eval, Category.id_comp, mOne_mul, mMul_one]
      have hg0 : g.hom.hom = lift (lift (mOne A.X B.X) (𝟙 A.X)) (mOne A.X B.X) ≫ d₁ := by
        rw [hd₁_eval, Category.id_comp, mOne_mul, mMul_one]
      rw [hf0, hg0, Category.assoc, hcond, ← Category.assoc]
    refine ⟨⟨⟨Cofork.ofπ qgrp hfg, Cofork.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)⟩⟩⟩
    · have hs_cond : d₀ ≫ s.π.hom.hom = d₁ ≫ s.π.hom.hom := by
        have hfs : f.hom.hom ≫ s.π.hom.hom = g.hom.hom ≫ s.π.hom.hom :=
          congrArg (fun k : A ⟶ s.pt => k.hom.hom) s.condition
        change mMul (mMul (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) ≫ f.hom.hom)) (snd _ _) ≫
            s.π.hom.hom =
          mMul (mMul (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) ≫ g.hom.hom)) (snd _ _) ≫
            s.π.hom.hom
        simp only [mMul_comp, Category.assoc, hfs]
      let u : Q ⟶ s.pt.X := coequalizer.desc s.π.hom.hom hs_cond
      have hu : q ≫ u = s.π.hom.hom := coequalizer.π_desc _ _
      have huMon : IsMonHom u := by
        refine ⟨?_, ?_⟩
        · change (MonObj.one ≫ q) ≫ u = MonObj.one
          rw [Category.assoc, hu, IsMonHom.one_hom]
        · have _ : Epi (q ⊗ₘ q) := epi_tensor_coeq d₀ d₁
          rw [← cancel_epi (q ⊗ₘ q)]
          calc (q ⊗ₘ q) ≫ MonObj.mul ≫ u
              = ((q ⊗ₘ q) ≫ MonObj.mul) ≫ u := by rw [Category.assoc]
            _ = (MonObj.mul ≫ q) ≫ u := by rw [IsMonHom.mul_hom]
            _ = MonObj.mul ≫ s.π.hom.hom := by rw [Category.assoc, hu]
            _ = (s.π.hom.hom ⊗ₘ s.π.hom.hom) ≫ MonObj.mul := IsMonHom.mul_hom s.π.hom.hom
            _ = ((q ⊗ₘ q) ≫ (u ⊗ₘ u)) ≫ MonObj.mul := by
                  rw [MonoidalCategory.tensorHom_comp_tensorHom, hu]
            _ = (q ⊗ₘ q) ≫ (u ⊗ₘ u) ≫ MonObj.mul := by rw [Category.assoc]
      exact @Grp.homMk C _ _ Qgrp s.pt u huMon
    · ext
      exact coequalizer.π_desc _ _
    · ext
      rw [← cancel_epi q]
      have h1 := congrArg (fun k : B ⟶ s.pt => k.hom.hom) hm
      simpa [qgrp] using h1.trans (coequalizer.π_desc _ _).symm
  have _ : ∀ {A B : Grp C} (f g : A ⟶ B), HasCoequalizer f g := hpair
  exact hasCoequalizers_of_hasColimit_parallelPair (Grp C)

end CoequalizersInGrp

section FreeGroupObject

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasColimits C]

private def powObj (S : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => powObj S n ⊗ S

private def concat (S : C) : ∀ m n : ℕ, powObj S m ⊗ powObj S n ⟶ powObj S (m + n)
  | m, 0 => (ρ_ (powObj S m)).hom
  | m, n + 1 => (α_ (powObj S m) (powObj S n) S).inv ≫ (concat S m n ▷ S)

omit [MonoidalClosed C] [HasColimits C] in
private lemma eqToHom_powObj_whiskerRight (S : C) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (powObj S) h) ▷ S = eqToHom (congrArg (fun k => powObj S k ⊗ S) h) := by
  subst h; simp

omit [MonoidalClosed C] in
private lemma eqToHom_powObj_ι (S : C) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (powObj S) h) ≫ Sigma.ι (fun k : ℕ => powObj S k) b =
      Sigma.ι (fun k : ℕ => powObj S k) a := by
  subst h; simp

omit [MonoidalClosed C] [HasColimits C] in
private lemma concat_zero_left (S : C) : ∀ n : ℕ,
    concat S 0 n = (λ_ (powObj S n)).hom ≫ eqToHom (congrArg (powObj S) (Nat.zero_add n).symm)
  | 0 => by
      change (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)
      rw [Category.comp_id, unitors_equal]
  | n + 1 => by
      change (α_ (𝟙_ C) (powObj S n) S).inv ≫ (concat S 0 n ▷ S) =
        (λ_ (powObj S n ⊗ S)).hom ≫ eqToHom (congrArg (powObj S) (Nat.zero_add (n + 1)).symm)
      rw [concat_zero_left S n]
      have hcw : ((λ_ (powObj S n)).hom ≫
          eqToHom (congrArg (powObj S) (Nat.zero_add n).symm)) ▷ S =
          ((λ_ (powObj S n)).hom ▷ S) ≫
          (eqToHom (congrArg (powObj S) (Nat.zero_add n).symm) ▷ S) :=
        MonoidalCategory.comp_whiskerRight _ _ S
      erw [hcw]
      have h1 : (α_ (𝟙_ C) (powObj S n) S).inv ≫ ((λ_ (powObj S n)).hom ▷ S) =
          (λ_ (powObj S n ⊗ S)).hom :=
        (leftUnitor_tensor_hom (powObj S n) S).symm
      rw [← Category.assoc, h1, eqToHom_powObj_whiskerRight S (Nat.zero_add n).symm]
      rfl

omit [MonoidalClosed C] [HasColimits C] in
private lemma concat_assoc (S : C) (m n : ℕ) : ∀ k : ℕ,
    (concat S m n ▷ powObj S k) ≫ concat S (m + n) k =
    (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
      (powObj S m ◁ concat S n k) ≫ concat S m (n + k) ≫
      eqToHom (congrArg (powObj S) (Nat.add_assoc m n k).symm)
  | 0 => by
      change (concat S m n ▷ 𝟙_ C) ≫ (ρ_ (powObj S (m + n))).hom =
        (α_ (powObj S m) (powObj S n) (𝟙_ C)).hom ≫
          (powObj S m ◁ (ρ_ (powObj S n)).hom) ≫ concat S m n ≫ 𝟙 _
      rw [Category.comp_id, rightUnitor_naturality]
      have h1 : (α_ (powObj S m) (powObj S n) (𝟙_ C)).hom ≫
          (powObj S m ◁ (ρ_ (powObj S n)).hom) = (ρ_ (powObj S m ⊗ powObj S n)).hom :=
        (rightUnitor_tensor_hom (powObj S m) (powObj S n)).symm
      rw [← Category.assoc, h1]
  | k + 1 => by
      change (concat S m n ▷ (powObj S k ⊗ S)) ≫
          (α_ (powObj S (m + n)) (powObj S k) S).inv ≫ (concat S (m + n) k ▷ S) =
        (α_ (powObj S m) (powObj S n) (powObj S k ⊗ S)).hom ≫
          (powObj S m ◁ ((α_ (powObj S n) (powObj S k) S).inv ≫ (concat S n k ▷ S))) ≫
          ((α_ (powObj S m) (powObj S (n + k)) S).inv ≫ (concat S m (n + k) ▷ S)) ≫
          eqToHom (congrArg (powObj S) (Nat.add_assoc m n (k + 1)).symm)
      have hL : (concat S m n ▷ (powObj S k ⊗ S)) ≫
          (α_ (powObj S (m + n)) (powObj S k) S).inv =
          (α_ (powObj S m ⊗ powObj S n) (powObj S k) S).inv ≫
          ((concat S m n ▷ powObj S k) ▷ S) := by
        rw [associator_inv_naturality_left]
      rw [← Category.assoc, hL, Category.assoc, ← comp_whiskerRight, concat_assoc S m n k]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [eqToHom_powObj_whiskerRight S (Nat.add_assoc m n k).symm]
      have hnat : ((powObj S m ◁ concat S n k) ▷ S) ≫ (concat S m (n + k) ▷ S) =
          (α_ (powObj S m) (powObj S n ⊗ powObj S k) S).hom ≫
          (powObj S m ◁ (concat S n k ▷ S)) ≫
          (α_ (powObj S m) (powObj S (n + k)) S).inv ≫ (concat S m (n + k) ▷ S) := by
        have hm := associator_naturality_middle (powObj S m) (concat S n k) S
        calc ((powObj S m ◁ concat S n k) ▷ S) ≫ (concat S m (n + k) ▷ S)
            = (((powObj S m ◁ concat S n k) ▷ S) ≫
                (α_ (powObj S m) (powObj S (n + k)) S).hom ≫
                (α_ (powObj S m) (powObj S (n + k)) S).inv) ≫
                (concat S m (n + k) ▷ S) := by rw [Iso.hom_inv_id, Category.comp_id]
          _ = (((powObj S m ◁ concat S n k) ▷ S) ≫
                (α_ (powObj S m) (powObj S (n + k)) S).hom) ≫
                (α_ (powObj S m) (powObj S (n + k)) S).inv ≫ (concat S m (n + k) ▷ S) := by
                  simp only [Category.assoc]
          _ = (α_ (powObj S m) (powObj S n ⊗ powObj S k) S).hom ≫
                (powObj S m ◁ (concat S n k ▷ S)) ≫
                (α_ (powObj S m) (powObj S (n + k)) S).inv ≫ (concat S m (n + k) ▷ S) := by
                  rw [hm, Category.assoc]
      rw [← Category.assoc ((powObj S m ◁ concat S n k) ▷ S), hnat]
      simp only [← Category.assoc]
      congr 3
      have h2 : ((α_ (powObj S m ⊗ powObj S n) (powObj S k) S).inv ≫
          ((α_ (powObj S m) (powObj S n) (powObj S k)).hom ▷ S)) ≫
          (α_ (powObj S m) (powObj S n ⊗ powObj S k) S).hom =
          (α_ (powObj S m) (powObj S n) (powObj S k ⊗ S)).hom ≫
          (powObj S m ◁ (α_ (powObj S n) (powObj S k) S).inv) := by
        rw [Category.assoc, Iso.inv_comp_eq]
        rw [← cancel_mono (powObj S m ◁ (α_ (powObj S n) (powObj S k) S).hom)]
        have h3 := MonoidalCategory.pentagon (powObj S m) (powObj S n) (powObj S k) S
        calc (((α_ (powObj S m) (powObj S n) (powObj S k)).hom ▷ S) ≫
                (α_ (powObj S m) (powObj S n ⊗ powObj S k) S).hom) ≫
                (powObj S m ◁ (α_ (powObj S n) (powObj S k) S).hom)
            = ((α_ (powObj S m ⊗ powObj S n) (powObj S k) S).hom ≫
                (α_ (powObj S m) (powObj S n) (powObj S k ⊗ S)).hom) := by
                  simpa only [Category.assoc] using h3
          _ = ((α_ (powObj S m ⊗ powObj S n) (powObj S k) S).hom ≫
                (α_ (powObj S m) (powObj S n) (powObj S k ⊗ S)).hom ≫
                (powObj S m ◁ (α_ (powObj S n) (powObj S k) S).inv)) ≫
                (powObj S m ◁ (α_ (powObj S n) (powObj S k) S).hom) := by
                  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
                    Category.comp_id]
      exact congrArg (· ≫ (powObj S m ◁ (concat S n k ▷ S))) h2

private abbrev freeMonObj (S : C) : C :=
  ∐ (fun n : ℕ => powObj S n)

private def freeMonMulLeft (S : C) (m : ℕ) : powObj S m ⊗ freeMonObj S ⟶ freeMonObj S :=
  Cofan.IsColimit.desc
    (isColimitOfHasCoproductOfPreservesColimit (tensorLeft (powObj S m)) (fun n : ℕ => powObj S n))
    (fun n => concat S m n ≫ Sigma.ι (fun k : ℕ => powObj S k) (m + n))

private lemma freeMonMulLeft_ι (S : C) (m n : ℕ) :
    (powObj S m ◁ Sigma.ι (fun k : ℕ => powObj S k) n) ≫ freeMonMulLeft S m =
      concat S m n ≫ Sigma.ι (fun k : ℕ => powObj S k) (m + n) :=
  Cofan.IsColimit.fac
    (isColimitOfHasCoproductOfPreservesColimit (tensorLeft (powObj S m)) (fun k : ℕ => powObj S k))
    (fun k => concat S m k ≫ Sigma.ι (fun r : ℕ => powObj S r) (m + k))
    n

private def freeMonMul (S : C) : freeMonObj S ⊗ freeMonObj S ⟶ freeMonObj S := by
  letI : BraidedCategory C := .ofCartesianMonoidalCategory
  exact Cofan.IsColimit.desc
    (isColimitOfHasCoproductOfPreservesColimit (tensorRight (freeMonObj S))
      (fun m : ℕ => powObj S m))
    (fun m => freeMonMulLeft S m)

private lemma freeMonMul_ι_left (S : C) (m : ℕ) :
    (Sigma.ι (fun k : ℕ => powObj S k) m ▷ freeMonObj S) ≫ freeMonMul S = freeMonMulLeft S m := by
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  exact Cofan.IsColimit.fac
    (isColimitOfHasCoproductOfPreservesColimit (tensorRight (freeMonObj S))
      (fun k : ℕ => powObj S k))
    (fun k => freeMonMulLeft S k)
    m

private lemma freeMonMul_ι_ι (S : C) (m n : ℕ) :
    (Sigma.ι (fun k : ℕ => powObj S k) m ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) n) ≫
      freeMonMul S =
    concat S m n ≫ Sigma.ι (fun k : ℕ => powObj S k) (m + n) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, freeMonMul_ι_left, freeMonMulLeft_ι]

private lemma freeMon_hom_ext2 (S : C) {Z : C}
    (φ ψ : freeMonObj S ⊗ freeMonObj S ⟶ Z)
    (h : ∀ m n : ℕ,
      (Sigma.ι (fun r : ℕ => powObj S r) m ⊗ₘ Sigma.ι (fun r : ℕ => powObj S r) n) ≫ φ =
      (Sigma.ι (fun r : ℕ => powObj S r) m ⊗ₘ Sigma.ι (fun r : ℕ => powObj S r) n) ≫ ψ) :
    φ = ψ := by
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  refine Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit (tensorRight (freeMonObj S))
      (fun m : ℕ => powObj S m)) _ _ fun m => ?_
  refine Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit (tensorLeft (powObj S m))
      (fun n : ℕ => powObj S n)) _ _ fun n => ?_
  have h1 : (powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ≫
      (Sigma.ι (fun r : ℕ => powObj S r) m ▷ freeMonObj S) =
      Sigma.ι (fun r : ℕ => powObj S r) m ⊗ₘ Sigma.ι (fun r : ℕ => powObj S r) n :=
    (MonoidalCategory.tensorHom_def' _ _).symm
  change (powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ≫
      (Sigma.ι (fun r : ℕ => powObj S r) m ▷ freeMonObj S) ≫ φ =
    (powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ≫
      (Sigma.ι (fun r : ℕ => powObj S r) m ▷ freeMonObj S) ≫ ψ
  rw [← Category.assoc, ← Category.assoc, h1]
  exact h m n

private lemma freeMon_hom_ext3 (S : C) {Z : C}
    (φ ψ : (freeMonObj S ⊗ freeMonObj S) ⊗ freeMonObj S ⟶ Z)
    (h : ∀ m n k : ℕ,
      ((Sigma.ι (fun r : ℕ => powObj S r) m ⊗ₘ Sigma.ι (fun r : ℕ => powObj S r) n) ⊗ₘ
        Sigma.ι (fun r : ℕ => powObj S r) k) ≫ φ =
      ((Sigma.ι (fun r : ℕ => powObj S r) m ⊗ₘ Sigma.ι (fun r : ℕ => powObj S r) n) ⊗ₘ
        Sigma.ι (fun r : ℕ => powObj S r) k) ≫ ψ) :
    φ = ψ := by
  let _ : BraidedCategory C := .ofCartesianMonoidalCategory
  refine Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit (tensorLeft (freeMonObj S ⊗ freeMonObj S))
      (fun k : ℕ => powObj S k)) _ _ fun k => ?_
  refine Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit
      (tensorRight (freeMonObj S) ⋙ tensorRight (powObj S k))
      (fun m : ℕ => powObj S m)) _ _ fun m => ?_
  refine Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit
      (tensorLeft (powObj S m) ⋙ tensorRight (powObj S k))
      (fun n : ℕ => powObj S n)) _ _ fun n => ?_
  change ((powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ▷ powObj S k) ≫
      ((Sigma.ι (fun r : ℕ => powObj S r) m ▷ freeMonObj S) ▷ powObj S k) ≫
      ((freeMonObj S ⊗ freeMonObj S) ◁ Sigma.ι (fun r : ℕ => powObj S r) k) ≫ φ =
    ((powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ▷ powObj S k) ≫
      ((Sigma.ι (fun r : ℕ => powObj S r) m ▷ freeMonObj S) ▷ powObj S k) ≫
      ((freeMonObj S ⊗ freeMonObj S) ◁ Sigma.ι (fun r : ℕ => powObj S r) k) ≫ ψ
  have h1 : ((powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ▷ powObj S k) ≫
      ((Sigma.ι (fun r : ℕ => powObj S r) m ▷ freeMonObj S) ▷ powObj S k) ≫
      ((freeMonObj S ⊗ freeMonObj S) ◁ Sigma.ι (fun r : ℕ => powObj S r) k) =
      (Sigma.ι (fun r : ℕ => powObj S r) m ⊗ₘ Sigma.ι (fun r : ℕ => powObj S r) n) ⊗ₘ
        Sigma.ι (fun r : ℕ => powObj S r) k := by
    rw [← Category.assoc, ← comp_whiskerRight, ← MonoidalCategory.tensorHom_def',
      ← MonoidalCategory.tensorHom_def]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  rw [Category.assoc ((powObj S m ◁ Sigma.ι (fun r : ℕ => powObj S r) n) ▷ powObj S k), h1]
  exact h m n k

private structure FreeMonBox (S : C) where
  mon : MonObj (freeMonObj S)

private def mkFreeMon (S : C) : FreeMonBox S :=
  ⟨{ one := Sigma.ι (fun k : ℕ => powObj S k) 0
     mul := freeMonMul S
     one_mul := by
       refine Cofan.IsColimit.hom_ext
         (isColimitOfHasCoproductOfPreservesColimit (tensorLeft (𝟙_ C)) (fun n : ℕ => powObj S n))
         _ _ fun n => ?_
       change (powObj S 0 ◁ Sigma.ι (fun k : ℕ => powObj S k) n) ≫
           (Sigma.ι (fun k : ℕ => powObj S k) 0 ▷ freeMonObj S) ≫ freeMonMul S =
         (𝟙_ C ◁ Sigma.ι (fun k : ℕ => powObj S k) n) ≫ (λ_ (freeMonObj S)).hom
       rw [← Category.assoc, ← MonoidalCategory.tensorHom_def', freeMonMul_ι_ι, concat_zero_left]
       have h1 : ((λ_ (powObj S n)).hom ≫ eqToHom (congrArg (powObj S) (Nat.zero_add n).symm)) ≫
           Sigma.ι (fun k : ℕ => powObj S k) (0 + n) =
           (λ_ (powObj S n)).hom ≫ Sigma.ι (fun k : ℕ => powObj S k) n := by
         rw [Category.assoc, eqToHom_powObj_ι S (Nat.zero_add n).symm]
       erw [h1]
       rw [leftUnitor_naturality]
     mul_one := by
       let _ : BraidedCategory C := .ofCartesianMonoidalCategory
       refine Cofan.IsColimit.hom_ext
         (isColimitOfHasCoproductOfPreservesColimit (tensorRight (𝟙_ C)) (fun m : ℕ => powObj S m))
         _ _ fun m => ?_
       change (Sigma.ι (fun k : ℕ => powObj S k) m ▷ powObj S 0) ≫
           (freeMonObj S ◁ Sigma.ι (fun k : ℕ => powObj S k) 0) ≫ freeMonMul S =
         (Sigma.ι (fun k : ℕ => powObj S k) m ▷ 𝟙_ C) ≫ (ρ_ (freeMonObj S)).hom
       rw [← Category.assoc, ← MonoidalCategory.tensorHom_def, freeMonMul_ι_ι]
       change (ρ_ (powObj S m)).hom ≫ Sigma.ι (fun k : ℕ => powObj S k) m = _
       simp
     mul_assoc := by
       refine freeMon_hom_ext3 S _ _ fun m n k => ?_
       let ι := Sigma.ι (fun r : ℕ => powObj S r)
       have hL : ((ι m ⊗ₘ ι n) ⊗ₘ ι k) ≫ (freeMonMul S ▷ freeMonObj S) ≫ freeMonMul S =
           (concat S m n ▷ powObj S k) ≫ concat S (m + n) k ≫ ι (m + n + k) := by
         calc ((ι m ⊗ₘ ι n) ⊗ₘ ι k) ≫ (freeMonMul S ▷ freeMonObj S) ≫ freeMonMul S
             = (((ι m ⊗ₘ ι n) ≫ freeMonMul S) ⊗ₘ (ι k ≫ 𝟙 (freeMonObj S))) ≫ freeMonMul S := by
               rw [← Category.assoc, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
           _ = ((concat S m n ≫ ι (m + n)) ⊗ₘ (𝟙 (powObj S k) ≫ ι k)) ≫ freeMonMul S := by
               rw [freeMonMul_ι_ι, Category.comp_id, Category.id_comp]
           _ = (concat S m n ▷ powObj S k) ≫ (ι (m + n) ⊗ₘ ι k) ≫ freeMonMul S := by
               rw [← Category.assoc, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
           _ = (concat S m n ▷ powObj S k) ≫ concat S (m + n) k ≫ ι (m + n + k) := by
               rw [freeMonMul_ι_ι]
       have hR : ((ι m ⊗ₘ ι n) ⊗ₘ ι k) ≫ (α_ (freeMonObj S) (freeMonObj S) (freeMonObj S)).hom ≫
             (freeMonObj S ◁ freeMonMul S) ≫ freeMonMul S =
           (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
             (powObj S m ◁ concat S n k) ≫ concat S m (n + k) ≫ ι (m + (n + k)) := by
         calc ((ι m ⊗ₘ ι n) ⊗ₘ ι k) ≫ (α_ (freeMonObj S) (freeMonObj S) (freeMonObj S)).hom ≫
               (freeMonObj S ◁ freeMonMul S) ≫ freeMonMul S
             = (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
               (ι m ⊗ₘ (ι n ⊗ₘ ι k)) ≫ (freeMonObj S ◁ freeMonMul S) ≫ freeMonMul S := by
                 rw [← Category.assoc, associator_naturality, Category.assoc]
           _ = (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
               ((ι m ≫ 𝟙 (freeMonObj S)) ⊗ₘ ((ι n ⊗ₘ ι k) ≫ freeMonMul S)) ≫ freeMonMul S := by
                 rw [← Category.assoc (ι m ⊗ₘ (ι n ⊗ₘ ι k)), ← id_tensorHom,
                   MonoidalCategory.tensorHom_comp_tensorHom]
           _ = (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
               ((𝟙 (powObj S m) ≫ ι m) ⊗ₘ (concat S n k ≫ ι (n + k))) ≫ freeMonMul S := by
                 rw [freeMonMul_ι_ι, Category.comp_id, Category.id_comp]
           _ = (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
               (powObj S m ◁ concat S n k) ≫ (ι m ⊗ₘ ι (n + k)) ≫ freeMonMul S := by
                 rw [← Category.assoc (powObj S m ◁ concat S n k), ← id_tensorHom,
                   MonoidalCategory.tensorHom_comp_tensorHom]
           _ = (α_ (powObj S m) (powObj S n) (powObj S k)).hom ≫
               (powObj S m ◁ concat S n k) ≫ concat S m (n + k) ≫ ι (m + (n + k)) := by
                 rw [freeMonMul_ι_ι]
       rw [hL, hR, ← Category.assoc, concat_assoc]
       simp only [Category.assoc]
       rw [eqToHom_powObj_ι S (Nat.add_assoc m n k).symm] }⟩

private def freeMonUnit (S : C) : S ⟶ freeMonObj S :=
  (λ_ S).inv ≫ Sigma.ι (fun k : ℕ => powObj S k) 1

private lemma freeMon_ι_succ (S : C) (n : ℕ) :
    let _ := (mkFreeMon S).mon
    Sigma.ι (fun k : ℕ => powObj S k) (n + 1) =
      mMul (fst (powObj S n) S ≫ Sigma.ι (fun k : ℕ => powObj S k) n)
        (snd (powObj S n) S ≫ freeMonUnit S) := by
  let _ := (mkFreeMon S).mon
  change Sigma.ι (fun k : ℕ => powObj S k) (n + 1) =
    lift (fst (powObj S n) S ≫ Sigma.ι (fun k : ℕ => powObj S k) n)
      (snd (powObj S n) S ≫ (λ_ S).inv ≫ Sigma.ι (fun k : ℕ => powObj S k) 1) ≫
    freeMonMul S
  have h1 : lift (fst (powObj S n) S ≫ Sigma.ι (fun k : ℕ => powObj S k) n)
      (snd (powObj S n) S ≫ (λ_ S).inv ≫ Sigma.ι (fun k : ℕ => powObj S k) 1) =
      (powObj S n ◁ (λ_ S).inv) ≫
      (Sigma.ι (fun k : ℕ => powObj S k) n ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) 1) := by
    have h1a : lift (fst (powObj S n) S) (snd (powObj S n) S ≫ (λ_ S).inv) ≫
        (Sigma.ι (fun k : ℕ => powObj S k) n ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) 1) =
        lift (fst (powObj S n) S ≫ Sigma.ι (fun k : ℕ => powObj S k) n)
          ((snd (powObj S n) S ≫ (λ_ S).inv) ≫ Sigma.ι (fun k : ℕ => powObj S k) 1) := by
      exact lift_map _ _ _ _
    have h1b : lift (fst (powObj S n) S) (snd (powObj S n) S ≫ (λ_ S).inv) =
        powObj S n ◁ (λ_ S).inv := by
      ext <;> simp
    rw [← h1b, h1a]
    congr 1
    exact (Category.assoc _ _ _).symm
  rw [h1, Category.assoc]
  have h2 : (Sigma.ι (fun k : ℕ => powObj S k) n ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) 1) ≫
      freeMonMul S = concat S n 1 ≫ Sigma.ι (fun k : ℕ => powObj S k) (n + 1) :=
    freeMonMul_ι_ι S n 1
  erw [h2]
  change Sigma.ι (fun k : ℕ => powObj S k) (n + 1) =
    (powObj S n ◁ (λ_ S).inv) ≫
      ((α_ (powObj S n) (𝟙_ C) S).inv ≫ ((ρ_ (powObj S n)).hom ▷ S)) ≫
      Sigma.ι (fun k : ℕ => powObj S k) (n + 1)
  have htri : (powObj S n ◁ (λ_ S).inv) ≫ (α_ (powObj S n) (𝟙_ C) S).inv ≫
      ((ρ_ (powObj S n)).hom ▷ S) = 𝟙 (powObj S n ⊗ S) := by
    have ht := MonoidalCategory.triangle (powObj S n) S
    calc (powObj S n ◁ (λ_ S).inv) ≫ (α_ (powObj S n) (𝟙_ C) S).inv ≫
          ((ρ_ (powObj S n)).hom ▷ S)
        = (powObj S n ◁ (λ_ S).inv) ≫ (α_ (powObj S n) (𝟙_ C) S).inv ≫
          (α_ (powObj S n) (𝟙_ C) S).hom ≫ (powObj S n ◁ (λ_ S).hom) := by
            rw [← ht]
      _ = (powObj S n ◁ (λ_ S).inv) ≫ (powObj S n ◁ (λ_ S).hom) := by
            rw [Iso.inv_hom_id_assoc]
      _ = 𝟙 (powObj S n ⊗ S) := by rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  let ιnext : powObj S n ⊗ S ⟶ freeMonObj S := Sigma.ι (fun k : ℕ => powObj S k) (n + 1)
  change ιnext = (powObj S n ◁ (λ_ S).inv) ≫
    ((α_ (powObj S n) (𝟙_ C) S).inv ≫ ((ρ_ (powObj S n)).hom ▷ S)) ≫ ιnext
  rw [← Category.assoc, htri, Category.id_comp]

private def freeMonExtPow {S M : C} [MonObj M] (g : S ⟶ M) : ∀ n : ℕ, powObj S n ⟶ M
  | 0 => MonObj.one
  | n + 1 => (freeMonExtPow g n ⊗ₘ g) ≫ MonObj.mul

omit [MonoidalClosed C] [HasColimits C] in
private lemma freeMonExtPow_concat {S M : C} [MonObj M] (g : S ⟶ M) (m : ℕ) : ∀ n : ℕ,
    concat S m n ≫ freeMonExtPow g (m + n) =
      (freeMonExtPow g m ⊗ₘ freeMonExtPow g n) ≫ MonObj.mul
  | 0 => by
      change (ρ_ (powObj S m)).hom ≫ freeMonExtPow g m =
        (freeMonExtPow g m ⊗ₘ MonObj.one) ≫ MonObj.mul
      rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]
  | n + 1 => by
      change ((α_ (powObj S m) (powObj S n) S).inv ≫ (concat S m n ▷ S)) ≫
          (freeMonExtPow g (m + n) ⊗ₘ g) ≫ MonObj.mul =
        (freeMonExtPow g m ⊗ₘ ((freeMonExtPow g n ⊗ₘ g) ≫ MonObj.mul)) ≫ MonObj.mul
      rw [Category.assoc]
      have hstep : (concat S m n ▷ S) ≫ (freeMonExtPow g (m + n) ⊗ₘ g) =
          (concat S m n ≫ freeMonExtPow g (m + n)) ⊗ₘ g := by
        rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      rw [← Category.assoc (concat S m n ▷ S), hstep, freeMonExtPow_concat g m n]
      calc (α_ (powObj S m) (powObj S n) S).inv ≫
            (((freeMonExtPow g m ⊗ₘ freeMonExtPow g n) ≫ MonObj.mul) ⊗ₘ g) ≫ MonObj.mul
          = (α_ (powObj S m) (powObj S n) S).inv ≫
            ((freeMonExtPow g m ⊗ₘ freeMonExtPow g n) ⊗ₘ g) ≫ (MonObj.mul ▷ M) ≫ MonObj.mul := by
              rw [← Category.assoc ((freeMonExtPow g m ⊗ₘ freeMonExtPow g n) ⊗ₘ g),
                ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
        _ = (α_ (powObj S m) (powObj S n) S).inv ≫
            ((freeMonExtPow g m ⊗ₘ freeMonExtPow g n) ⊗ₘ g) ≫
            (α_ M M M).hom ≫ (M ◁ MonObj.mul) ≫ MonObj.mul := by
              rw [MonObj.mul_assoc]
        _ = (α_ (powObj S m) (powObj S n) S).inv ≫
            (α_ (powObj S m) (powObj S n) S).hom ≫
            (freeMonExtPow g m ⊗ₘ (freeMonExtPow g n ⊗ₘ g)) ≫ (M ◁ MonObj.mul) ≫ MonObj.mul := by
              rw [← Category.assoc ((freeMonExtPow g m ⊗ₘ freeMonExtPow g n) ⊗ₘ g),
                associator_naturality, Category.assoc]
        _ = (freeMonExtPow g m ⊗ₘ ((freeMonExtPow g n ⊗ₘ g) ≫ MonObj.mul)) ≫ MonObj.mul := by
              rw [Iso.inv_hom_id_assoc, ← Category.assoc, ← id_tensorHom,
                MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

private def freeMonExt {S M : C} [MonObj M] (g : S ⟶ M) : freeMonObj S ⟶ M :=
  Sigma.desc (fun n : ℕ => freeMonExtPow g n)

private lemma freeMonExt_isMonHom {S M : C} [MonObj M] (g : S ⟶ M) :
    let _ := (mkFreeMon S).mon
    IsMonHom (freeMonExt g) := by
  let _ := (mkFreeMon S).mon
  refine ⟨?_, ?_⟩
  · change Sigma.ι (fun k : ℕ => powObj S k) 0 ≫ Sigma.desc (fun n : ℕ => freeMonExtPow g n) =
      MonObj.one
    exact Sigma.ι_desc _ 0
  · refine freeMon_hom_ext2 S _ _ fun m n => ?_
    change (Sigma.ι (fun k : ℕ => powObj S k) m ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) n) ≫
        freeMonMul S ≫ freeMonExt g =
      (Sigma.ι (fun k : ℕ => powObj S k) m ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) n) ≫
        (freeMonExt g ⊗ₘ freeMonExt g) ≫ MonObj.mul
    rw [← Category.assoc, freeMonMul_ι_ι, Category.assoc]
    change concat S m n ≫ Sigma.ι (fun k : ℕ => powObj S k) (m + n) ≫
        Sigma.desc (fun r : ℕ => freeMonExtPow g r) =
      (Sigma.ι (fun k : ℕ => powObj S k) m ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) n) ≫
        (freeMonExt g ⊗ₘ freeMonExt g) ≫ MonObj.mul
    rw [Sigma.ι_desc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    change concat S m n ≫ freeMonExtPow g (m + n) =
      ((Sigma.ι (fun k : ℕ => powObj S k) m ≫ Sigma.desc (fun r : ℕ => freeMonExtPow g r)) ⊗ₘ
       (Sigma.ι (fun k : ℕ => powObj S k) n ≫ Sigma.desc (fun r : ℕ => freeMonExtPow g r))) ≫
      MonObj.mul
    rw [Sigma.ι_desc, Sigma.ι_desc]
    exact freeMonExtPow_concat g m n

omit [MonoidalClosed C] in
private lemma freeMonExt_unit {S M : C} [MonObj M] (g : S ⟶ M) :
    freeMonUnit S ≫ freeMonExt g = g := by
  have h1 : freeMonUnit S ≫ freeMonExt g =
      (λ_ S).inv ≫ (Sigma.ι (fun k : ℕ => powObj S k) 1 ≫
        Limits.Sigma.desc (fun n : ℕ => freeMonExtPow g n)) := by
    exact Category.assoc (λ_ S).inv (Sigma.ι (fun k : ℕ => powObj S k) 1) _
  erw [h1, Sigma.ι_desc]
  change (λ_ S).inv ≫ (MonObj.one ⊗ₘ g) ≫ MonObj.mul = g
  rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul, ← Category.assoc,
    ← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma freeMonExt_uniq {S M : C} [MonObj M] (g : S ⟶ M) (h : freeMonObj S ⟶ M)
    (hh : let _ := (mkFreeMon S).mon; IsMonHom h) (hunit : freeMonUnit S ≫ h = g) :
    h = freeMonExt g := by
  let _ := (mkFreeMon S).mon
  refine Sigma.hom_ext _ _ fun n => ?_
  rw [freeMonExt, Sigma.ι_desc]
  induction n with
  | zero =>
    exact @IsMonHom.one_hom C _ _ (freeMonObj S) M (mkFreeMon S).mon _ h hh
  | succ n ih =>
    have hstep := freeMon_ι_succ S n
    change Sigma.ι (fun k : ℕ => powObj S k) (n + 1) ≫ h = freeMonExtPow g (n + 1)
    rw [hstep]
    have hmc := @mMul_comp C _ _ (powObj S n ⊗ S) (freeMonObj S) M (mkFreeMon S).mon _
      (fst (powObj S n) S ≫ Sigma.ι (fun k : ℕ => powObj S k) n)
      (snd (powObj S n) S ≫ freeMonUnit S) h hh
    erw [hmc]
    rw [Category.assoc, Category.assoc, ih, hunit]
    change lift (fst (powObj S n) S ≫ freeMonExtPow g n) (snd (powObj S n) S ≫ g) ≫ MonObj.mul =
      (freeMonExtPow g n ⊗ₘ g) ≫ MonObj.mul
    rw [← lift_fst_comp_snd_comp]

private def freeMonInvPow {S : C} (σ : S ⟶ S) : ∀ n : ℕ, powObj S n ⟶ freeMonObj S
  | 0 => Sigma.ι (fun k : ℕ => powObj S k) 0
  | n + 1 =>
      letI := (mkFreeMon S).mon
      mMul (snd (powObj S n) S ≫ σ ≫ freeMonUnit S) (fst (powObj S n) S ≫ freeMonInvPow σ n)

private lemma freeMonInvPow_concat {S : C} (σ : S ⟶ S) (m : ℕ) : ∀ n : ℕ,
    let _ := (mkFreeMon S).mon
    concat S m n ≫ freeMonInvPow σ (m + n) =
      mMul (snd (powObj S m) (powObj S n) ≫ freeMonInvPow σ n)
        (fst (powObj S m) (powObj S n) ≫ freeMonInvPow σ m)
  | 0 => by
      let _ := (mkFreeMon S).mon
      change (ρ_ (powObj S m)).hom ≫ freeMonInvPow σ m =
        mMul (snd (powObj S m) (𝟙_ C) ≫ MonObj.one)
          (fst (powObj S m) (𝟙_ C) ≫ freeMonInvPow σ m)
      have h1 : snd (powObj S m) (𝟙_ C) ≫ MonObj.one (X := freeMonObj S) =
          mOne (powObj S m ⊗ 𝟙_ C) (freeMonObj S) := by
        unfold mOne; congr 1; exact toUnit_unique _ _
      rw [h1, mOne_mul]
      have h2 : (ρ_ (powObj S m)).hom = fst (powObj S m) (𝟙_ C) := rightUnitor_hom _
      rw [h2]
  | n + 1 => by
      let _ := (mkFreeMon S).mon
      change ((α_ (powObj S m) (powObj S n) S).inv ≫ (concat S m n ▷ S)) ≫
          mMul (snd (powObj S (m + n)) S ≫ σ ≫ freeMonUnit S)
            (fst (powObj S (m + n)) S ≫ freeMonInvPow σ (m + n)) =
        mMul (snd (powObj S m) (powObj S n ⊗ S) ≫
            mMul (snd (powObj S n) S ≫ σ ≫ freeMonUnit S)
              (fst (powObj S n) S ≫ freeMonInvPow σ n))
          (fst (powObj S m) (powObj S n ⊗ S) ≫ freeMonInvPow σ m)
      rw [comp_mMul, comp_mMul, mMul_assoc]
      congr 1
      · simp [Category.assoc]
      · have h1 : ((α_ (powObj S m) (powObj S n) S).inv ≫ (concat S m n ▷ S)) ≫
            fst (powObj S (m + n)) S =
            (α_ (powObj S m) (powObj S n) S).inv ≫ fst (powObj S m ⊗ powObj S n) S ≫
            concat S m n := by
          simp [Category.assoc]
        rw [← Category.assoc, h1, Category.assoc, Category.assoc, freeMonInvPow_concat σ m n,
          comp_mMul, comp_mMul]
        simp

private def freeMonInv {S : C} (σ : S ⟶ S) : freeMonObj S ⟶ freeMonObj S :=
  Sigma.desc (fun n : ℕ => freeMonInvPow σ n)

private lemma freeMonInv_one {S : C} (σ : S ⟶ S) :
    let _ := (mkFreeMon S).mon
    MonObj.one ≫ freeMonInv σ = MonObj.one := by
  let _ := (mkFreeMon S).mon
  exact Sigma.ι_desc _ 0

private lemma freeMonInv_unit {S : C} (σ : S ⟶ S) :
    freeMonUnit S ≫ freeMonInv σ = σ ≫ freeMonUnit S := by
  let _ := (mkFreeMon S).mon
  have h0 : freeMonUnit S ≫ freeMonInv σ =
      (λ_ S).inv ≫ (Sigma.ι (fun k : ℕ => powObj S k) 1 ≫
        Limits.Sigma.desc (fun n : ℕ => freeMonInvPow σ n)) :=
    Category.assoc (λ_ S).inv (Sigma.ι (fun k : ℕ => powObj S k) 1) _
  erw [h0, Sigma.ι_desc]
  change (λ_ S).inv ≫
    mMul (snd (𝟙_ C) S ≫ σ ≫ freeMonUnit S) (fst (𝟙_ C) S ≫ MonObj.one) = σ ≫ freeMonUnit S
  have h1 : fst (𝟙_ C) S ≫ MonObj.one (X := freeMonObj S) = mOne (𝟙_ C ⊗ S) (freeMonObj S) := by
    unfold mOne; congr 1; exact toUnit_unique _ _
  rw [h1, mMul_one]
  have h2 : snd (𝟙_ C) S = (λ_ S).hom := (leftUnitor_hom _).symm
  rw [h2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private lemma freeMonInv_anti {S : C} (σ : S ⟶ S) {T : C} (u v : T ⟶ freeMonObj S) :
    let _ := (mkFreeMon S).mon
    mMul u v ≫ freeMonInv σ = mMul (v ≫ freeMonInv σ) (u ≫ freeMonInv σ) := by
  let _ := (mkFreeMon S).mon
  have hgen : freeMonMul S ≫ freeMonInv σ =
      mMul (snd (freeMonObj S) (freeMonObj S) ≫ freeMonInv σ)
        (fst (freeMonObj S) (freeMonObj S) ≫ freeMonInv σ) := by
    refine freeMon_hom_ext2 S _ _ fun m n => ?_
    rw [← Category.assoc, freeMonMul_ι_ι, Category.assoc]
    change concat S m n ≫ Sigma.ι (fun k : ℕ => powObj S k) (m + n) ≫
        Sigma.desc (fun r : ℕ => freeMonInvPow σ r) =
      (Sigma.ι (fun k : ℕ => powObj S k) m ⊗ₘ Sigma.ι (fun k : ℕ => powObj S k) n) ≫
        mMul (snd (freeMonObj S) (freeMonObj S) ≫ freeMonInv σ)
          (fst (freeMonObj S) (freeMonObj S) ≫ freeMonInv σ)
    rw [Sigma.ι_desc, comp_mMul, freeMonInvPow_concat σ m n]
    simp [freeMonInv]
  calc mMul u v ≫ freeMonInv σ
      = lift u v ≫ freeMonMul S ≫ freeMonInv σ := by change (lift u v ≫ freeMonMul S) ≫ _ = _; rw [Category.assoc]
    _ = lift u v ≫ mMul (snd (freeMonObj S) (freeMonObj S) ≫ freeMonInv σ)
          (fst (freeMonObj S) (freeMonObj S) ≫ freeMonInv σ) := by rw [hgen]
    _ = mMul (v ≫ freeMonInv σ) (u ≫ freeMonInv σ) := by
          rw [comp_mMul, lift_snd_assoc, lift_fst_assoc]

/-- Explicit construction of the free group object `F(X)` on `X : C` together with its unit
and universal property. -/
private def freeGrpData (X : C) :
    Σ' (G : Grp C) (ηX : X ⟶ G.X),
      ∀ (H : Grp C) (f : X ⟶ H.X), ∃! φ : G ⟶ H, ηX ≫ φ.hom.hom = f := by
  let S : C := coprod X X
  let σ : S ⟶ S := coprod.desc coprod.inr coprod.inl
  have hσσ : σ ≫ σ = 𝟙 S := by
    refine coprod.hom_ext ?_ ?_
    · rw [← Category.assoc, coprod.inl_desc, coprod.inr_desc, Category.comp_id]
    · rw [← Category.assoc, coprod.inr_desc, coprod.inl_desc, Category.comp_id]
  let W : C := freeMonObj S
  letI hMonW : MonObj W := (mkFreeMon S).mon
  let ι₁ : S ⟶ W := freeMonUnit S
  let invW : W ⟶ W := freeMonInv σ
  let R : C := (W ⊗ S) ⊗ W
  let d₀ : R ⟶ W :=
    mMul (mMul (mMul (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) ≫ ι₁))
      ((fst _ _ ≫ snd _ _) ≫ σ ≫ ι₁)) (snd _ _)
  let d₁ : R ⟶ W := mMul (fst _ _ ≫ fst _ _) (snd _ _)
  have hd₀_eval : ∀ {T : C} (u : T ⟶ W) (s : T ⟶ S) (v : T ⟶ W),
      lift (lift u s) v ≫ d₀ = mMul (mMul (mMul u (s ≫ ι₁)) (s ≫ σ ≫ ι₁)) v := by
    intro T u s v
    simp [d₀, comp_mMul, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
  have hd₁_eval : ∀ {T : C} (u : T ⟶ W) (s : T ⟶ S) (v : T ⟶ W),
      lift (lift u s) v ≫ d₁ = mMul u v := by
    intro T u s v
    simp [d₁, comp_mMul, lift_fst_assoc, lift_fst, lift_snd]
  let G : C := coequalizer d₀ d₁
  let q : W ⟶ G := coequalizer.π d₀ d₁
  have hcond : d₀ ≫ q = d₁ ≫ q := coequalizer.condition d₀ d₁
  have hR : (d₀ ▷ W) ≫ MonObj.mul ≫ q = (d₁ ▷ W) ≫ MonObj.mul ≫ q := by
    let u : R ⊗ W ⟶ W := fst _ _ ≫ fst _ _ ≫ fst _ _
    let s : R ⊗ W ⟶ S := fst _ _ ≫ fst _ _ ≫ snd _ _
    let v : R ⊗ W ⟶ W := fst _ _ ≫ snd _ _
    let w : R ⊗ W ⟶ W := snd _ _
    have hL0 : (d₀ ▷ W) ≫ MonObj.mul = lift (lift u s) (mMul v w) ≫ d₀ := by
      rw [hd₀_eval, ← mMul_assoc]
      have h1 : (d₀ ▷ W) ≫ MonObj.mul = mMul (fst R W ≫ d₀) w := by
        unfold mMul; congr 1; ext <;> simp [w]
      rw [h1]
      have h2 : fst R W ≫ d₀ = mMul (mMul (mMul u (s ≫ ι₁)) (s ≫ σ ≫ ι₁)) v := by
        simp [d₀, u, s, v, comp_mMul, Category.assoc]
      rw [h2]
    have hL1 : (d₁ ▷ W) ≫ MonObj.mul = lift (lift u s) (mMul v w) ≫ d₁ := by
      rw [hd₁_eval, ← mMul_assoc]
      have h1 : (d₁ ▷ W) ≫ MonObj.mul = mMul (fst R W ≫ d₁) w := by
        unfold mMul; congr 1; ext <;> simp [w]
      rw [h1]
      have h2 : fst R W ≫ d₁ = mMul u v := by
        simp [d₁, u, v, comp_mMul]
      rw [h2]
    rw [← Category.assoc, hL0, Category.assoc, hcond, ← Category.assoc, ← hL1, Category.assoc]
  have hL : (W ◁ d₀) ≫ MonObj.mul ≫ q = (W ◁ d₁) ≫ MonObj.mul ≫ q := by
    let w : W ⊗ R ⟶ W := fst _ _
    let u : W ⊗ R ⟶ W := snd _ _ ≫ fst _ _ ≫ fst _ _
    let s : W ⊗ R ⟶ S := snd _ _ ≫ fst _ _ ≫ snd _ _
    let v : W ⊗ R ⟶ W := snd _ _ ≫ snd _ _
    have hL0 : (W ◁ d₀) ≫ MonObj.mul = lift (lift (mMul w u) s) v ≫ d₀ := by
      rw [hd₀_eval, mMul_assoc, mMul_assoc, mMul_assoc]
      have h1 : (W ◁ d₀) ≫ MonObj.mul = mMul w (snd W R ≫ d₀) := by
        unfold mMul; congr 1; ext <;> simp [w]
      rw [h1]
      have h2 : snd W R ≫ d₀ = mMul (mMul (mMul u (s ≫ ι₁)) (s ≫ σ ≫ ι₁)) v := by
        simp [d₀, u, s, v, comp_mMul, Category.assoc]
      rw [h2, mMul_assoc, mMul_assoc]
    have hL1 : (W ◁ d₁) ≫ MonObj.mul = lift (lift (mMul w u) s) v ≫ d₁ := by
      rw [hd₁_eval, mMul_assoc]
      have h1 : (W ◁ d₁) ≫ MonObj.mul = mMul w (snd W R ≫ d₁) := by
        unfold mMul; congr 1; ext <;> simp [w]
      rw [h1]
      have h2 : snd W R ≫ d₁ = mMul u v := by
        simp [d₁, u, v, comp_mMul]
      rw [h2]
    rw [← Category.assoc, hL0, Category.assoc, hcond, ← Category.assoc, ← hL1, Category.assoc]
  let qdata := mkQuotientMon d₀ d₁ hR hL
  letI hMonG : MonObj G := qdata.mon
  haveI hqMon : IsMonHom q := qdata.isHom
  have hinv_cond : d₀ ≫ invW ≫ q = d₁ ≫ invW ≫ q := by
    let u : R ⟶ W := fst _ _ ≫ fst _ _
    let s : R ⟶ S := fst _ _ ≫ snd _ _
    let v : R ⟶ W := snd _ _
    have h0 : d₀ ≫ invW = lift (lift (v ≫ invW) s) (u ≫ invW) ≫ d₀ := by
      rw [hd₀_eval]
      change mMul (mMul (mMul u (s ≫ ι₁)) (s ≫ σ ≫ ι₁)) v ≫ invW = _
      rw [freeMonInv_anti, freeMonInv_anti, freeMonInv_anti]
      have h1 : (s ≫ ι₁) ≫ invW = s ≫ σ ≫ ι₁ := by
        rw [Category.assoc, freeMonInv_unit]
      have h2 : (s ≫ σ ≫ ι₁) ≫ invW = s ≫ ι₁ := by
        simp only [Category.assoc, ι₁, invW, freeMonInv_unit]
        rw [← Category.assoc σ, hσσ, Category.id_comp]
      rw [h1, h2, ← mMul_assoc, ← mMul_assoc]
    have h1 : d₁ ≫ invW = lift (lift (v ≫ invW) s) (u ≫ invW) ≫ d₁ := by
      rw [hd₁_eval]
      change mMul u v ≫ invW = _
      exact freeMonInv_anti σ u v
    rw [← Category.assoc, h0, Category.assoc, hcond, ← Category.assoc, ← h1, Category.assoc]
  let ιG : G ⟶ G := coequalizer.desc (invW ≫ q) (by simpa [Category.assoc] using hinv_cond)
  have hιG : q ≫ ιG = invW ≫ q := coequalizer.π_desc _ _
  have hpair_q : ∀ {T : C} (s : T ⟶ S),
      mMul (s ≫ ι₁ ≫ q) (s ≫ σ ≫ ι₁ ≫ q) = mOne T G := by
    intro T s
    have h0 : lift (lift (mOne T W) s) (mOne T W) ≫ d₀ ≫ q =
        mMul (s ≫ ι₁ ≫ q) (s ≫ σ ≫ ι₁ ≫ q) := by
      rw [← Category.assoc, hd₀_eval, mOne_mul, mMul_one, mMul_comp, Category.assoc,
        Category.assoc, Category.assoc]
    rw [← h0, hcond, ← Category.assoc, hd₁_eval, mOne_mul, mOne_comp]
  have hleft_n : ∀ n : ℕ,
      mMul (Sigma.ι (fun k : ℕ => powObj S k) n ≫ invW ≫ q)
        (Sigma.ι (fun k : ℕ => powObj S k) n ≫ q) = mOne (powObj S n) G := by
    intro n
    induction n with
    | zero =>
      change mMul (MonObj.one ≫ invW ≫ q) (MonObj.one ≫ q) = mOne (𝟙_ C) G
      rw [← Category.assoc MonObj.one invW, freeMonInv_one]
      have h1 : MonObj.one (X := W) ≫ q = mOne (𝟙_ C) G := by
        simp [mOne, IsMonHom.one_hom, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C))]
      rw [h1, mOne_mul]
    | succ n ih =>
      let ιn := Sigma.ι (fun k : ℕ => powObj S k) n
      let f1 := fst (powObj S n) S
      let f2 := snd (powObj S n) S
      have hstep : Sigma.ι (fun k : ℕ => powObj S k) (n + 1) =
          mMul (f1 ≫ ιn) (f2 ≫ ι₁) := freeMon_ι_succ S n
      have hanti : mMul (f1 ≫ ιn) (f2 ≫ ι₁) ≫ invW =
          mMul ((f2 ≫ ι₁) ≫ invW) ((f1 ≫ ιn) ≫ invW) := freeMonInv_anti σ (f1 ≫ ιn) (f2 ≫ ι₁)
      have hstep_inv : Sigma.ι (fun k : ℕ => powObj S k) (n + 1) ≫ invW ≫ q =
          mMul ((f2 ≫ ι₁) ≫ invW ≫ q) ((f1 ≫ ιn) ≫ invW ≫ q) := by
        rw [hstep]
        calc mMul (f1 ≫ ιn) (f2 ≫ ι₁) ≫ invW ≫ q
            = (mMul (f1 ≫ ιn) (f2 ≫ ι₁) ≫ invW) ≫ q := (Category.assoc _ _ _).symm
          _ = mMul ((f2 ≫ ι₁) ≫ invW) ((f1 ≫ ιn) ≫ invW) ≫ q := congrArg (· ≫ q) hanti
          _ = mMul (((f2 ≫ ι₁) ≫ invW) ≫ q) (((f1 ≫ ιn) ≫ invW) ≫ q) := mMul_comp _ _ q
          _ = mMul ((f2 ≫ ι₁) ≫ invW ≫ q) ((f1 ≫ ιn) ≫ invW ≫ q) := by
                simp only [Category.assoc]
      have hstep_q : Sigma.ι (fun k : ℕ => powObj S k) (n + 1) ≫ q =
          mMul ((f1 ≫ ιn) ≫ q) ((f2 ≫ ι₁) ≫ q) := by
        rw [hstep]
        exact mMul_comp (f1 ≫ ιn) (f2 ≫ ι₁) q
      rw [hstep_inv, hstep_q]
      have h2 : (f2 ≫ ι₁) ≫ invW ≫ q = f2 ≫ σ ≫ ι₁ ≫ q := by
        rw [Category.assoc, ← Category.assoc ι₁ invW q, freeMonInv_unit, Category.assoc]
      have h3 : (f1 ≫ ιn) ≫ invW ≫ q = f1 ≫ ιn ≫ invW ≫ q := by simp [Category.assoc]
      have h4 : (f1 ≫ ιn) ≫ q = f1 ≫ ιn ≫ q := by simp [Category.assoc]
      have h5 : (f2 ≫ ι₁) ≫ q = f2 ≫ ι₁ ≫ q := by simp [Category.assoc]
      rw [h2, h3, h4, h5]
      erw [mMul_assoc, ← mMul_assoc (f1 ≫ ιn ≫ invW ≫ q)]
      change mMul (f2 ≫ σ ≫ ι₁ ≫ q) (mMul (mMul (f1 ≫ ιn ≫ invW ≫ q) (f1 ≫ ιn ≫ q)) (f2 ≫ ι₁ ≫ q)) =
        mOne (powObj S n ⊗ S) G
      rw [← comp_mMul, ih, comp_mOne, mOne_mul]
      have h6 : f2 ≫ ι₁ ≫ q = (f2 ≫ σ) ≫ σ ≫ ι₁ ≫ q := by
        rw [Category.assoc, ← Category.assoc σ, hσσ, Category.id_comp]
      rw [h6]
      have h7 : f2 ≫ σ ≫ ι₁ ≫ q = (f2 ≫ σ) ≫ ι₁ ≫ q := by simp [Category.assoc]
      rw [h7]
      exact hpair_q (f2 ≫ σ)
  have hright_n : ∀ n : ℕ,
      mMul (Sigma.ι (fun k : ℕ => powObj S k) n ≫ q)
        (Sigma.ι (fun k : ℕ => powObj S k) n ≫ invW ≫ q) = mOne (powObj S n) G := by
    intro n
    induction n with
    | zero =>
      change mMul (MonObj.one ≫ q) (MonObj.one ≫ invW ≫ q) = mOne (𝟙_ C) G
      rw [← Category.assoc MonObj.one invW, freeMonInv_one]
      have h1 : MonObj.one (X := W) ≫ q = mOne (𝟙_ C) G := by
        simp [mOne, IsMonHom.one_hom, toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C))]
      rw [h1, mOne_mul]
    | succ n ih =>
      let ιn := Sigma.ι (fun k : ℕ => powObj S k) n
      let f1 := fst (powObj S n) S
      let f2 := snd (powObj S n) S
      have hstep : Sigma.ι (fun k : ℕ => powObj S k) (n + 1) =
          mMul (f1 ≫ ιn) (f2 ≫ ι₁) := freeMon_ι_succ S n
      have hanti : mMul (f1 ≫ ιn) (f2 ≫ ι₁) ≫ invW =
          mMul ((f2 ≫ ι₁) ≫ invW) ((f1 ≫ ιn) ≫ invW) := freeMonInv_anti σ (f1 ≫ ιn) (f2 ≫ ι₁)
      have hstep_inv : Sigma.ι (fun k : ℕ => powObj S k) (n + 1) ≫ invW ≫ q =
          mMul ((f2 ≫ ι₁) ≫ invW ≫ q) ((f1 ≫ ιn) ≫ invW ≫ q) := by
        rw [hstep]
        calc mMul (f1 ≫ ιn) (f2 ≫ ι₁) ≫ invW ≫ q
            = (mMul (f1 ≫ ιn) (f2 ≫ ι₁) ≫ invW) ≫ q := (Category.assoc _ _ _).symm
          _ = mMul ((f2 ≫ ι₁) ≫ invW) ((f1 ≫ ιn) ≫ invW) ≫ q := congrArg (· ≫ q) hanti
          _ = mMul (((f2 ≫ ι₁) ≫ invW) ≫ q) (((f1 ≫ ιn) ≫ invW) ≫ q) := mMul_comp _ _ q
          _ = mMul ((f2 ≫ ι₁) ≫ invW ≫ q) ((f1 ≫ ιn) ≫ invW ≫ q) := by
                simp only [Category.assoc]
      have hstep_q : Sigma.ι (fun k : ℕ => powObj S k) (n + 1) ≫ q =
          mMul ((f1 ≫ ιn) ≫ q) ((f2 ≫ ι₁) ≫ q) := by
        rw [hstep]
        exact mMul_comp (f1 ≫ ιn) (f2 ≫ ι₁) q
      rw [hstep_inv, hstep_q]
      have h2 : (f2 ≫ ι₁) ≫ invW ≫ q = f2 ≫ σ ≫ ι₁ ≫ q := by
        rw [Category.assoc, ← Category.assoc ι₁ invW q, freeMonInv_unit, Category.assoc]
      have h3 : (f1 ≫ ιn) ≫ invW ≫ q = f1 ≫ ιn ≫ invW ≫ q := by simp [Category.assoc]
      have h4 : (f1 ≫ ιn) ≫ q = f1 ≫ ιn ≫ q := by simp [Category.assoc]
      have h5 : (f2 ≫ ι₁) ≫ q = f2 ≫ ι₁ ≫ q := by simp [Category.assoc]
      rw [h2, h3, h4, h5]
      erw [mMul_assoc, ← mMul_assoc (f2 ≫ ι₁ ≫ q)]
      change mMul (f1 ≫ ιn ≫ q) (mMul (mMul (f2 ≫ ι₁ ≫ q) (f2 ≫ σ ≫ ι₁ ≫ q)) (f1 ≫ ιn ≫ invW ≫ q)) =
        mOne (powObj S n ⊗ S) G
      rw [hpair_q f2, mOne_mul, ← comp_mMul, ih, comp_mOne]
  let hGrpG : GrpObj G :=
    { toMonObj := hMonG
      inv := ιG
      left_inv := by
        rw [← cancel_epi q]
        refine Sigma.hom_ext _ _ fun n => ?_
        calc Sigma.ι (fun k : ℕ => powObj S k) n ≫ q ≫ lift ιG (𝟙 G) ≫ MonObj.mul
            = Sigma.ι (fun k : ℕ => powObj S k) n ≫ mMul (q ≫ ιG) q := by
                simp [mMul, comp_lift_assoc]
          _ = mMul (Sigma.ι (fun k : ℕ => powObj S k) n ≫ invW ≫ q)
                (Sigma.ι (fun k : ℕ => powObj S k) n ≫ q) := by
                rw [hιG, comp_mMul]
          _ = mOne (powObj S n) G := hleft_n n
          _ = Sigma.ι (fun k : ℕ => powObj S k) n ≫ q ≫ toUnit G ≫ MonObj.one := by
                simp [mOne]
      right_inv := by
        rw [← cancel_epi q]
        refine Sigma.hom_ext _ _ fun n => ?_
        calc Sigma.ι (fun k : ℕ => powObj S k) n ≫ q ≫ lift (𝟙 G) ιG ≫ MonObj.mul
            = Sigma.ι (fun k : ℕ => powObj S k) n ≫ mMul q (q ≫ ιG) := by
                simp [mMul, comp_lift_assoc]
          _ = mMul (Sigma.ι (fun k : ℕ => powObj S k) n ≫ q)
                (Sigma.ι (fun k : ℕ => powObj S k) n ≫ invW ≫ q) := by
                rw [hιG, comp_mMul]
          _ = mOne (powObj S n) G := hright_n n
          _ = Sigma.ι (fun k : ℕ => powObj S k) n ≫ q ≫ toUnit G ≫ MonObj.one := by
                simp [mOne] }
  let Ggrp : Grp C := @Grp.mk C _ _ G hGrpG
  let ηX : X ⟶ Ggrp.X := coprod.inl ≫ ι₁ ≫ q
  refine ⟨Ggrp, ηX, fun H f => ?_⟩
  let g : S ⟶ H.X := coprod.desc f (gInv f)
  let fW : W ⟶ H.X := freeMonExt g
  have _ : IsMonHom fW := freeMonExt_isMonHom g
  have hg_pair : mMul g (σ ≫ g) = mOne S H.X := by
    refine coprod.hom_ext ?_ ?_
    · rw [comp_mMul, comp_mOne]
      have h1 : coprod.inl ≫ g = f := coprod.inl_desc _ _
      have h2 : coprod.inl ≫ σ ≫ g = gInv f := by
        rw [← Category.assoc, coprod.inl_desc, coprod.inr_desc]
      rw [h1, h2, mMul_gInv]
    · rw [comp_mMul, comp_mOne]
      have h1 : coprod.inr ≫ g = gInv f := coprod.inr_desc _ _
      have h2 : coprod.inr ≫ σ ≫ g = f := by
        rw [← Category.assoc, coprod.inr_desc, coprod.inl_desc]
      rw [h1, h2, gInv_mul]
  have hfW_cond : d₀ ≫ fW = d₁ ≫ fW := by
    change mMul (mMul (mMul (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) ≫ ι₁))
        ((fst _ _ ≫ snd _ _) ≫ σ ≫ ι₁)) (snd _ _) ≫ fW =
      mMul (fst _ _ ≫ fst _ _) (snd _ _) ≫ fW
    rw [mMul_comp, mMul_comp, mMul_comp, mMul_comp]
    have h1 : ((fst (W ⊗ S) W ≫ snd W S) ≫ ι₁) ≫ fW = (fst (W ⊗ S) W ≫ snd W S) ≫ g := by
      rw [Category.assoc, freeMonExt_unit]
    have h2 : ((fst (W ⊗ S) W ≫ snd W S) ≫ σ ≫ ι₁) ≫ fW =
        (fst (W ⊗ S) W ≫ snd W S) ≫ σ ≫ g := by
      rw [Category.assoc (fst (W ⊗ S) W ≫ snd W S), Category.assoc σ ι₁ fW, freeMonExt_unit]
    rw [h1, h2, mMul_assoc ((fst (W ⊗ S) W ≫ fst W S) ≫ fW), ← comp_mMul, hg_pair, comp_mOne,
      mMul_one]
  let fG : G ⟶ H.X := coequalizer.desc fW hfW_cond
  have hfG : q ≫ fG = fW := coequalizer.π_desc _ _
  have hfGMon : IsMonHom fG := by
    refine ⟨?_, ?_⟩
    · change (MonObj.one ≫ q) ≫ fG = MonObj.one
      rw [Category.assoc, hfG, IsMonHom.one_hom]
    · have _ : Epi (q ⊗ₘ q) := epi_tensor_coeq d₀ d₁
      rw [← cancel_epi (q ⊗ₘ q)]
      calc (q ⊗ₘ q) ≫ MonObj.mul ≫ fG
          = ((q ⊗ₘ q) ≫ MonObj.mul) ≫ fG := by rw [Category.assoc]
        _ = (MonObj.mul ≫ q) ≫ fG := by rw [IsMonHom.mul_hom]
        _ = MonObj.mul ≫ fW := by rw [Category.assoc, hfG]
        _ = (fW ⊗ₘ fW) ≫ MonObj.mul := IsMonHom.mul_hom fW
        _ = ((q ⊗ₘ q) ≫ (fG ⊗ₘ fG)) ≫ MonObj.mul := by
              rw [MonoidalCategory.tensorHom_comp_tensorHom, hfG]
        _ = (q ⊗ₘ q) ≫ (fG ⊗ₘ fG) ≫ MonObj.mul := by rw [Category.assoc]
  refine ⟨@Grp.homMk C _ _ Ggrp H fG hfGMon, ?_, fun ψ hψ => ?_⟩
  · change (coprod.inl ≫ ι₁ ≫ q) ≫ fG = f
    rw [Category.assoc, Category.assoc, hfG, freeMonExt_unit, coprod.inl_desc]
  · refine Grp.hom_ext _ _ ?_
    rw [← cancel_epi q]
    have hψ_mon : IsMonHom (q ≫ ψ.hom.hom) := inferInstance
    have hunit : ι₁ ≫ (q ≫ ψ.hom.hom) = g := by
      refine coprod.hom_ext ?_ ?_
      · rw [coprod.inl_desc]
        simpa only [ηX, Category.assoc] using hψ
      · have hinr : coprod.inr = coprod.inl ≫ σ := (coprod.inl_desc coprod.inr coprod.inl).symm
        calc coprod.inr ≫ ι₁ ≫ q ≫ ψ.hom.hom
            = coprod.inl ≫ (σ ≫ ι₁) ≫ q ≫ ψ.hom.hom := by rw [hinr, Category.assoc, Category.assoc]
          _ = coprod.inl ≫ (ι₁ ≫ invW) ≫ q ≫ ψ.hom.hom := by rw [freeMonInv_unit]
          _ = coprod.inl ≫ ι₁ ≫ (invW ≫ q) ≫ ψ.hom.hom := by simp [Category.assoc]
          _ = coprod.inl ≫ ι₁ ≫ (q ≫ ιG) ≫ ψ.hom.hom := by rw [hιG]
          _ = gInv ((coprod.inl ≫ ι₁ ≫ q) ≫ ψ.hom.hom) := by
                have hgc := @gInv_comp C _ _ X Ggrp.X H.X hGrpG _ (coprod.inl ≫ ι₁ ≫ q)
                  ψ.hom.hom _
                change coprod.inl ≫ ι₁ ≫ (q ≫ ιG) ≫ ψ.hom.hom =
                  ((coprod.inl ≫ ι₁ ≫ q) ≫ ψ.hom.hom) ≫ GrpObj.inv
                change ((coprod.inl ≫ ι₁ ≫ q) ≫ ιG) ≫ ψ.hom.hom =
                  ((coprod.inl ≫ ι₁ ≫ q) ≫ ψ.hom.hom) ≫ GrpObj.inv at hgc
                simpa only [Category.assoc] using hgc
          _ = gInv f := by rw [hψ]
          _ = coprod.inr ≫ g := (coprod.inr_desc _ _).symm
    have heqW : q ≫ ψ.hom.hom = fW := freeMonExt_uniq g (q ≫ ψ.hom.hom) hψ_mon hunit
    exact heqW.trans hfG.symm

private lemma freeGrpAdj :
    ∃ F : C ⥤ Grp C, Nonempty (F ⊣ Grp.forget C) := by
  let _ : MonoidalClosed C := inferInstance
  let data := fun X : C => freeGrpData (C := C) X
  let Fobj : C → Grp C := fun X => (data X).1
  let η : ∀ X : C, X ⟶ (Fobj X).X := fun X => (data X).2.1
  let liftF : ∀ (X : C) (H : Grp C), (X ⟶ H.X) → (Fobj X ⟶ H) :=
    fun X H f => Classical.choose ((data X).2.2 H f)
  have hlift_fac : ∀ (X : C) (H : Grp C) (f : X ⟶ H.X),
      η X ≫ (liftF X H f).hom.hom = f :=
    fun X H f => (Classical.choose_spec ((data X).2.2 H f)).1
  have hlift_uniq : ∀ (X : C) (H : Grp C) (f : X ⟶ H.X) (φ : Fobj X ⟶ H),
      η X ≫ φ.hom.hom = f → φ = liftF X H f :=
    fun X H f φ hφ => (Classical.choose_spec ((data X).2.2 H f)).2 φ hφ
  let e : ∀ (X : C) (H : Grp C), (Fobj X ⟶ H) ≃ (X ⟶ (Grp.forget C).obj H) :=
    fun X H =>
      { toFun := fun φ => η X ≫ φ.hom.hom
        invFun := fun f => liftF X H f
        left_inv := fun φ => (hlift_uniq X H (η X ≫ φ.hom.hom) φ rfl).symm
        right_inv := fun f => hlift_fac X H f }
  have he : ∀ (X : C) (H H' : Grp C) (g : H ⟶ H') (h : Fobj X ⟶ H),
      e X H' (h ≫ g) = e X H h ≫ (Grp.forget C).map g := by
    intro X H H' g h
    change η X ≫ (h.hom.hom ≫ g.hom.hom) = (η X ≫ h.hom.hom) ≫ g.hom.hom
    exact (Category.assoc _ _ _).symm
  exact ⟨Adjunction.leftAdjointOfEquiv e he, ⟨Adjunction.adjunctionOfEquivLeft e he⟩⟩

private lemma isRightAdjoint_grpForget : (Grp.forget C).IsRightAdjoint := by
  obtain ⟨F, ⟨adj⟩⟩ := @freeGrpAdj C _ _ _ _
  exact ⟨F, ⟨adj⟩⟩

end FreeGroupObject

section CocompletenessOfGrp

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [HasColimits C]

private lemma hasCoproducts_grp : HasCoproducts.{0} (Grp C) := by
  have _ : HasCoequalizers (Grp C) := hasCoequalizers_grp
  obtain ⟨F, ⟨adj⟩⟩ := freeGrpAdj (C := C)
  refine fun J => ⟨fun D => ?_⟩
  let G : J → Grp C := fun j => D.obj ⟨j⟩
  let X : C := ∐ (fun j : J => (G j).X)
  let Y : C := ∐ (fun j : J => (G j).X ⊗ (G j).X)
  let ηX : X ⟶ (F.obj X).X := adj.unit.app X
  let α₁ : Y ⟶ (F.obj X).X :=
    Sigma.desc fun j : J => MonObj.mul ≫ Sigma.ι (fun k : J => (G k).X) j ≫ ηX
  let α₂ : Y ⟶ (F.obj X).X :=
    Sigma.desc fun j : J =>
      ((Sigma.ι (fun k : J => (G k).X) j ≫ ηX) ⊗ₘ
       (Sigma.ι (fun k : J => (G k).X) j ≫ ηX)) ≫ MonObj.mul
  let f₁ : F.obj Y ⟶ F.obj X := (adj.homEquiv Y (F.obj X)).symm α₁
  let f₂ : F.obj Y ⟶ F.obj X := (adj.homEquiv Y (F.obj X)).symm α₂
  let Q : Grp C := coequalizer f₁ f₂
  let q : F.obj X ⟶ Q := coequalizer.π f₁ f₂
  have hf_cond : α₁ ≫ q.hom.hom = α₂ ≫ q.hom.hom := by
    have h1 := congrArg (adj.homEquiv Y Q) (coequalizer.condition f₁ f₂)
    have h2 : adj.homEquiv Y Q (f₁ ≫ q) = α₁ ≫ q.hom.hom := by
      rw [Adjunction.homEquiv_naturality_right]
      exact congrArg (· ≫ q.hom.hom) ((adj.homEquiv Y (F.obj X)).apply_symm_apply α₁)
    have h3 : adj.homEquiv Y Q (f₂ ≫ q) = α₂ ≫ q.hom.hom := by
      rw [Adjunction.homEquiv_naturality_right]
      exact congrArg (· ≫ q.hom.hom) ((adj.homEquiv Y (F.obj X)).apply_symm_apply α₂)
    rw [← h2, ← h3]
    exact h1
  let injX : ∀ j : J, (G j).X ⟶ Q.X :=
    fun j => Sigma.ι (fun k : J => (G k).X) j ≫ ηX ≫ q.hom.hom
  have hinj_mul : ∀ j : J,
      MonObj.mul ≫ injX j = (injX j ⊗ₘ injX j) ≫ MonObj.mul := by
    intro j
    have hj := congrArg (fun k : Y ⟶ Q.X => Sigma.ι (fun r : J => (G r).X ⊗ (G r).X) j ≫ k)
      hf_cond
    simp only [α₁, α₂, ← Category.assoc, Sigma.ι_desc] at hj
    simp only [Category.assoc] at hj
    calc MonObj.mul ≫ injX j
        = MonObj.mul ≫ Sigma.ι (fun k : J => (G k).X) j ≫ ηX ≫ q.hom.hom := by
            simp [injX]
      _ = ((Sigma.ι (fun k : J => (G k).X) j ≫ ηX) ⊗ₘ
            (Sigma.ι (fun k : J => (G k).X) j ≫ ηX)) ≫ MonObj.mul ≫ q.hom.hom := hj
      _ = ((Sigma.ι (fun k : J => (G k).X) j ≫ ηX) ⊗ₘ
            (Sigma.ι (fun k : J => (G k).X) j ≫ ηX)) ≫
            (q.hom.hom ⊗ₘ q.hom.hom) ≫ MonObj.mul := by
            rw [IsMonHom.mul_hom]
      _ = (injX j ⊗ₘ injX j) ≫ MonObj.mul := by
            rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
            simp [injX]
  let inj : ∀ j : J, G j ⟶ Q := fun j =>
    Grp.homMk'' (injX j) (one_hom_of_mul_hom (injX j) (hinj_mul j)) (hinj_mul j)
  let c : Cocone D :=
    { pt := Q
      ι :=
        { app := fun (j : Discrete J) => inj j.as
          naturality := fun (j : Discrete J) (k : Discrete J) f => by
            cases j with | mk j =>
            cases k with | mk k =>
            have hjk : j = k := Discrete.eq_of_hom f
            subst hjk
            have hf : f = 𝟙 (Discrete.mk j) := Subsingleton.elim _ _
            subst hf
            simp } }
  have hφ_cond_of : ∀ s : Cocone D,
      f₁ ≫ (adj.homEquiv X s.pt).symm (Limits.Sigma.desc fun j : J => (s.ι.app ⟨j⟩).hom.hom) =
      f₂ ≫ (adj.homEquiv X s.pt).symm (Limits.Sigma.desc fun j : J => (s.ι.app ⟨j⟩).hom.hom) := by
    intro s
    let u : X ⟶ s.pt.X := Limits.Sigma.desc fun j : J => (s.ι.app ⟨j⟩).hom.hom
    let φ : F.obj X ⟶ s.pt := (adj.homEquiv X s.pt).symm u
    apply (adj.homEquiv Y s.pt).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    have h1 : (adj.homEquiv Y (F.obj X)) f₁ = α₁ :=
      (adj.homEquiv Y (F.obj X)).apply_symm_apply α₁
    have h2 : (adj.homEquiv Y (F.obj X)) f₂ = α₂ :=
      (adj.homEquiv Y (F.obj X)).apply_symm_apply α₂
    rw [h1, h2]
    change α₁ ≫ φ.hom.hom = α₂ ≫ φ.hom.hom
    have hφ_u : ηX ≫ φ.hom.hom = u := by
      have h3 : adj.homEquiv X s.pt φ = u := (adj.homEquiv X s.pt).apply_symm_apply u
      rw [Adjunction.homEquiv_unit] at h3
      exact h3
    refine Sigma.hom_ext _ _ fun j => ?_
    simp only [α₁, α₂, ← Category.assoc, Sigma.ι_desc]
    simp only [Category.assoc]
    calc MonObj.mul ≫ Sigma.ι (fun k : J => (G k).X) j ≫ ηX ≫ φ.hom.hom
        = MonObj.mul ≫ Sigma.ι (fun k : J => (G k).X) j ≫ u := by rw [hφ_u]
      _ = MonObj.mul ≫ (s.ι.app ⟨j⟩).hom.hom := by simp [u]
      _ = ((s.ι.app ⟨j⟩).hom.hom ⊗ₘ (s.ι.app ⟨j⟩).hom.hom) ≫ MonObj.mul :=
            IsMonHom.mul_hom (s.ι.app ⟨j⟩).hom.hom
      _ = ((Sigma.ι (fun k : J => (G k).X) j ≫ u) ⊗ₘ
            (Sigma.ι (fun k : J => (G k).X) j ≫ u)) ≫ MonObj.mul := by simp [u]
      _ = (((Sigma.ι (fun k : J => (G k).X) j ≫ ηX) ⊗ₘ
            (Sigma.ι (fun k : J => (G k).X) j ≫ ηX)) ≫
            (φ.hom.hom ⊗ₘ φ.hom.hom)) ≫ MonObj.mul := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom]
            simp only [Category.assoc, hφ_u]
      _ = ((Sigma.ι (fun k : J => (G k).X) j ≫ ηX) ⊗ₘ
            (Sigma.ι (fun k : J => (G k).X) j ≫ ηX)) ≫ MonObj.mul ≫ φ.hom.hom := by
            rw [Category.assoc, ← IsMonHom.mul_hom]
  have hc : IsColimit c :=
    { desc := fun s =>
        coequalizer.desc
          ((adj.homEquiv X s.pt).symm (Limits.Sigma.desc fun j : J => (s.ι.app ⟨j⟩).hom.hom))
          (hφ_cond_of s)
      fac := fun s j => by
        cases j with | mk j =>
        ext
        let u : X ⟶ s.pt.X := Limits.Sigma.desc fun k : J => (s.ι.app ⟨k⟩).hom.hom
        have hq_desc : q.hom.hom ≫
            (coequalizer.desc ((adj.homEquiv X s.pt).symm u) (hφ_cond_of s)).hom.hom =
            ((adj.homEquiv X s.pt).symm u).hom.hom :=
          congrArg (fun k : F.obj X ⟶ s.pt => k.hom.hom)
            (coequalizer.π_desc ((adj.homEquiv X s.pt).symm u) (hφ_cond_of s))
        have hφ_u : ηX ≫ ((adj.homEquiv X s.pt).symm u).hom.hom = u := by
          have h1 := (adj.homEquiv X s.pt).apply_symm_apply u
          rw [Adjunction.homEquiv_unit] at h1
          exact h1
        change (Sigma.ι (fun k : J => (G k).X) j ≫ ηX ≫ q.hom.hom) ≫ _ =
          (s.ι.app ⟨j⟩).hom.hom
        erw [Category.assoc, Category.assoc, hq_desc, hφ_u]
        simp [u]
      uniq := fun s m hm => by
        refine coequalizer.hom_ext ?_
        apply (adj.homEquiv X s.pt).injective
        let u : X ⟶ s.pt.X := Limits.Sigma.desc fun j : J => (s.ι.app ⟨j⟩).hom.hom
        rw [coequalizer.π_desc]
        change adj.homEquiv X s.pt (q ≫ m) = adj.homEquiv X s.pt ((adj.homEquiv X s.pt).symm u)
        rw [(adj.homEquiv X s.pt).apply_symm_apply u]
        refine Sigma.hom_ext _ _ fun j => ?_
        dsimp only [u]
        erw [Sigma.ι_desc]
        have hmj := congrArg (fun k : G j ⟶ s.pt => k.hom.hom) (hm ⟨j⟩)
        have h1 : adj.homEquiv X s.pt (q ≫ m) = ηX ≫ q.hom.hom ≫ m.hom.hom := by
          rw [Adjunction.homEquiv_unit]
          exact rfl
        rw [h1]
        change Sigma.ι (fun k : J => (G k).X) j ≫ ηX ≫ q.hom.hom ≫ m.hom.hom =
          (s.ι.app ⟨j⟩).hom.hom
        simpa [c, inj, injX, Category.assoc] using hmj }
  exact ⟨⟨c, hc⟩⟩

private lemma hasColimits_grp : HasColimits (Grp C) := by
  have _ : HasCoequalizers (Grp C) := hasCoequalizers_grp
  have _ : HasCoproducts.{0} (Grp C) := hasCoproducts_grp
  exact has_colimits_of_hasCoequalizers_and_coproducts

end CocompletenessOfGrp

end OMA.Mo356268C2

theorem OMA.solution : type_of% @OMA.S_mo_356268_c2.main :=
  ⟨OMA.Mo356268C2.part1,
   fun C _ _ _ _ _ =>
     ⟨⟨fun _ _ => inferInstance⟩,
      OMA.Mo356268C2.hasColimits_grp,
      OMA.Mo356268C2.hasZeroObject_grp C,
      OMA.Mo356268C2.isRightAdjoint_grpForget⟩,
   ⟨fun C _ _ _ => OMA.Mo356268C2.cartesianClosed_grp_iff C,
    OMA.Mo356268C2.not_closed_grp_type,
    OMA.Mo356268C2.nontrivial_ccc_with_closed_grp⟩⟩

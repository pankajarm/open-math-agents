import OMAStatements.S_mo_388698
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.W288.cfst.{u} {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    OMA.S_mo_388698.component π g ≫ pullback.fst π (OMA.S_mo_388698.structureMap S G) = 𝟙 X := by
  unfold OMA.S_mo_388698.component
  exact pullback.lift_fst _ _ _

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.W288.csnd.{u} {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    OMA.S_mo_388698.component π g ≫ pullback.snd π (OMA.S_mo_388698.structureMap S G) =
      π ≫ Sigma.ι (fun _ : G => S) g := by
  unfold OMA.S_mo_388698.component
  exact pullback.lift_snd _ _ _

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.W288.sq.{u} {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    IsPullback (OMA.S_mo_388698.component π g) π (pullback.snd π (OMA.S_mo_388698.structureMap S G))
      (Sigma.ι (fun _ : G => S) g) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst π (OMA.S_mo_388698.structureMap S G))
    (h₂₂ := OMA.S_mo_388698.structureMap S G) (v₁₃ := π) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have e1 : OMA.S_mo_388698.component π g ≫ pullback.fst π (OMA.S_mo_388698.structureMap S G)
        = 𝟙 X := OMA.W288.cfst π g
    have e2 : Sigma.ι (fun _ : G => S) g ≫ OMA.S_mo_388698.structureMap S G = 𝟙 S := by
      simp [OMA.S_mo_388698.structureMap]
    rw [e1, e2]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · exact OMA.W288.csnd π g

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
noncomputable def OMA.W288.hc.{u} {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G] :
    IsColimit (Cofan.mk (pullback π (OMA.S_mo_388698.structureMap S G))
      (fun g : G => OMA.S_mo_388698.component π g)) := by
  have hU := FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct (fun _ : G => S))
  refine Classical.choice (hU (Cofan.mk (pullback π (OMA.S_mo_388698.structureMap S G))
      (fun g : G => OMA.S_mo_388698.component π g)) (Discrete.natTrans (fun _ => π))
      (pullback.snd _ _) ?_ (NatTrans.Equifibered.of_discrete _) ?_)
  · ext ⟨g⟩
    simp [OMA.W288.csnd]
  · rintro ⟨g⟩
    exact OMA.W288.sq π g

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
noncomputable def OMA.W288.isoOf.{u} {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G]
    (a : OMA.S_mo_388698.SchemeAction π G) (g : G) : Aut (Over.mk π) where
  hom := Over.homMk (OMA.S_mo_388698.component π g ≫ a.1) (by
    simp only [Over.mk_hom, Category.assoc, a.2.1]
    rw [← Category.assoc, OMA.W288.cfst, Category.id_comp])
  inv := Over.homMk (OMA.S_mo_388698.component π g⁻¹ ≫ a.1) (by
    simp only [Over.mk_hom, Category.assoc, a.2.1]
    rw [← Category.assoc, OMA.W288.cfst, Category.id_comp])
  hom_inv_id := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.homMk_left, Over.id_left]
    rw [← a.2.2.2 g⁻¹ g, inv_mul_cancel, a.2.2.1]
    rfl
  inv_hom_id := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.homMk_left, Over.id_left]
    rw [← a.2.2.2 g g⁻¹, mul_inv_cancel, a.2.2.1]
    rfl

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.W288.aux.{u} : ∀ {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G] [Finite G],
    ∃ e : (G →* CategoryTheory.Aut (Over.mk π)) ≃ OMA.S_mo_388698.SchemeAction π G,
      ∀ ρ g, OMA.S_mo_388698.component π g ≫ (e ρ).val = (ρ g).hom.left := by
  intro S X π G _ _
  let hc := OMA.W288.hc π G
  let D : (G → (X ⟶ X)) → (pullback π (OMA.S_mo_388698.structureMap S G) ⟶ X) :=
    fun f => Cofan.IsColimit.desc hc f
  have hD : ∀ f g, OMA.S_mo_388698.component π g ≫ D f = f g := by
    intro f g
    have := Cofan.IsColimit.fac hc f g
    simpa using this
  have hext : ∀ {Y : Scheme.{u}} (a b : pullback π (OMA.S_mo_388698.structureMap S G) ⟶ Y),
      (∀ g, OMA.S_mo_388698.component π g ≫ a = OMA.S_mo_388698.component π g ≫ b) → a = b := by
    intro Y a b h
    exact Cofan.IsColimit.hom_ext hc a b (by simpa using h)
  let toF : (G →* Aut (Over.mk π)) → OMA.S_mo_388698.SchemeAction π G := fun ρ =>
    ⟨D (fun g => (ρ g).hom.left), by
      refine ⟨?_, ?_, ?_⟩
      · apply hext
        intro g
        rw [← Category.assoc, hD, ← Category.assoc, OMA.W288.cfst, Category.id_comp]
        simpa using Over.w (ρ g).hom
      · rw [hD, map_one]
        rfl
      · intro g h
        rw [hD, hD, hD, map_mul, Aut.Aut_mul_def]
        rfl⟩
  let invF : OMA.S_mo_388698.SchemeAction π G → (G →* Aut (Over.mk π)) := fun a =>
    { toFun := OMA.W288.isoOf π G a
      map_one' := by
        apply Iso.ext
        apply Over.OverMorphism.ext
        simp only [OMA.W288.isoOf, Over.homMk_left]
        rw [a.2.2.1]
        rfl
      map_mul' := by
        intro g h
        apply Iso.ext
        apply Over.OverMorphism.ext
        rw [Aut.Aut_mul_def]
        simp only [OMA.W288.isoOf, Over.homMk_left, Iso.trans_hom, Over.comp_left]
        rw [a.2.2.2 g h] }
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro ρ
    apply MonoidHom.ext
    intro g
    apply Iso.ext
    apply Over.OverMorphism.ext
    show OMA.S_mo_388698.component π g ≫ D _ = _
    rw [hD]
  · intro a
    apply Subtype.ext
    apply hext
    intro g
    rw [hD]
    rfl
  · intro ρ g
    exact hD _ g

theorem OMA.solution : type_of% @OMA.S_mo_388698.main := OMA.W288.aux


import OMAStatements.S_mo_477612
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w5C

open CategoryTheory OMA.S_mo_477612

universe u1 u2 u3 u4 v1 v2 v3 v4

noncomputable def adjOne {DX : Type u1} {DqcX : Type u2} {DY : Type u3} {DqcY : Type u4}
    [Category.{v1} DX] [Category.{v2} DqcX] [Category.{v3} DY] [Category.{v4} DqcY]
    (iX : DqcX ⥤ DX) (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY)
    [iX.Full] [iX.Faithful] (adjY : iY ⊣ QY)
    (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (adj : Lstar ⊣ Rpush)
    (Lqc : DqcY ⥤ DqcX) (commL : iY ⋙ Lstar ≅ Lqc ⋙ iX) :
    Lqc ⊣ iX ⋙ Rpush ⋙ QY :=
  let adj2 : Lqc ⋙ iX ⊣ Rpush ⋙ QY := (adjY.comp adj).ofNatIsoLeft commL
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        (Functor.FullyFaithful.ofFullyFaithful iX).homEquiv.trans (adj2.homEquiv A (iX.obj B))
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        apply iX.map_injective
        simp [Adjunction.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := by
        intro A B B' f g
        simp [Adjunction.homEquiv_naturality_right] }

theorem part1 :
    (∀ {DX DqcX DY DqcY : Type*}
        [Category DX] [Category DqcX] [Category DY] [Category DqcY]
        (iX : DqcX ⥤ DX) (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY)
        [iX.Full] [iX.Faithful] (_ : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (_ : Lstar ⊣ Rpush)
        (Lqc : DqcY ⥤ DqcX) (_ : iY ⋙ Lstar ≅ Lqc ⋙ iX),
        Nonempty (Lqc ⊣ iX ⋙ Rpush ⋙ QY)) :=
  fun iX iY QY _ _ adjY Lstar Rpush adj Lqc commL =>
    ⟨adjOne iX iY QY adjY Lstar Rpush adj Lqc commL⟩


theorem part2 :
    (∀ {DX DqcX DY DqcY : Type*}
        [Category DX] [Category DqcX] [Category DY] [Category DqcY]
        (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) [iX.Full] [iX.Faithful] (adjX : iX ⊣ QX)
        (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY)
        (Lqc : DqcY ⥤ DqcX) (commL : iY ⋙ Lstar ≅ Lqc ⋙ iX)
        (θ : Lstar ⋙ QX ⟶ QY ⋙ Lqc),
        (∀ M : DY,
          iX.map (θ.app M) ≫ commL.inv.app (QY.obj M) ≫ Lstar.map (adjY.counit.app M) =
            adjX.counit.app (Lstar.obj M)) →
        ∀ F : DqcX,
          iX.essImage (Lstar.obj (Rpush.obj (iX.obj F))) →
          IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F))))) := by
  intro DX DqcX DY DqcY _ _ _ _ iX QX _ _ adjX iY QY _ _ adjY Lstar Rpush Lqc commL θ hθ F hF
  set N := Rpush.obj (iX.obj F)
  set M' := iY.obj (QY.obj N)
  have h0 : IsIso (adjX.counit.app (Lstar.obj N)) := adjX.isIso_counit_app_iff_mem_essImage.2 hF
  have h1 : IsIso (adjX.counit.app (Lstar.obj M')) :=
    adjX.isIso_counit_app_iff_mem_essImage.2 ⟨Lqc.obj (QY.obj N), ⟨(commL.app (QY.obj N)).symm⟩⟩
  set g := adjY.counit.app N
  have e1 : Lstar.map g ≫ inv (adjX.counit.app (Lstar.obj N)) =
      inv (adjX.counit.app (Lstar.obj M')) ≫ iX.map (QX.map (Lstar.map g)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (adjX.counit_naturality (Lstar.map g)).symm
  have e2 : iX.map (QX.map (Lstar.map g)) ≫ iX.map (θ.app N) ≫ commL.inv.app (QY.obj N) =
      iX.map (θ.app M') ≫ commL.inv.app (QY.obj M') ≫ Lstar.map (iY.map (QY.map g)) := by
    have n1 : QX.map (Lstar.map g) ≫ θ.app N = θ.app M' ≫ Lqc.map (QY.map g) := θ.naturality g
    have n2 : iX.map (Lqc.map (QY.map g)) ≫ commL.inv.app (QY.obj N) =
        commL.inv.app (QY.obj M') ≫ Lstar.map (iY.map (QY.map g)) :=
      commL.inv.naturality (QY.map g)
    rw [← Category.assoc, ← iX.map_comp, n1, iX.map_comp, Category.assoc, n2]
  have e3 : iY.map (QY.map g) = adjY.counit.app M' := by
    have t1 : iY.map (adjY.unit.app (QY.obj N)) ≫ iY.map (QY.map g) = 𝟙 _ := by
      rw [← iY.map_comp, adjY.right_triangle_components]
      exact iY.map_id _
    have t2 := adjY.left_triangle_components (QY.obj N)
    rw [IsIso.eq_inv_of_hom_inv_id t1, IsIso.eq_inv_of_hom_inv_id t2]
  refine ⟨⟨inv (adjX.counit.app (Lstar.obj N)) ≫ iX.map (θ.app N) ≫ commL.inv.app (QY.obj N),
    ?_, ?_⟩⟩
  · rw [← Category.assoc, e1, Category.assoc, e2, e3, hθ M', IsIso.inv_hom_id]
  · simp only [Category.assoc]
    rw [hθ N, IsIso.inv_hom_id]

theorem part3 :
    (∀ {DX DqcX DY DqcY : Type*}
        [Category DX] [Category DqcX] [Category DY] [Category DqcY]
        (iX : DqcX ⥤ DX)
        (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY)
        (F : DqcX),
        iY.essImage (Rpush.obj (iX.obj F)) →
        IsIso (adjY.counit.app (Rpush.obj (iX.obj F))) ∧
          IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F))))) := by
  intro DX DqcX DY DqcY _ _ _ _ iX iY QY _ _ adjY Lstar Rpush F h
  have := adjY.isIso_counit_app_iff_mem_essImage.2 h
  exact ⟨inferInstance, inferInstance⟩

theorem pb_uniq {C : Type*} [Category C] {P A B Z : C} {top : P ⟶ A} {left : P ⟶ B}
    {right : A ⟶ Z} {bot : B ⟶ Z} (h : IsPullbackSquare top left right bot) {W : C}
    (w1 w2 : W ⟶ P) (h1 : w1 ≫ top = w2 ≫ top) (h2 : w1 ≫ left = w2 ≫ left) : w1 = w2 := by
  obtain ⟨w, -, hw⟩ := h.2 (w1 ≫ top) (w1 ≫ left) (by rw [Category.assoc, h.1, Category.assoc])
  exact (hw w1 ⟨rfl, rfl⟩).trans (hw w2 ⟨h1.symm, h2.symm⟩).symm

theorem part5 :
    (∀ {C : Type*} [Category C]
        {X Y S XXS YYS XXY : C}
        (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⟶ Y)
        (πX₁ πX₂ : XXS ⟶ X) (πY₁ πY₂ : YYS ⟶ Y) (ρ₁ ρ₂ : XXY ⟶ X)
        (fxf : XXS ⟶ YYS) (ι : XXY ⟶ XXS) (q : XXY ⟶ Y)
        (ΔXS : X ⟶ XXS) (ΔYS : Y ⟶ YYS) (ΔXY : X ⟶ XXY)
        (qc qs : MorphismProperty C),
        IsPullbackSquare πX₁ πX₂ pX pX →
        IsPullbackSquare πY₁ πY₂ pY pY →
        IsPullbackSquare ρ₁ ρ₂ f f →
        fxf ≫ πY₁ = πX₁ ≫ f →
        fxf ≫ πY₂ = πX₂ ≫ f →
        ι ≫ πX₁ = ρ₁ →
        ι ≫ πX₂ = ρ₂ →
        q = ρ₁ ≫ f →
        ΔXS ≫ πX₁ = 𝟙 X →
        ΔXS ≫ πX₂ = 𝟙 X →
        ΔYS ≫ πY₁ = 𝟙 Y →
        ΔYS ≫ πY₂ = 𝟙 Y →
        ΔXY ≫ ρ₁ = 𝟙 X →
        ΔXY ≫ ρ₂ = 𝟙 X →
        (∀ {P A B Z : C} {top : P ⟶ A} {left : P ⟶ B} {right : A ⟶ Z} {bot : B ⟶ Z},
          IsPullbackSquare top left right bot → qs right → qs left) →
        (∀ {A B D : C} (u : A ⟶ B) (v : B ⟶ D), qc (u ≫ v) → qs v → qc u) →
        qs ΔYS → qc ΔXS → qs ΔXY →
        IsPullbackSquare q ι ΔYS fxf ∧ ΔXY ≫ ι = ΔXS ∧ qc ΔXY ∧ qs ΔXY) := by
  intro C _ X Y S XXS YYS XXY pX pY f πX₁ πX₂ πY₁ πY₂ ρ₁ ρ₂ fxf ι q ΔXS ΔYS ΔXY qc qs
    P1 P2 P3 hf1 hf2 hi1 hi2 hq hX1 hX2 hY1 hY2 hXY1 hXY2 stab canc hsY hcX hsXY
  have hρ : ρ₁ ≫ f = ρ₂ ≫ f := P3.1
  have sq : IsPullbackSquare q ι ΔYS fxf := by
    refine ⟨?_, ?_⟩
    · apply pb_uniq P2
      · rw [Category.assoc, hY1, Category.comp_id, Category.assoc, hf1, ← Category.assoc, hi1, hq]
      · rw [Category.assoc, hY2, Category.comp_id, Category.assoc, hf2, ← Category.assoc, hi2, hq,
          hρ]
    · intro W u v huv
      have k1 : v ≫ πX₁ ≫ f = u := by
        rw [← hf1, ← Category.assoc, ← huv, Category.assoc, hY1, Category.comp_id]
      have k2 : v ≫ πX₂ ≫ f = u := by
        rw [← hf2, ← Category.assoc, ← huv, Category.assoc, hY2, Category.comp_id]
      obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := P3.2 (v ≫ πX₁) (v ≫ πX₂)
        (by rw [Category.assoc, Category.assoc, k1, k2])
      have wi : w ≫ ι = v := by
        apply pb_uniq P1
        · rw [Category.assoc, hi1, hw1]
        · rw [Category.assoc, hi2, hw2]
      refine ⟨w, ⟨?_, wi⟩, fun w' ⟨h1, h2⟩ => ?_⟩
      · rw [hq, ← Category.assoc, hw1, Category.assoc, k1]
      · apply pb_uniq P3
        · rw [hw1, ← hi1, ← Category.assoc, h2]
        · rw [hw2, ← hi2, ← Category.assoc, h2]
  have hd : ΔXY ≫ ι = ΔXS := by
    apply pb_uniq P1
    · rw [Category.assoc, hi1, hXY1, hX1]
    · rw [Category.assoc, hi2, hXY2, hX2]
  exact ⟨sq, hd, canc ΔXY ι (by rw [hd]; exact hcX) (stab sq hsY), hsXY⟩


/-- Walking arrow `0 ⟶ 1` (as `false ⟶ true`). -/
def Arr : Type 1 := ULift.{1} Bool

/-- A single object. -/
def Pt : Type 1 := ULift.{1} Unit

instance arrCat : Category.{0} Arr where
  Hom a b := PLift (a.down ≤ b.down)
  id a := ⟨le_refl a.down⟩
  comp f g := ⟨le_trans f.down g.down⟩

instance ptCat : Category.{0} Pt where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

theorem arr_hom_ext {a b : Arr} (f g : a ⟶ b) : f = g := by
  change PLift _ at f g
  cases f; cases g; rfl

theorem pt_hom_ext {a b : Pt} (f g : a ⟶ b) : f = g := rfl

def a0 : Arr := ULift.up false
def a1 : Arr := ULift.up true

def iYc : Pt ⥤ Arr where
  obj _ := a0
  map _ := 𝟙 a0

def QYc : Arr ⥤ Pt where
  obj _ := ULift.up ()
  map _ := PUnit.unit

def adjYc : iYc ⊣ QYc :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => PUnit.unit }
      counit := { app := fun b => (⟨Bool.false_le b.down⟩ : a0 ⟶ b)
                  naturality := fun _ _ _ => arr_hom_ext _ _ }
      left_triangle := by ext; exact arr_hom_ext _ _
      right_triangle := by ext; exact pt_hom_ext _ _ }

instance iYc_full : iYc.Full := ⟨fun _ => ⟨PUnit.unit, arr_hom_ext _ _⟩⟩
instance iYc_faithful : iYc.Faithful := ⟨fun _ => pt_hom_ext _ _⟩

theorem part4 :
    (∃ (DX DqcX DY DqcY : Type 1)
        (_ : Category.{0} DX) (_ : Category.{0} DqcX)
        (_ : Category.{0} DY) (_ : Category.{0} DqcY)
        (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) (_ : iX.Full) (_ : iX.Faithful) (_ : iX ⊣ QX)
        (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) (_ : iY.Full) (_ : iY.Faithful) (adjY : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (_ : Lstar ⊣ Rpush)
        (Lqc : DqcY ⥤ DqcX) (_ : iY ⋙ Lstar ≅ Lqc ⋙ iX)
        (F : DqcX),
        iX.essImage (Lstar.obj (Rpush.obj (iX.obj F))) ∧
          ¬ IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F))))) := by
  refine ⟨Arr, Arr, Arr, Pt, arrCat, arrCat, arrCat, ptCat, 𝟭 Arr, 𝟭 Arr, inferInstance,
    inferInstance, Adjunction.id, iYc, QYc, iYc_full, iYc_faithful, adjYc, 𝟭 Arr, 𝟭 Arr,
    Adjunction.id, iYc, Iso.refl _, a1, Functor.obj_mem_essImage _ a1, ?_⟩
  intro h
  have := (show PLift (true ≤ false) from @inv _ _ _ _ _ h).down
  exact absurd this (by decide)

end OMA.X224w5C

theorem OMA.solution : type_of% @OMA.S_mo_477612.main :=
  ⟨OMA.X224w5C.part1, OMA.X224w5C.part2, OMA.X224w5C.part3, OMA.X224w5C.part4,
    OMA.X224w5C.part5⟩

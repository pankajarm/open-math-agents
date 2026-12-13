import OMAStatements.S_mo_358630
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

namespace OMA.X213w7_358630
open OMA.S_mo_358630

variable {G X : Type} [Group G] [MulAction G X]

def hm (g : G) (x : X) : (ActionGpd.mk x : ActionGpd G X) ⟶ ActionGpd.mk (g • x) := ⟨g, rfl⟩

theorem hom_ext' {a b : ActionGpd G X} (f g : a ⟶ b) (h : f.1 = g.1) : f = g := Subtype.ext h

theorem comp_val {a b c : ActionGpd G X} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = g.1 * f.1 := rfl

theorem eqToHom_val {a b : ActionGpd G X} (h : a = b) : (eqToHom h).1 = (1 : G) := by
  subst h; rfl

theorem id_val (a : ActionGpd G X) : (𝟙 a : a ⟶ a).1 = (1 : G) := rfl

def toData (D : Type) [Category D] (F : ActionGpd G X ⥤ D) : EquivData G X D where
  obj x := F.obj ⟨x⟩
  act g x := F.map (hm g x)
  act_one x := by
    have h : (ActionGpd.mk x : ActionGpd G X) = ActionGpd.mk ((1 : G) • x) := by rw [one_smul]
    have : hm (1 : G) x = eqToHom h := hom_ext' _ _ (by rw [eqToHom_val]; rfl)
    rw [this, eqToHom_map]
  act_mul g₂ g₁ x := by
    have h : (ActionGpd.mk (g₂ • g₁ • x) : ActionGpd G X) = ActionGpd.mk ((g₂ * g₁) • x) := by
      rw [mul_smul]
    have : hm (g₂ * g₁) x = hm g₁ x ≫ hm g₂ (g₁ • x) ≫ eqToHom h :=
      hom_ext' _ _ (by rw [comp_val, comp_val, eqToHom_val]; simp [hm])
    rw [this, F.map_comp, F.map_comp, eqToHom_map]

def ofData (D : Type) [Category D] (E : EquivData G X D) : ActionGpd G X ⥤ D where
  obj a := E.obj a.val
  map {a b} f := E.act f.1 a.val ≫ eqToHom (congrArg E.obj f.2)
  map_id a := by
    show E.act 1 a.val ≫ _ = _
    rw [E.act_one, eqToHom_trans, eqToHom_refl]
  map_comp {a b c} f₁ f₂ := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    obtain ⟨g₁, h₁⟩ := f₁
    obtain ⟨g₂, h₂⟩ := f₂
    dsimp only at h₁ h₂
    subst h₁ h₂
    show E.act (g₂ * g₁) a ≫ _ = (E.act g₁ a ≫ _) ≫ (E.act g₂ (g₁ • a) ≫ _)
    rw [E.act_mul]
    simp

def equivData (D : Type) [Category D] : (ActionGpd G X ⥤ D) ≃ EquivData G X D where
  toFun := toData D
  invFun := ofData D
  left_inv F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨g, h⟩ := f
    dsimp only at h
    subst h
    show F.map (hm g a) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (hm g a) ≫ 𝟙 _
    simp
  right_inv E := by
    obtain ⟨obj, act, h1, h2⟩ := E
    show EquivData.mk _ _ _ _ = _
    congr
    funext g x
    exact Category.comp_id _

theorem part1 : ∀ (G X D : Type) [Group G] [MulAction G X] [Category D],
      Nonempty ((ActionGpd G X ⥤ D) ≃ EquivData G X D) :=
  fun _ _ D _ _ _ => ⟨equivData D⟩

theorem part2 : ∀ (G X : Type) [Group G] [MulAction G X],
      (quotFunctor G X).IsEquivalence ↔ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  intro G X _ _
  constructor
  · intro hE g x hg
    have hf := hE.faithful
    let f₁ : (ActionGpd.mk x : ActionGpd G X) ⟶ ActionGpd.mk x := ⟨g, hg⟩
    have : f₁ = 𝟙 _ := (quotFunctor G X).map_injective (Subsingleton.elim _ _)
    exact congrArg Subtype.val this
  · intro hfree
    refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · refine ⟨fun {a b} f₁ f₂ _ => ?_⟩
      obtain ⟨g₁, h₁⟩ := f₁
      obtain ⟨g₂, h₂⟩ := f₂
      apply Subtype.ext
      show g₁ = g₂
      have : (g₂⁻¹ * g₁) • a.val = a.val := by
        rw [mul_smul, h₁, ← h₂, inv_smul_smul]
      have := hfree _ _ this
      rw [inv_mul_eq_one] at this
      exact this.symm
    · refine ⟨fun {a b} f => ?_⟩
      have hq : (Quotient.mk (MulAction.orbitRel G X) a.val) =
          Quotient.mk (MulAction.orbitRel G X) b.val := Discrete.eq_of_hom f
      obtain ⟨g, hg⟩ := Quotient.exact hq
      refine ⟨⟨g⁻¹, ?_⟩, Subsingleton.elim _ _⟩
      rw [← hg, inv_smul_smul]
    · refine ⟨fun Y => ?_⟩
      obtain ⟨q⟩ := Y
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩

end OMA.X213w7_358630

theorem OMA.solution : type_of% @OMA.S_mo_358630.main :=
  ⟨OMA.X213w7_358630.part1, OMA.X213w7_358630.part2⟩

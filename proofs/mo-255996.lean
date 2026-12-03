import OMAStatements.S_mo_255996
import Mathlib

namespace OMA.W255996
open CategoryTheory MonoidalCategory

theorem part1 {C D : Type} [Category C] [Category D] [MonoidalCategory C] [SymmetricCategory C]
      (W : MorphismProperty C) [W.IsMultiplicative]
      (hW : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
        W f → W g → W (f ⊗ₘ g))
      (L : C ⥤ D) [L.IsLocalization W] :
      (L.prod L).IsLocalization (W.prod W) ∧
        (∃ M : MonoidalCategory D,
          letI : MonoidalCategory D := M
          ∃ _ : L.Monoidal, ∃ _ : SymmetricCategory D, Nonempty L.Braided) := by
  have : W.IsMonoidal := MorphismProperty.IsMonoidal.mk' W hW
  refine ⟨inferInstance, ?_⟩
  let ε : L.obj (𝟙_ C) ≅ L.obj (𝟙_ C) := Iso.refl _
  exact ⟨(inferInstance : MonoidalCategory (LocalizedMonoidal L W ε)),
    (inferInstance : (Localization.Monoidal.toMonoidalCategory L W ε).Monoidal),
    (inferInstance : SymmetricCategory (LocalizedMonoidal L W ε)),
    ⟨(inferInstance : (Localization.Monoidal.toMonoidalCategory L W ε).Braided)⟩⟩

def CC : Type := Bool × Bool

noncomputable instance : SemilatticeInf CC := inferInstanceAs (SemilatticeInf (Bool × Bool))
noncomputable instance : OrderTop CC := inferInstanceAs (OrderTop (Bool × Bool))

def mk (a b : Bool) : CC := (a, b)

def gg (p : CC) : Bool := (show Bool × Bool from p).1 || (show Bool × Bool from p).2

lemma gg_mono : Monotone gg := by
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2⟩
  revert h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma le1 : mk false true ≤ mk true true := ⟨by decide, by decide⟩

end OMA.W255996

open CategoryTheory MonoidalCategory OMA.W255996 in
theorem OMA.solution : type_of% @OMA.S_mo_255996.main := by
  refine ⟨fun W _ hW L _ => part1 W hW L, ?_⟩
  let cat : Category.{0} CC := Preorder.smallCategory CC
  let CM : CartesianMonoidalCategory CC := SemilatticeInf.cartesianMonoidalCategory CC
  let BC : BraidedCategory CC := SemilatticeInf.braidedCategory CC
  let WW : MorphismProperty CC := fun X Y _ => X = mk false true ∧ Y = mk true true
  refine ⟨CC, cat, CM.toMonoidalCategory, inferInstance, WW, ?_, ?_⟩
  · intro X₁ X₂ Y₁ Y₂ f g hf hg
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨rfl, rfl⟩
  · refine ⟨mk false true, mk true true, mk true false, homOfLE le1, ⟨rfl, rfl⟩, ?_⟩
    intro hiso
    let F : CC ⥤ Bool := gg_mono.functor
    have hF : WW.IsInvertedBy F := by
      rintro X Y f ⟨rfl, rfl⟩
      exact ⟨⟨homOfLE (by decide), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have h1 : IsIso ((Localization.lift F hF WW.Q).map (WW.Q.map
        (homOfLE le1 ▷ mk true false))) := inferInstance
    rw [← Functor.comp_map, NatIso.isIso_map_iff (Localization.fac F hF WW.Q)] at h1
    have := leOfHom (inv (F.map (homOfLE le1 ▷ mk true false)))
    revert this
    decide


import OMAStatements.S_mo_471923_c2
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs

open CategoryTheory OMA.S_mo_471923_c2

private theorem criteria {C D : Type} [SmallGroupoid C] [SmallGroupoid D] (F : C ⥤ D) :
    pathFaithful F ↔ F.EssSurj := by
  classical
  constructor
  · intro h
    let B := Multiplicative ℤ
    let u : B := Multiplicative.ofAdd (1 : ℤ)
    have hu : u ≠ 1 := by change (1 : ℤ) ≠ 0; decide
    let P : D ⥤ SingleObj B := (Functor.const D).obj (SingleObj.star B)
    let a : D → B := fun Y => if F.essImage Y then 1 else u
    have ha : ∀ (Y Z : D), (Y ⟶ Z) → a Z = a Y := by
      intro Y Z f
      have hi : F.essImage Z ↔ F.essImage Y := by
        constructor
        · rintro ⟨X,⟨e⟩⟩
          exact ⟨X,⟨e ≪≫ (asIso f).symm⟩⟩
        · rintro ⟨X,⟨e⟩⟩
          exact ⟨X,⟨e ≪≫ asIso f⟩⟩
      simp [a, hi]
    let α : P ⟶ P :=
      { app := fun Y => a Y
        naturality := by
          intro Y Z f
          change a Z * 1 = 1 * a Y
          rw [one_mul, mul_one, ha Y Z f] }
    have ht : α = 𝟙 P := by
      apply h (SingleObj B) P P
      ext X
      change a (F.obj X) = 1
      exact if_pos (show F.essImage (F.obj X) from ⟨X,⟨Iso.refl _⟩⟩)
    constructor
    intro Y
    by_contra hy
    have he : a Y = 1 := NatTrans.congr_app ht Y
    exact hu ((if_neg hy).symm.trans he)
  · intro hs E _ P Q α β h
    ext Y
    obtain ⟨X,⟨e⟩⟩ := hs.mem_essImage Y
    have hx : α.app (F.obj X) = β.app (F.obj X) := NatTrans.congr_app h X
    apply (cancel_epi (P.map e.hom)).mp
    rw [α.naturality, β.naturality, hx]

theorem OMA.solution : type_of% @OMA.S_mo_471923_c2.main := by
  refine ⟨fun _ _ _ _ F => criteria F, ?_⟩
  intro G _ _
  let F := SingleObj.mapHom G G (1 : G →* G)
  have hs : F.EssSurj := ⟨fun Y => ⟨Y,⟨Iso.refl Y⟩⟩⟩
  refine ⟨hs, (criteria F).mpr hs, ?_⟩
  intro h
  let P := 𝟭 (SingleObj G)
  let α : F ⋙ P ⟶ F ⋙ F :=
    { app := fun _ => (1 : G)
      naturality := by intro X Y f; rfl }
  obtain ⟨β,_⟩ := h (SingleObj G) P F α
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  let x := SingleObj.star G
  let b : G := β.app x
  have he : b * g = 1 * b := β.naturality (SingleObj.toEnd G g)
  rw [one_mul] at he
  exact hg (mul_left_cancel (he.trans (mul_one b).symm))

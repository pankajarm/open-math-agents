import OMAStatements.S_mo_306777
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.X306777

universe u

open OMA.S_mo_306777

lemma sec_proj {S : Scheme.{u}} (X : Over S) (n : ℕ) :
    sectionAt X n ≫ projection X = 𝟙 X := by
  ext
  exact AffineSpace.homOfVector_over _ _

lemma base_smooth (S : Scheme.{u}) : smoothProperty S (base S) := by
  show Smooth (𝟙 S)
  infer_instance

lemma part1 (S : Scheme.{u}) : (affineLineLocal S).isLocal (endpoint S 0) := by
  intro F hF
  have h : Function.Bijective (fun g : (restrictedYoneda S).obj (base S) ⟶ F =>
      (restrictedYoneda S).map (projection (base S)) ≫ g) := hF ⟨base S, base_smooth S⟩
  have key : ∀ g : (restrictedYoneda S).obj (base S) ⟶ F,
      endpoint S 0 ≫ (restrictedYoneda S).map (projection (base S)) ≫ g = g := by
    intro g
    rw [← Category.assoc, endpoint, ← Functor.map_comp, sec_proj, CategoryTheory.Functor.map_id,
      Category.id_comp]
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := h.2 a
    obtain ⟨b', rfl⟩ := h.2 b
    have hab' : endpoint S 0 ≫ (restrictedYoneda S).map (projection (base S)) ≫ a' =
        endpoint S 0 ≫ (restrictedYoneda S).map (projection (base S)) ≫ b' := hab
    rw [key, key] at hab'
    rw [hab']
  · intro g
    exact ⟨(restrictedYoneda S).map (projection (base S)) ≫ g, key g⟩

lemma hom_base_eq {S : Scheme.{u}} (Z : Presheaf S)
    (f g : Z ⟶ (restrictedYoneda S).obj (base S)) : f = g := by
  ext U z
  apply Over.OverMorphism.ext
  have h1 := Over.w (f.app U z)
  have h2 := Over.w (g.app U z)
  simp [base] at h1 h2
  exact h1.trans h2.symm

lemma hom_P_eq {S : Scheme.{u}} (Z : Presheaf S)
    (f g : Z ⟶ pullback (endpoint S 0) (endpoint S 1)) : f = g := by
  apply pullback.hom_ext <;> apply hom_base_eq

lemma no_point (S : Scheme.{u}) (hS : Nonempty S)
    (h : (restrictedYoneda S).obj (base S) ⟶ pullback (endpoint S 0) (endpoint S 1)) :
    False := by
  have hc := pullback.condition (f := endpoint S 0) (g := endpoint S 1)
  have h3 := congrArg (fun k => h ≫ k) hc
  have e1 : h ≫ pullback.fst _ _ = 𝟙 _ := hom_base_eq _ _ _
  have e2 : h ≫ pullback.snd _ _ = 𝟙 _ := hom_base_eq _ _ _
  have h4 : endpoint S 0 = endpoint S 1 := by
    rw [← Category.assoc, ← Category.assoc, e1, e2, Category.id_comp, Category.id_comp] at h3
    exact h3
  have h5 := congrArg (fun k => k.app (Opposite.op ⟨base S, base_smooth S⟩) (𝟙 (base S))) h4
  change 𝟙 (base S) ≫ sectionAt (base S) 0 = 𝟙 (base S) ≫ sectionAt (base S) 1 at h5
  rw [Category.id_comp, Category.id_comp] at h5
  have h6 := congrArg (fun k => k.left) h5
  change AffineSpace.homOfVector _ _ = AffineSpace.homOfVector _ _ at h6
  have h7 := congrArg (fun k => k.appTop (AffineSpace.coord (base S).left PUnit.unit)) h6
  simp only [AffineSpace.homOfVector_appTop_coord, Nat.cast_zero, Nat.cast_one] at h7
  have : Nonempty (⊤ : (base S).left.Opens) := ⟨⟨hS.some, trivial⟩⟩
  exact zero_ne_one h7

lemma part2 (S : Scheme.{u}) (hS : Nonempty S) :
    ¬ (affineLineLocal S).isLocal (pullback.snd (endpoint S 0) (endpoint S 1)) := by
  intro hloc
  have hP : affineLineLocal S (pullback (endpoint S 0) (endpoint S 1)) := by
    intro X
    dsimp only
    constructor
    · intro a b _
      exact hom_P_eq _ _ _
    · intro g
      exact ⟨(restrictedYoneda S).map (sectionAt _ 0) ≫ g, hom_P_eq _ _ _⟩
  obtain ⟨h, _⟩ := (hloc _ hP).2 (𝟙 _)
  exact no_point S hS h

theorem sol : ∀ (S : Scheme.{u}), Nonempty S →
    (affineLineLocal S).isLocal (endpoint S 0) ∧
      ¬ (affineLineLocal S).isLocal (pullback.snd (endpoint S 0) (endpoint S 1)) :=
  fun S hS => ⟨part1 S, part2 S hS⟩

end OMA.X306777

theorem OMA.solution : type_of% @OMA.S_mo_306777.main := OMA.X306777.sol

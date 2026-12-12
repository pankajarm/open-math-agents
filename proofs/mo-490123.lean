import OMAStatements.S_mo_490123
import Mathlib

-- Credit: @pankajarm
-- The sheaf gluing step follows Mathlib's MayerVietorisSquare.mk_of_isPullback (Joel Riou).

open CategoryTheory Limits Opposite

universe v u

namespace X180w8b

variable {C : Type u} [Category.{max u v} C] (J : GrothendieckTopology C)

lemma sheaf_pullback (s : Square C) [Mono s.f₂₄] [Mono s.f₃₄]
    (h₁ : s.IsPullback) (h₂ : Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄)
    (F : Sheaf J (Type (max u v))) : (s.op.map F.obj).IsPullback := by
  have mF : ∀ {W : C} (φ : W ⟶ s.X₁) {Z : C} (g : s.X₁ ⟶ Z),
      F.obj.map (φ ≫ g).op = F.obj.map g.op ≫ F.obj.map φ.op := fun φ _ g => by
    rw [op_comp, Functor.map_comp]
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _
    (fun t ↦ F.2.amalgamateOfArrows _ h₂
      (fun j ↦ WalkingPair.casesOn j t.fst t.snd)
      (fun W ↦ by
        rintro (_ | _) (_ | _) a b fac
        · obtain rfl : a = b := (cancel_mono s.f₂₄).1 fac
          rfl
        · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' h₁.isLimit _ _ fac
          exact (congrArg (fun k => t.fst ≫ k) (mF φ s.f₁₂)).trans
            ((congrArg (· ≫ F.obj.map φ.op) t.condition).trans
              (congrArg (fun k => t.snd ≫ k) (mF φ s.f₁₃)).symm)
        · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' h₁.isLimit _ _ fac.symm
          exact (congrArg (fun k => t.snd ≫ k) (mF φ s.f₁₃)).trans
            ((congrArg (· ≫ F.obj.map φ.op) t.condition.symm).trans
              (congrArg (fun k => t.fst ≫ k) (mF φ s.f₁₂)).symm)
        · obtain rfl : a = b := (cancel_mono s.f₃₄).1 fac
          rfl)) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun t m hm₁ hm₂ ↦ ?_)
  · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
  · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
  · apply F.2.hom_ext_ofArrows _ h₂
    rintro (_ | _)
    · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
      exact hm₁
    · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
      exact hm₂

variable [J.Subcanonical]

lemma pushout_iff (s : Square C) :
    (s.map J.yoneda).IsPushout ↔ ∀ F : Sheaf J (Type (max u v)), (s.op.map F.obj).IsPullback := by
  rw [Square.isPushout_iff_op_map_yoneda_isPullback]
  refine forall_congr' fun F => ?_
  refine Square.IsPullback.iff_of_equiv _ _
    (J.yonedaEquiv) (J.yonedaEquiv) (J.yonedaEquiv) (J.yonedaEquiv) ?_ ?_ ?_ ?_
  all_goals
    ext x
    exact (GrothendieckTopology.yonedaEquiv_naturality J x _).symm

lemma backward (s : Square C) [Mono s.f₂₄] [Mono s.f₃₄]
    (h₁ : s.IsPullback) (h₂ : Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄) :
    (s.map J.yoneda).IsPushout :=
  (pushout_iff J s).2 (sheaf_pullback J s h₁ h₂)

noncomputable def omega : Sheaf J (Type (max u v)) :=
  ⟨(Functor.closedSieves J).toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2 (classifier_isSheaf J)⟩

lemma forward (s : Square C) [Mono s.f₁₂] [Mono s.f₁₃]
    (H : (s.map J.yoneda).IsPushout) :
    Mono s.f₂₄ ∧ Mono s.f₃₄ ∧ s.IsPullback ∧
        Sieve.ofTwoArrows s.f₂₄ s.f₃₄ ∈ J s.X₄ := by
  have H' : IsPushout (J.yoneda.map s.f₁₂) (J.yoneda.map s.f₁₃)
      (J.yoneda.map s.f₂₄) (J.yoneda.map s.f₃₄) := H
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Adhesive.mono_of_isPushout_of_mono_right H'
    exact J.yoneda.mono_of_mono_map this
  · have := Adhesive.mono_of_isPushout_of_mono_left H'
    exact J.yoneda.mono_of_mono_map this
  · have := Adhesive.isPullback_of_isPushout_of_mono_left H'
    exact IsPullback.of_map J.yoneda s.fac this
  · set S := Sieve.ofTwoArrows s.f₂₄ s.f₃₄
    rw [← J.close_eq_top_iff_mem]
    let a : J.yoneda.obj s.X₄ ⟶ omega J :=
      J.yonedaEquiv.symm (⟨(⊤ : Sieve s.X₄),
        (J.isClosed_iff_close_eq_self ⊤).2 ((J.close_eq_top_iff_mem ⊤).2 (J.top_mem _))⟩ : (Functor.closedSieves J).obj (op s.X₄))
    let b : J.yoneda.obj s.X₄ ⟶ omega J :=
      J.yonedaEquiv.symm (⟨J.close S, J.close_isClosed S⟩ :
        (Functor.closedSieves J).obj (op s.X₄))
    have key : ∀ {Y : C} (g : Y ⟶ s.X₄), S g → J.yoneda.map g ≫ a = J.yoneda.map g ≫ b := by
      intro Y g hg
      apply J.yonedaEquiv.injective
      rw [← GrothendieckTopology.yonedaEquiv_naturality, ← GrothendieckTopology.yonedaEquiv_naturality]
      simp only [a, b]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      show Sieve.pullback g ⊤ = Sieve.pullback g (J.close S)
      rw [Sieve.pullback_top, ← J.pullback_close, Sieve.pullback_eq_top_of_mem S hg]
      exact ((J.close_eq_top_iff_mem ⊤).2 (J.top_mem _)).symm
    have hab : a = b := H'.hom_ext (key _ (Sieve.ofArrows_mk _ _ WalkingPair.left))
      (key _ (Sieve.ofArrows_mk _ _ WalkingPair.right))
    have := congrArg (fun x => (J.yonedaEquiv (F := omega J) x).1) hab
    simp only [a, b] at this
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm

theorem sol490123 : type_of% @OMA.S_mo_490123.main := by
  intro C _ J _ s _ _
  constructor
  · exact forward J s
  · rintro ⟨h1, h2, h3, h4⟩
    exact backward J s h3 h4

end X180w8b

theorem OMA.solution : type_of% @OMA.S_mo_490123.main := X180w8b.sol490123

import OMAStatements.S_mo_369270
import Mathlib

namespace OMA.W284

open CategoryTheory

universe u

def Disc (α : Type u) : Type u := α

instance (α : Type u) : PartialOrder (Disc α) where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h1 h2 => h1.trans h2
  le_antisymm := fun _ _ h _ => h

theorem elim_mono {α : Type u} {β : Type u} {γ : Type u} [Preorder α] [Preorder γ]
    (f : α → γ) (hf : Monotone f) (g : Disc β → γ) : Monotone (Sum.elim f g) := by
  rintro (a|b) (a'|b') h
  · exact hf (Sum.inl_le_inl_iff.1 h)
  · exact absurd h Sum.not_inl_le_inr
  · exact absurd h Sum.not_inr_le_inl
  · have : b = b' := Sum.inr_le_inr_iff.1 h
    subst this
    exact le_rfl

theorem hom_eq_apply {X Y Z W : PartOrd.{u}} {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W}
    (h : a ≫ b = c ≫ d) (x : X) : b (a x) = d (c x) := by
  have := congrArg (fun φ : X ⟶ W => φ x) h
  simpa only [PartOrd.comp_apply] using this

theorem hom_id_apply {X Y : PartOrd.{u}} {a : X ⟶ Y} {b : Y ⟶ X}
    (h : a ≫ b = 𝟙 X) (x : X) : b (a x) = x := by
  have := congrArg (fun φ : X ⟶ X => φ x) h
  simpa only [PartOrd.comp_apply, PartOrd.id_apply] using this

theorem surj_retract : (OMA.S_mo_369270.surjections.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    intro y
    obtain ⟨z, hz⟩ := hg (h.i.right y)
    refine ⟨h.r.left z, ?_⟩
    have e1 := hom_eq_apply h.r_w z
    have e2 := hom_id_apply h.retract_right y
    rw [e1, hz]
    exact e2

theorem emb_retract : (OMA.S_mo_369270.orderEmbeddings.{u}).IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    intro x y hxy
    have h1 := (h.i.right).hom.monotone hxy
    rw [← hom_eq_apply h.i_w x, ← hom_eq_apply h.i_w y] at h1
    have h2 := (h.r.left).hom.monotone (hg h1)
    rw [hom_id_apply h.retract_left x, hom_id_apply h.retract_left y] at h2
    exact h2

theorem lift_aux {A B X Y : PartOrd.{u}} (e : A ⟶ B) (m : X ⟶ Y) (he : Function.Surjective e)
    (hm : ∀ ⦃x y⦄, m x ≤ m y → x ≤ y) (f : A ⟶ X) (g : B ⟶ Y) (w : f ≫ m = e ≫ g) :
    ∃ d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  have hmi : ∀ x y, m x = m y → x = y := fun x y h => le_antisymm (hm h.le) (hm h.ge)
  have hw : ∀ a, m (f a) = g (e a) := hom_eq_apply w
  let s : B → A := fun b => (he b).choose
  have hs : ∀ b, e (s b) = b := fun b => (he b).choose_spec
  refine ⟨PartOrd.ofHom ⟨fun b => f (s b), ?_⟩, ?_, ?_⟩
  · intro b b' hb
    apply hm
    rw [hw, hw, hs, hs]
    exact g.hom.monotone hb
  · refine PartOrd.ext (fun a => ?_)
    show f (s (e a)) = f a
    apply hmi
    rw [hw, hw, hs]
  · refine PartOrd.ext (fun b => ?_)
    show m (f (s b)) = g b
    rw [hw, hs]

theorem hlp {A B X Y : PartOrd.{u}} (e : A ⟶ B) (m : X ⟶ Y) (he : OMA.S_mo_369270.surjections e)
    (hm : OMA.S_mo_369270.orderEmbeddings m) : HasLiftingProperty e m := by
  constructor
  intro f g sq
  obtain ⟨d, h1, h2⟩ := lift_aux e m he hm f g sq.w
  exact ⟨⟨⟨d, h1, h2⟩⟩⟩

theorem fact1 : MorphismProperty.HasFactorization (OMA.S_mo_369270.surjections.{u}).llp
    OMA.S_mo_369270.surjections.{u} where
  nonempty_mapFactorizationData {A Y} f := by
    refine ⟨{ Z := PartOrd.of (A ⊕ Disc Y)
              i := PartOrd.ofHom ⟨Sum.inl, fun _ _ h => Sum.inl_le_inl_iff.2 h⟩
              p := PartOrd.ofHom ⟨Sum.elim (fun a => f a) (fun y : Disc Y => (y : Y)),
                elim_mono _ f.hom.monotone _⟩
              fac := PartOrd.ext (fun a => rfl)
              hi := ?_
              hp := ?_ }⟩
    · intro X' Y' p' hp'
      constructor
      intro u v sq
      have hw := hom_eq_apply sq.w
      refine ⟨⟨{ l := PartOrd.ofHom ⟨Sum.elim (fun a => u a)
                    (fun y : Disc Y => (hp' (v (Sum.inr y))).choose), elim_mono _ u.hom.monotone _⟩,
                 fac_left := PartOrd.ext (fun a => rfl),
                 fac_right := ?_ }⟩⟩
      refine PartOrd.ext (fun z => ?_)
      rcases z with a | y
      · exact hw a
      · exact (hp' (v (Sum.inr y))).choose_spec
    · intro y
      exact ⟨Sum.inr y, rfl⟩

theorem fact2 : MorphismProperty.HasFactorization OMA.S_mo_369270.surjections.{u}
    OMA.S_mo_369270.orderEmbeddings.{u} where
  nonempty_mapFactorizationData {A Y} f := by
    refine ⟨{ Z := PartOrd.of (Set.range f)
              i := PartOrd.ofHom ⟨fun a => ⟨f a, a, rfl⟩, fun _ _ h => f.hom.monotone h⟩
              p := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
              fac := PartOrd.ext (fun a => rfl)
              hi := ?_
              hp := ?_ }⟩
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro x y h
      exact h

theorem aux : MorphismProperty.IsWeakFactorizationSystem OMA.S_mo_369270.surjections.{u}.llp
      OMA.S_mo_369270.surjections.{u} ∧
    MorphismProperty.IsWeakFactorizationSystem OMA.S_mo_369270.surjections.{u}
      OMA.S_mo_369270.orderEmbeddings.{u} ∧
    ∀ {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y},
      OMA.S_mo_369270.surjections e → OMA.S_mo_369270.orderEmbeddings m →
      ∀ {f : A ⟶ X} {g : B ⟶ Y}, CommSq f e m g →
        ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  have := fact1.{u}
  have := fact2.{u}
  have := surj_retract.{u}
  have := emb_retract.{u}
  refine ⟨MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp => hi p hp),
    MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp => hlp i p hi hp), ?_⟩
  intro A B X Y e m he hm f g sq
  obtain ⟨d, h1, h2⟩ := lift_aux e m he hm f g sq.w
  refine ⟨d, ⟨h1, h2⟩, ?_⟩
  rintro d' ⟨h1', _⟩
  refine PartOrd.ext (fun b => ?_)
  obtain ⟨a, rfl⟩ := he b
  have := hom_eq_apply (h1'.trans h1.symm) a
  exact this

end OMA.W284

theorem OMA.solution : type_of% @OMA.S_mo_369270.main := OMA.W284.aux


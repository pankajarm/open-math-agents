import OMAStatements.S_mo_207603
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_207603

theorem x214w8_eqv {A Y : Type*} [CommGroup A] (G : Subgroup A) [MulAction G Y]
    (p q : A × Y) (h : Relation.EqvGen (DiagRel G (Y := Y)) p q) : DiagRel G p q := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨1, by simp⟩
  | symm x y _ ih =>
    obtain ⟨g, rfl⟩ := ih
    refine ⟨g⁻¹, ?_⟩
    simp [smul_smul]
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨g, rfl⟩ := ih1
    obtain ⟨g', rfl⟩ := ih2
    refine ⟨g' * g, ?_⟩
    simp [smul_smul, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_207603.main := by
  intro A Y _ G _ hfree
  refine ⟨?_, ?_⟩
  · intro g p hp
    exact hfree g p.2 (congrArg Prod.snd hp)
  let act : A → Quot (DiagRel G (Y := Y)) → Quot (DiagRel G (Y := Y)) := fun a =>
    Quot.lift (fun p : A × Y => Quot.mk _ (a * p.1, p.2)) (by
      rintro p q ⟨g, rfl⟩
      apply Quot.sound
      exact ⟨g, by simp [mul_left_comm]⟩)
  have hact : ∀ a b y, act a (Quot.mk _ (b, y)) = Quot.mk _ (a * b, y) := fun _ _ _ => rfl
  refine ⟨act, hact, ?_, ?_⟩
  · intro a x hx
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨b, y⟩ := p
      rw [hact] at hx
      obtain ⟨g, hg⟩ := x214w8_eqv G _ _ (Quot.eqvGen_exact hx)
      simp only [Prod.mk.injEq] at hg
      have := hfree g y hg.2
      subst this
      simpa using hg.1
  · rintro ⟨g, hg⟩ ⟨y0⟩ φ hφ ⟨c, hc⟩
    have e : Quot.mk (DiagRel G (Y := Y)) ((1 : A), y0) =
        act g.1 (Quot.mk _ (1, g • y0)) := by
      rw [hact]
      apply Quot.sound
      exact ⟨g, by simp⟩
    have h1 := hφ g.1 (Quot.mk _ (1, g • y0))
    rw [← e, hc, hc] at h1
    replace h1 := h1.symm
    apply hg
    have : (g : A) = 1 := by
      have := congrArg (· * c⁻¹) h1
      simpa using this
    exact Subtype.ext this

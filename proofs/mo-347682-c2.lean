import OMAStatements.S_mo_347682_c2
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Field.Defs

open OMA.S_mo_347682_c2

variable {I K : Type} [Field K]

private theorem extG {x y : Gluing I K} (hc : x.c = y.c) (hl : x.l = y.l) : x = y := by
  have ha : x.r.a = y.r.a := by
    funext i j
    suffices e : x.r.a i j * x.c i = y.r.a i j * x.c i from mul_right_cancel e
    rw [x.matchOn, hc, hl, y.matchOn]
  rcases x with ⟨c,l,⟨r,hr⟩,h⟩
  rcases y with ⟨c',l',⟨r',hr'⟩,h'⟩
  change c = c' at hc
  change l = l' at hl
  change r = r' at ha
  subst c' l' r'
  rfl

private def liftG (c : I → Kˣ) (b : Bar I K) : Gluing I K where
  c := c
  l := b
  r := {
    a := fun i j => c j * b.a i j * (c i)⁻¹
    chain := by
      intro i j k
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc (b.a j k) (b.a i j),b.chain] }
  matchOn := by intro i j; simp

theorem OMA.solution : type_of% @OMA.S_mo_347682_c2.main := by
  intro K inst
  let H := fun {I : Type} (t : I → Bool) (x : Gluing I K) =>
    liftG (fun i => if t i then 1 else x.c i) x.l
  refine ⟨fun _ _ => rfl, @H, ?_, ?_, ?_, ?_⟩
  · intro I x
    exact ⟨extG rfl rfl, extG rfl rfl⟩
  · intro I t b
    refine extG ?_ rfl
    funext i
    simp [H,liftG,includeBar]
  · intros; rfl
  · intros; exact extG rfl rfl

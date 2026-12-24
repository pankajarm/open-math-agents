import OMAStatements.S_mo_448985
import Mathlib

namespace OMA_H_O
open OMA.S_mo_448985

theorem back {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : X) (f : X → Y) (g : Y → Z) (hg : Continuous g)
    (H : unitInterval × X → Z) (hH : Continuous H)
    (h0 : ∀ a, H (0,a) = g (f a)) (h1 : ∀ a, H (1,a) = g (f x))
    (h2 : ∀ t, H (t,x) = g (f x)) : Extends x f g := by
  refine ⟨Quot.lift (Sum.elim g H) ?_, ?_, fun y => rfl⟩
  · intro a b h
    cases h with
    | attach a => exact h0 a
    | tip a => exact h1 a
    | axis t => exact h2 t
  · exact continuous_quot_lift _ (hg.sumElim hH)

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_448985.main := by
  intro X Y Z _ _ _ x f g hf hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨F, hF, h⟩
    refine ⟨fun p => F (Quot.mk _ (.inr p)),
      hF.comp (continuous_quot_mk.comp continuous_inr), fun a => ?_, fun a => ?_, fun t => ?_⟩
    · exact (congrArg F (Quot.sound (.attach a))).trans (h _)
    · exact (congrArg F (Quot.sound (.tip a))).trans (h _)
    · exact (congrArg F (Quot.sound (.axis t))).trans (h _)
  · rintro ⟨H, hH, h0, h1, h2⟩
    exact OMA_H_O.back x f g hg H hH h0 h1 h2
  · exact OMA_H_O.back x _ g hg (fun _ => g (f x)) continuous_const
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

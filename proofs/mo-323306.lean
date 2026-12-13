import OMAStatements.S_mo_323306
import Mathlib
-- Credit: @pankajarm
namespace OMA.X215w6A

open OMA.S_mo_323306

theorem bdd {X : Type} [MetricSpace X] (w y z : X) :
    ∀ x : X, |horofunction w y x - horofunction w z x| ≤ 2 * dist y z := by
  intro x
  unfold horofunction
  have h1 : |dist x y - dist x z| ≤ dist y z := by
    have := abs_dist_sub_le y z x
    rwa [dist_comm y x, dist_comm z x] at this
  have h2 : |dist w z - dist w y| ≤ dist y z := by
    have := abs_dist_sub_le z y w
    rwa [dist_comm z w, dist_comm y w, dist_comm z y] at this
  calc |dist x y - dist w y - (dist x z - dist w z)|
      = |(dist x y - dist x z) + (dist w z - dist w y)| := by ring_nf
    _ ≤ |dist x y - dist x z| + |dist w z - dist w y| := abs_add_le _ _
    _ ≤ 2 * dist y z := by linarith

theorem part2 {X : Type} [MetricSpace X] (w y z : X) :
    dist y z ≤ sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ∧
    sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) ≤ 2 * dist y z := by
  have hb : BddAbove (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
    ⟨2 * dist y z, by rintro _ ⟨x, rfl⟩; exact bdd w y z x⟩
  have : Nonempty X := ⟨w⟩
  refine ⟨?_, csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact bdd w y z x)⟩
  by_cases hA : 0 ≤ dist w z - dist w y
  · refine le_csSup_of_le hb ⟨z, rfl⟩ ?_
    simp only [horofunction, dist_self]
    rw [dist_comm z y]
    exact le_trans (by linarith) (le_abs_self _)
  · refine le_csSup_of_le hb ⟨y, rfl⟩ ?_
    simp only [horofunction, dist_self]
    exact le_trans (by linarith) (neg_le_abs _)

theorem part1 {X : Type} [MetricSpace X] (w y : X) :
    horofunction w y w = 0 ∧ LipschitzWith 1 (horofunction w y) := by
  refine ⟨by simp [horofunction], LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  simp only [horofunction, Real.dist_eq, NNReal.coe_one, one_mul]
  calc |dist a y - dist w y - (dist b y - dist w y)| = |dist a y - dist b y| := by ring_nf
    _ ≤ dist a b := abs_dist_sub_le a b y

end OMA.X215w6A

theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X _ w
  refine ⟨fun y => OMA.X215w6A.part1 w y, fun y z => OMA.X215w6A.part2 w y z, ?_⟩
  intro y z hyz
  have h := (OMA.X215w6A.part2 w y z).1
  rw [hyz] at h
  have : Nonempty X := ⟨w⟩
  simp only [sub_self, abs_zero, Set.range_const, csSup_singleton] at h
  exact dist_le_zero.mp h

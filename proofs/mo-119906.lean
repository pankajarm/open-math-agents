import OMAStatements.S_mo_119906
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_119906

theorem sameOrbit_of_group (K : Type*) [NormedAddCommGroup K] (x y : K) :
    SameBallTreeOrbit K x y := by
  refine ⟨Equiv.addRight (y - x), ?_, ?_, ?_⟩
  · simp
  · intro c r
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, Equiv.coe_addRight]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [dist_add_right] using hw
    · intro hz
      refine ⟨z - (y - x), ?_, by abel⟩
      have : dist (z - (y - x)) c = dist z (c + (y - x)) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rw [this]; exact hz
  · intro A B
    exact Set.image_subset_image_iff (Equiv.injective _)

theorem solution_aux :
    (∀ (K : Type*) [NormedAddCommGroup K] (x y : K), SameBallTreeOrbit K x y) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x y : PadicComplex p),
      IsAlgebraic (ℚ_[p]) x → ¬ IsAlgebraic (ℚ_[p]) y →
      SameBallTreeOrbit (PadicComplex p) x y) :=
  ⟨fun K _ x y => sameOrbit_of_group K x y, fun _ _ x y _ _ => sameOrbit_of_group _ x y⟩

end OMA.S_mo_119906

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := OMA.S_mo_119906.solution_aux

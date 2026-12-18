import OMAStatements.S_mo_383949
import Mathlib.Data.Int.Cast.Lemmas

open OMA.S_mo_383949

namespace OMA_mo_383949

private lemma part1 (R : Type) [CommRing R] (H : CohomGrading R)
    (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
    (G₁ : GysinData H S₁) (G₂ : GysinData H S₂) (G : GysinData H S)
    (cov : GysinSumCover G₁ G₂ G) :
    ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler := by
  have hdeg : H.deg (G₁.euler * G₂.euler) (2 * G.rank) := by
    have h := H.deg_mul G₁.euler_deg G₂.euler_deg
    have hr : 2 * G₁.rank + 2 * G₂.rank = 2 * G.rank := by
      rw [cov.rank_eq, Nat.mul_add]
    rwa [hr] at h
  have hpull : G.pull (G₁.euler * G₂.euler) = 0 := by
    rw [map_mul]
    apply cov.cup_vanish
    · rw [cov.res₁_comp, G₁.pull_euler]
    · rw [cov.res₂_comp, G₂.pull_euler]
  exact G.gysin_exact (G₁.euler * G₂.euler) hdeg hpull

end OMA_mo_383949

theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  refine ⟨OMA_mo_383949.part1, ?_, ?_⟩
  · intro R _ H S _ G sec hsec
    rw [← hsec G.euler, G.pull_euler, map_zero]
  · intro RB _ HB S₁ S₂ S _ _ _ G₁ G₂ G cov hH0 RT _ fStar hf htors RX _ gStar
    rcases OMA_mo_383949.part1 RB HB S₁ S₂ S G₁ G₂ G cov with ⟨c, hc0, hceq⟩
    rcases hH0 c hc0 with ⟨k, rfl⟩
    have hf1 : ((k - 1 : ℤ) : RT) * fStar G.euler = 0 := by
      have h1 : fStar G.euler = (k : RT) * fStar G.euler :=
        calc fStar G.euler = fStar G₁.euler * fStar G₂.euler := hf
          _ = fStar (G₁.euler * G₂.euler) := (map_mul fStar _ _).symm
          _ = fStar ((k : RB) * G.euler) := by rw [hceq]
          _ = (k : RT) * fStar G.euler := by rw [map_mul, map_intCast]
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← h1, sub_self]
    have hk1 : k - 1 = 0 := htors (k - 1) hf1
    have hk : k = 1 := Int.sub_eq_zero.mp hk1
    subst hk
    simp only [Int.cast_one, one_mul] at hceq
    rw [← hceq, map_mul]

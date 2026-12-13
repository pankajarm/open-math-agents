import OMAStatements.S_mo_391014
import Mathlib
-- Credit: @pankajarm

namespace X216W5H
open OMA.S_mo_391014

theorem bdd (K : Set ℂ) (hK : IsCompact K) (p : Polynomial ℂ) :
    BddAbove ((fun w => ‖p.eval w‖) '' K) :=
  (hK.image (p.continuous.norm)).bddAbove

theorem sSup_nn (K : Set ℂ) (p : Polynomial ℂ) :
    0 ≤ sSup ((fun w => ‖p.eval w‖) '' K) := by
  apply Real.sSup_nonneg
  rintro _ ⟨w, _, rfl⟩
  exact norm_nonneg _

theorem hull_empty : polyHull (∅ : Set ℂ) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have := hz 1
  simp at this; linarith

theorem subset_hull (K : Set ℂ) (hK : IsCompact K) : K ⊆ polyHull K := by
  intro z hz p
  exact le_csSup (bdd K hK p) ⟨z, hz, rfl⟩

theorem mono (K₁ K₂ : Set ℂ) (hK : IsCompact K₂) (h : K₁ ⊆ K₂) :
    polyHull K₁ ⊆ polyHull K₂ := by
  intro z hz p
  refine (hz p).trans ?_
  rcases K₁.eq_empty_or_nonempty with he | hne
  · subst he
    simp only [Set.image_empty, Real.sSup_empty]
    exact sSup_nn K₂ p
  · exact csSup_le_csSup (bdd K₂ hK p) (hne.image _) (Set.image_mono h)

theorem sup_eq (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty) (p : Polynomial ℂ) :
    sSup ((fun w => ‖p.eval w‖) '' polyHull K) = sSup ((fun w => ‖p.eval w‖) '' K) := by
  apply le_antisymm
  · apply csSup_le ((hne.mono (subset_hull K hK)).image _)
    rintro _ ⟨w, hw, rfl⟩
    exact hw p
  · apply csSup_le_csSup _ (hne.image _) (Set.image_mono (subset_hull K hK))
    refine ⟨sSup ((fun w => ‖p.eval w‖) '' K), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw p

theorem idem (K : Set ℂ) (hK : IsCompact K) : polyHull (polyHull K) = polyHull K := by
  rcases K.eq_empty_or_nonempty with he | hne
  · subst he; rw [hull_empty, hull_empty]
  · ext z
    change (∀ p : Polynomial ℂ, _) ↔ (∀ p : Polynomial ℂ, _)
    simp only [sup_eq K hK hne]

theorem ball_eq (c : ℂ) (r : ℝ) : polyHull (Metric.closedBall c r) = Metric.closedBall c r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr, hull_empty]
  · apply Set.Subset.antisymm
    · intro z hz
      have h := hz (Polynomial.X - Polynomial.C c)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine h.trans (csSup_le ⟨_, c, Metric.mem_closedBall_self hr, rfl⟩ ?_)
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      exact hw
    · exact subset_hull _ (isCompact_closedBall c r)

end X216W5H

theorem OMA.solution : type_of% @OMA.S_mo_391014.main :=
  ⟨X216W5H.subset_hull, X216W5H.mono, X216W5H.idem, X216W5H.ball_eq⟩

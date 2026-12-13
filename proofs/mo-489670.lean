import OMAStatements.S_mo_489670
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_489670

theorem quad_abs_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (u : H) (hu : ‖u‖ = 1) : |inner ℝ u (T u)| ≤ ‖T‖ := by
  refine (abs_real_inner_le_norm u (T u)).trans ?_
  rw [hu, one_mul]
  simpa [hu] using T.le_opNorm u

theorem inner_bdd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (v : H) :
    BddBelow {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)} := by
  refine ⟨-‖T‖, ?_⟩
  rintro r ⟨u, hu, -, rfl⟩
  have := quad_abs_le T u hu
  exact (abs_le.mp this).1

theorem inner_ne {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : ∀ v : H, ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0)
    (T : H →L[ℝ] H) (v : H) :
    {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)}.Nonempty := by
  obtain ⟨u, hu, hv⟩ := hdim v
  exact ⟨_, u, hu, hv, rfl⟩

theorem inf_le_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : ∀ v : H, ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0)
    (T : H →L[ℝ] H) (v : H) :
    sInf {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)} ≤ ‖T‖ := by
  obtain ⟨u, hu, hv⟩ := hdim v
  refine (csInf_le (inner_bdd T v) ⟨u, hu, hv, rfl⟩).trans ?_
  exact (abs_le.mp (quad_abs_le T u hu)).2

theorem eig_aux (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : ∀ v : H, ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0)
    (T₁ T₂ : H →L[ℝ] H) (hT : ∀ u : H, inner ℝ u (T₁ u) ≤ inner ℝ u (T₂ u)) :
    secondEig T₁ ≤ secondEig T₂ := by
  unfold secondEig
  have hbdd2 : BddAbove {m : ℝ | ∃ v : H,
      m = sInf {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T₂ u)}} := by
    refine ⟨‖T₂‖, ?_⟩
    rintro m ⟨v, rfl⟩
    exact inf_le_norm hdim T₂ v
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro m ⟨v, rfl⟩
  refine le_trans ?_ (le_csSup hbdd2 ⟨v, rfl⟩)
  apply le_csInf (inner_ne hdim T₂ v)
  rintro r ⟨u, hu, hv, rfl⟩
  exact (csInf_le (inner_bdd T₁ v) ⟨u, hu, hv, rfl⟩).trans (hT u)

end OMA.S_mo_489670

theorem OMA.solution : type_of% @OMA.S_mo_489670.main := OMA.S_mo_489670.eig_aux

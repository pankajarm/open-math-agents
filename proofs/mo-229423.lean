import OMAStatements.S_mo_229423
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_229423 in
theorem OMA.S_mo_229423.commutator_wedge (G : Type) [Group G] (p q : G × G)
    (h : (wedgeSetoid G) p q) : S_mo_229423.commutator G p = S_mo_229423.commutator G q := by
  rcases h with rfl | ⟨hp, hq⟩
  · rfl
  · have h1 : ∀ r : G × G, (r.1 = 1 ∨ r.2 = 1) → S_mo_229423.commutator G r = 1 := by
      intro r hr
      rcases hr with hr | hr <;> simp [S_mo_229423.commutator, hr]
    rw [h1 p hp, h1 q hq]

open OMA.S_mo_229423 in
theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  have hcont : Continuous (S_mo_229423.commutator G) := by
    unfold S_mo_229423.commutator
    fun_prop
  refine ⟨hcont, ?_, ?_, ?_⟩
  · intro x y
    simp [S_mo_229423.commutator, mul_assoc]
  · intro x y
    have := commutatorElement_eq_one_iff_commute (g₁ := x) (g₂ := y)
    rw [commutatorElement_def] at this
    exact this
  · refine ⟨Quotient.lift (S_mo_229423.commutator G) (fun p q h => commutator_wedge G p q h), ⟨?_, ?_⟩, ?_⟩
    · exact hcont.quotient_lift _
    · intro p; rfl
    · rintro g ⟨_, hg⟩
      funext z
      induction z using Quotient.ind with
      | _ p => rw [hg p]; rfl

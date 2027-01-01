import OMAStatements.S_mo_319221_c2
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Abel

open groupCohomology OMA.S_mo_319221_c2

private lemma transportCocycle {k G : Type} [CommRing k] [Group G]
    (A : Rep k G) (t : G) (u : k) (f : cocycles₁ A) :
    (∃! z, Returned A t u f z) ∧ (∀ z, Returned A t u f z → H1π A z = u • H1π A f) := by
  have hf := (mem_cocycles₁_iff f).1 f.2
  have key (g : G) : A.ρ t (f (t⁻¹ * g * t)) = f g + (A.ρ g (f t) - f t) := by
    have h := hf t (t⁻¹ * g * t)
    rw [← mul_assoc t, mul_inv_cancel_left, hf g t] at h
    rw [eq_sub_of_add_eq h.symm]
    abel
  let b : cocycles₁ A := ⟨d₀₁ A (f t), d₀₁_apply_mem_cocycles₁ (f t)⟩
  have hb : H1π A b = 0 := (H1π_eq_zero_iff b).2 ⟨f t, rfl⟩
  have hz : Returned A t u f (u • (f + b)) := by
    intro g
    rw [key]
    rfl
  have uniq : ∀ z, Returned A t u f z → z = u • (f + b) := by
    intro z h
    exact cocycles₁_ext fun g => (h g).trans (hz g).symm
  refine ⟨⟨_, hz, uniq⟩, ?_⟩
  intro z h
  rw [uniq z h, map_smul, map_add, hb, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_319221_c2.main := by
  constructor
  · intro k G _ _ A t u f
    obtain ⟨hex, h⟩ := transportCocycle A t u f
    refine ⟨hex, h, ?_⟩
    intro z hz
    rw [(transportCocycle A t 1 f).2 z hz, one_smul]
  · intro k G _ _ A t u f z hz hne
    rw [(transportCocycle A t u f).2 z hz]
    constructor
    · intro h
      have he : (u - 1) • H1π A f = 0 := by rw [sub_smul, one_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hne)
    · rintro rfl
      exact one_smul _ _

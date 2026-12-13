import OMAStatements.S_mo_481624
import Mathlib
-- Credit: @pankajarm

theorem x214w2_ind (U : Set ℂ) (hU : IsOpen U) (n : ℕ) :
    ∀ (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ), (∀ k, DifferentiableOn ℂ (F k) U) →
      TendstoLocallyUniformlyOn F g Filter.atTop U →
      TendstoLocallyUniformlyOn (fun k => iteratedDeriv n (F k)) (iteratedDeriv n g)
        Filter.atTop U := by
  induction n with
  | zero => intro F g _ h; simpa using h
  | succ n ih =>
    intro F g hF h
    simp only [iteratedDeriv_succ']
    exact ih (fun k => deriv (F k)) (deriv g) (fun k => (hF k).deriv hU)
      (h.deriv (Filter.Eventually.of_forall hF) hU)

theorem OMA.solution : type_of% @OMA.S_mo_481624.main := by
  refine ⟨?_, ?_⟩
  · intro c R M f n hR hf hM
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR _ hM
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball c hR.ne']
  · intro U f g hU hf _ hconv n K hK hKU
    have hloc : TendstoLocallyUniformlyOn f g Filter.atTop U :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun L hL hLc => hconv L hLc hL
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1
      (x214w2_ind U hU n f g hf hloc) K hKU hK

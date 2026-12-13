import OMAStatements.S_mo_454805
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Star.BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_454805.main := by
  intro G V _ _ _ _ ρ
  refine ⟨?_, ?_, ?_⟩
  · intro h u v
    unfold OMA.S_mo_454805.averagedForm
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
    intro g
    simp [map_mul, Module.End.mul_apply]
  · intro u v
    unfold OMA.S_mo_454805.averagedForm
    rw [star_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    exact inner_conj_symm _ _
  · intro u
    have hre : ∀ g : G, (inner ℂ (ρ g u) (ρ g u)).re = ‖ρ g u‖ ^ 2 := by
      intro g
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (ρ g u)
      simpa using this
    have him : ∀ g : G, (inner ℂ (ρ g u) (ρ g u)).im = 0 := by
      intro g
      have := inner_self_im (𝕜 := ℂ) (ρ g u)
      simpa using this
    unfold OMA.S_mo_454805.averagedForm
    rw [Complex.re_sum, Complex.im_sum]
    simp only [hre, him, Finset.sum_const_zero]
    refine ⟨Finset.sum_nonneg (fun g _ => sq_nonneg _), trivial, ?_⟩
    constructor
    · intro h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg ‖ρ g u‖)).1 h0 1
        (Finset.mem_univ _)
      simpa using this
    · rintro rfl
      simp

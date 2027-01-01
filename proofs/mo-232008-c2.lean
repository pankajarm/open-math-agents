import OMAStatements.S_mo_232008_c2
import Mathlib

namespace P1Mo232008

open MvPolynomial

theorem comp_mul (p h : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous 3) (k : ℕ) :
    homogeneousComponent (3 + k) (p * h) = p * homogeneousComponent k h := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin 3) ℂ) := MvPolynomial.gradedAlgebra
  have hmem : p ∈ homogeneousSubmodule (Fin 3) ℂ 3 := hp
  have := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin 3) ℂ)
    (b := h) (j := k) hmem
  have e : ∀ (φ : MvPolynomial (Fin 3) ℂ) (i : ℕ),
      (DirectSum.decompose (homogeneousSubmodule (Fin 3) ℂ) φ i : MvPolynomial (Fin 3) ℂ) =
        homogeneousComponent i φ := fun φ i => decomposition.decompose'_apply φ i
  rw [e, e] at this
  exact this

theorem homog_of_mul (p h : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous 3) (hp0 : p ≠ 0)
    (hph : (p * h).IsHomogeneous 6) : h.IsHomogeneous 3 := by
  have key : ∀ k, k ≠ 3 → homogeneousComponent k h = 0 := by
    intro k hk
    have h1 := comp_mul p h hp k
    rw [homogeneousComponent_of_mem (show p * h ∈ homogeneousSubmodule (Fin 3) ℂ 6 from hph),
      if_neg (by omega)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hp0
  have hsum := sum_homogeneousComponent h
  have : h = homogeneousComponent 3 h := by
    conv_lhs => rw [← hsum]
    by_cases h3 : 3 < h.totalDegree + 1
    · rw [Finset.sum_eq_single 3 (fun b _ hb => key b hb) (fun hn => absurd (Finset.mem_range.mpr h3) hn)]
    · rw [Finset.sum_eq_zero (fun b hb => key b (by simp at hb; omega))]
      rw [homogeneousComponent_eq_zero]; omega
  rw [this]; exact homogeneousComponent_isHomogeneous 3 h

end P1Mo232008

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_232008_c2.main := by
  intro f3 f9 f6 f9' f6' l hirr hl
  have hp : Prime f3 := hirr.prime
  have hp0 : f3 ≠ 0 := hp.ne_zero
  have hCl : C l * C l⁻¹ = (1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← C_mul, mul_inv_cancel₀ hl, C_1]
  refine ⟨⟨fun hE => ?_, fun hE => ?_⟩, ?_, ?_⟩
  · have hdiv : f3 ∣ (f6' - f6) * (f6' + f6) :=
      ⟨f9 - C l * f9', by linear_combination -hE⟩
    rcases hp.dvd_or_dvd hdiv with ⟨h, hh⟩ | ⟨h, hh⟩
    · refine ⟨h, Or.inl ⟨by linear_combination hh, ?_⟩⟩
      have : f3 * (C l * f9') = f3 * (f9 - 2 * h * f6 - f3 * h ^ 2) := by
        linear_combination -hE - (f6' + f6 + f3 * h) * hh
      have h2 := mul_left_cancel₀ hp0 this
      calc f9' = C l⁻¹ * (C l * f9') := by linear_combination (-f9') * hCl
        _ = _ := by rw [h2]
    · refine ⟨h, Or.inr ⟨by linear_combination hh, ?_⟩⟩
      have : f3 * (C l * f9') = f3 * (f9 + 2 * h * f6 - f3 * h ^ 2) := by
        linear_combination -hE - (f6' - f6 + f3 * h) * hh
      have h2 := mul_left_cancel₀ hp0 this
      calc f9' = C l⁻¹ * (C l * f9') := by linear_combination (-f9') * hCl
        _ = _ := by rw [h2]
  · obtain ⟨h, ⟨h6, h9⟩ | ⟨h6, h9⟩⟩ := hE
    · subst h6 h9
      linear_combination (-(f3 * (f9 - 2 * h * f6 - f3 * h ^ 2))) * hCl
    · subst h6 h9
      linear_combination (-(f3 * (f9 + 2 * h * f6 - f3 * h ^ 2))) * hCl
  · intro h h3 h6 h6' hor
    apply P1Mo232008.homog_of_mul f3 h h3 hp0
    rcases hor with e | e
    · have : f3 * h = f6' - f6 := by rw [e]; ring
      rw [this]; exact h6'.sub h6
    · have : f3 * h = f6' + f6 := by rw [e]; ring
      rw [this]; exact h6'.add h6
  · intro a b hab
    exact mul_left_cancel₀ hp0 (add_left_cancel hab)

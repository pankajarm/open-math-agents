import OMAStatements.S_mo_260421
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H hsm hadd hc
  intro E
  have hsm2 : ∀ (a : ℂ) (u v : V), H u (a • v) = star a * H u v := by
    intro a u v
    rw [hc, hsm, star_mul', ← hc]
  have hadd2 : ∀ (u v₁ v₂ : V), H u (v₁ + v₂) = H u v₁ + H u v₂ := by
    intro u v₁ v₂
    rw [hc, hadd, star_add, ← hc, ← hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have h := hc u u
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    show (H u u).im = 0
    linarith
  · intro u v
    show (H v u).im = -(H u v).im
    rw [hc]
    simp [Complex.star_def]
  · intro r u v
    show (H ((r : ℂ) • u) v).im = r * (H u v).im
    rw [hsm]
    simp
  · intro u₁ u₂ v
    show (H (u₁ + u₂) v).im = (H u₁ v).im + (H u₂ v).im
    rw [hadd]
    simp
  · intro r u v
    show (H u ((r : ℂ) • v)).im = r * (H u v).im
    rw [hsm2]
    simp
  · intro u v₁ v₂
    show (H u (v₁ + v₂)).im = (H u v₁).im + (H u v₂).im
    rw [hadd2]
    simp
  · intro u v
    show H u v = ((H (Complex.I • u) v).im : ℂ) + Complex.I * ((H u v).im : ℂ)
    rw [hsm]
    apply Complex.ext <;> simp

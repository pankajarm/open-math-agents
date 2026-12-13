import OMAStatements.S_mo_203543
import Mathlib
-- Credit: @pankajarm

theorem OMA.dihedral203543 {A : Type} [Ring A] (u v : A) (hu : u * u = 1) :
    ∀ n : ℕ, u * (u * v) ^ n * u = (v * u) ^ n := by
  intro n
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    calc u * (u * v) ^ (n + 1) * u = (u * (u * v) ^ n * u) * (u * (u * v) * u) := by
          rw [pow_succ]; simp only [mul_assoc]; rw [← mul_assoc u u (v * u), hu, one_mul]
      _ = (v * u) ^ n * (v * u) := by
          rw [ih, ← mul_assoc u u v, hu, one_mul]
      _ = (v * u) ^ (n + 1) := (pow_succ _ _).symm

theorem OMA.solution : type_of% @OMA.S_mo_203543.main := by
  refine ⟨fun A _ _ u v hu' hv' hu hv => ⟨?_, ?_, ?_, OMA.dihedral203543 u v hu⟩, ?_⟩
  · rw [mul_assoc, ← mul_assoc v v u, hv, one_mul, hu]
  · rw [mul_assoc, ← mul_assoc u u v, hu, one_mul, hv]
  · rw [star_mul, hu', hv']
  · intro A B _ _ I
    constructor
    · intro g₁ g₂ h
      have h' := congrArg Subtype.val h
      exact Ideal.Quotient.ringHom_ext h'
    · rintro ⟨f, hf⟩
      refine ⟨Ideal.Quotient.lift I f hf, ?_⟩
      apply Subtype.ext
      exact RingHom.ext fun x => Ideal.Quotient.lift_mk I f hf

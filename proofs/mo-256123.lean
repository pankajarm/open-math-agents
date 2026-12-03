import OMAStatements.S_mo_256123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256123.main := by
  intro R _
  constructor
  · intro H I a
    constructor
    · intro ha b hb
      exact hb a ha
    · intro hab
      by_contra ha
      have hmk : (Submodule.Quotient.mk a : R ⧸ (I : Submodule R R)) ≠ 0 := by
        rw [Ne, Submodule.Quotient.mk_eq_zero]
        exact ha
      set f : R →ₗ[R] R ⧸ (I : Submodule R R) :=
        LinearMap.toSpanSingleton R (R ⧸ (I : Submodule R R)) (Submodule.Quotient.mk a) with hf
      have hf0 : f ≠ 0 := by
        intro h0
        apply hmk
        have := LinearMap.congr_fun h0 1
        simpa [hf] using this
      obtain ⟨h, hh⟩ := H I R f 0 hf0
      apply hh
      have key : ∀ x : R, h (Submodule.Quotient.mk x) = x * h (Submodule.Quotient.mk 1) := by
        intro x
        rw [← smul_eq_mul, ← LinearMap.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          mul_one]
      have hb : ∀ x ∈ I, x * h (Submodule.Quotient.mk 1) = 0 := by
        intro x hx
        rw [← key, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
      have hab' := hab _ hb
      ext
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hf,
        LinearMap.toSpanSingleton_apply, map_zero]
      rw [← Submodule.Quotient.mk_smul, key, smul_eq_mul, mul_assoc, hab', mul_zero]
  · intro H I M _ _ f g hfg
    have : ∃ m, f m ≠ g m := by
      by_contra hc
      push Not at hc
      exact hfg (LinearMap.ext hc)
    obtain ⟨m, hm⟩ := this
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I : Submodule R R) (f m - g m)
    have haI : a ∉ I := by
      intro hI
      apply hm
      rw [← sub_eq_zero, ← ha]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hI
    have hex : ∃ b : R, (∀ x ∈ I, x * b = 0) ∧ a * b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact haI ((H I a).mpr hc)
    obtain ⟨b, hb, hab⟩ := hex
    have hker : (I : Submodule R R) ≤ LinearMap.ker (LinearMap.toSpanSingleton R R b) := by
      intro x hx
      simp [LinearMap.mem_ker, hb x hx]
    refine ⟨(I : Submodule R R).liftQ (LinearMap.toSpanSingleton R R b) hker, ?_⟩
    · intro heq
      apply hab
      have h1 := LinearMap.congr_fun heq m
      simp only [LinearMap.comp_apply] at h1
      have h2 : ((I : Submodule R R).liftQ (LinearMap.toSpanSingleton R R b) hker)
          (f m - g m) = 0 := by
        rw [map_sub, h1, sub_self]
      rw [← ha] at h2
      simpa using h2

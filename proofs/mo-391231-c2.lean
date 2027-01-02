import OMAStatements.S_mo_391231_c2
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

open OMA.S_mo_391231_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_391231_c2.main := by
  intro R _
  have inj : Function.Injective (fun u : R[X] => X*u) := by
    intro u v he
    apply Polynomial.ext
    intro i
    simpa only [coeff_X_mul] using congrArg (fun p : R[X] => p.coeff (i+1)) he
  have rem (f : R[X]) (r : R) : X ∣ f - C r ↔ f.coeff 0 = r := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, sub_eq_zero]
  refine ⟨?_, inj, fun u => by simp [d₁,d₂], ?_, ?_, fun r => by simp [d₁], ?_⟩
  · intro a b c d
    exact ⟨rfl, by simp [coord]⟩
  · intro u v he
    exact inj (congrArg Prod.fst he)
  · intro f
    refine ⟨f.coeff 0, ?_, ?_⟩
    · obtain ⟨u,hu⟩ := (rem f _).2 rfl
      exact ⟨(u,0), by simp [d₁, hu]⟩
    · rintro r ⟨z,hz⟩
      exact ((rem f r).1 ⟨z.1-z.2,hz.symm⟩).symm
  · rintro ⟨f,g⟩ h
    have eq : f-g = 0 := inj (h.trans (mul_zero X).symm)
    have he := sub_eq_zero.mp eq
    subst g
    refine ⟨f.coeff 0, ?_, ?_⟩
    · obtain ⟨u,hu⟩ := (rem f _).2 rfl
      exact ⟨u, Prod.ext hu.symm hu.symm⟩
    · rintro r ⟨u,hu⟩
      exact ((rem f r).1 ⟨u, congrArg Prod.fst hu.symm⟩).symm

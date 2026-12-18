import OMAStatements.S_mo_304595
import Mathlib

open OMA.S_mo_304595

theorem OMA.solution : type_of% @OMA.S_mo_304595.main := by
  intro n hyp A _ _ _ f hf htor
  classical
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  have hlift : ∀ i : Fin n, ∃ g : A → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = f x i := by
    intro i
    have hcont : Continuous (fun x => f x i) := (continuous_apply i).comp hf
    have hne : ∀ x, f x i ≠ 0 := fun x => (htor x).1 i
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨fun x => f x i, hcont⟩ : C(A, ℂ)) (a₀ := a₀) (e₀ := Complex.log (f a₀ i))
      (Complex.exp_log (hne a₀)) (fun x => by simpa using hne x)
    exact ⟨F, F.continuous, fun x => congrFun hF x⟩
  choose g hgc hgf using hlift
  have hGc : Continuous (fun x => fun i => g i x) := continuous_pi (fun i => hgc i)
  have hGaff : ∀ x, affine n (fun i => g i x) := by
    intro x i j hij m
    refine ⟨?_, ?_⟩
    · intro h
      have hee : Complex.exp (g i x) = Complex.exp (g j x) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, h⟩
      rw [hgf, hgf] at hee
      exact ((htor x).2 i j hij).1 hee
    · intro h
      have hone : f x i * f x j = 1 := by
        rw [← hgf i x, ← hgf j x, ← Complex.exp_add, h]
        exact Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩
      exact ((htor x).2 i j hij).2 hone
  obtain ⟨H, c, hHc, hH0, hH1, hHaff⟩ := hyp A (fun x => fun i => g i x) hGc hGaff
  refine ⟨fun p => fun i => Complex.exp (H p i), fun i => Complex.exp (c i), ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun i => Complex.continuous_exp.comp ((continuous_apply i).comp hHc)
  · intro x
    funext i
    show Complex.exp (H (0, x) i) = f x i
    rw [hH0 x]
    exact hgf i x
  · intro x
    funext i
    show Complex.exp (H (1, x) i) = Complex.exp (c i)
    rw [hH1 x]
  · intro p
    refine ⟨fun i => Complex.exp_ne_zero _, fun i j hij => ⟨?_, ?_⟩⟩
    · intro h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
      exact (hHaff p i j hij m).1 hm
    · intro h
      rw [← Complex.exp_add] at h
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
      exact (hHaff p i j hij m).2 hm

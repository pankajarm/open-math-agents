import OMAStatements.S_mo_372216
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.x372216_perm_term {n : ℕ} (s : Equiv.Perm (Fin n)) (hs : s ≠ 1) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin n) (Fin n) ℝ) (s j) j = 0 := by
  have hk : ∃ k, s k ≠ k := by
    by_contra h
    push Not at h
    exact hs (Equiv.ext h)
  obtain ⟨k, hk⟩ := hk
  by_cases hki : k = i
  · subst hki
    refine Finset.prod_eq_zero (i := s.symm k) ?_ ?_
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h
      apply hk
      have h2 := congrArg s h
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm
    · rw [Equiv.apply_symm_apply, Matrix.one_apply_ne]
      intro h
      apply hk
      have h2 := congrArg s h
      rw [Equiv.apply_symm_apply] at h2
      exact h2
  · refine Finset.prod_eq_zero (i := k) ?_ ?_
    · exact Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
    · exact Matrix.one_apply_ne hk

theorem OMA.x372216_det_deriv {n : ℕ} (J : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (DZ : Matrix (Fin n) (Fin n) ℝ) (hJ0 : J 0 = 1)
    (hJ : ∀ i j : Fin n, HasDerivAt (fun t => J t i j) (DZ i j) 0) :
    HasDerivAt (fun t => (J t).det) (Matrix.trace DZ) 0 := by
  have key : ∀ s : Equiv.Perm (Fin n),
      HasDerivAt (fun t => ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ i, J t (s i) i)
        (((Equiv.Perm.sign s : ℤ) : ℝ) *
          ∑ i, (∏ j ∈ Finset.univ.erase i, J 0 (s j) j) • DZ (s i) i) 0 := by
    intro s
    have hp := HasDerivAt.finsetProd (u := Finset.univ) (f := fun i t => J t (s i) i)
      (f' := fun i => DZ (s i) i) (x := 0) (fun i _ => hJ (s i) i)
    have hp' : HasDerivAt (fun t => ∏ i, J t (s i) i)
        (∑ i, (∏ j ∈ Finset.univ.erase i, J 0 (s j) j) • DZ (s i) i) 0 := by
      have e : (∏ i, fun t => J t (s i) i) = fun t => ∏ i, J t (s i) i := by
        funext t; simp [Finset.prod_apply]
      rw [e] at hp
      exact hp
    exact hp'.const_mul _
  have hsum := HasDerivAt.sum (u := Finset.univ) (x := 0) (fun s _ => key s)
  have hfun : (fun t => (J t).det) =
      fun t => ∑ s : Equiv.Perm (Fin n), ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ i, J t (s i) i := by
    funext t
    rw [Matrix.det_apply']
  rw [hfun]
  have e : (∑ s : Equiv.Perm (Fin n), fun t => ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ i, J t (s i) i) =
      fun t => ∑ s : Equiv.Perm (Fin n), ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ i, J t (s i) i := by
    funext t; simp [Finset.sum_apply]
  rw [e] at hsum
  refine hsum.congr_deriv ?_
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hJ0,
        Equiv.Perm.one_apply, Matrix.one_apply_eq, Finset.prod_const_one, one_smul]
      rfl
    · intro s _ hs
      rw [hJ0]
      simp [OMA.x372216_perm_term s hs]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_372216.main := by
  intro n σ φ x dσ J DZ hσ hφ hd hJ0 hJ
  have h1 : HasDerivAt (fun t => σ (φ t) / σ x) (dσ / σ x) 0 := hd.div_const _
  have h2 := OMA.x372216_det_deriv J DZ hJ0 hJ
  have h3 := h1.mul h2
  have e : (fun t => (σ (φ t) / σ x) * (J t).det) = (fun t => σ (φ t) / σ x) * fun t => (J t).det := rfl
  rw [e]
  refine h3.congr_deriv ?_
  rw [hJ0, Matrix.det_one, hφ]
  field_simp

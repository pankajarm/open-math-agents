import OMAStatements.S_mo_300954
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem OMA.S_mo_300954.sqfree_X_pow_sub_one (m : ℕ) (hm : 0 < m) :
    Squarefree (X ^ m - 1 : ℂ[X]) := by
  have hs : (X ^ m - C (1 : ℂ)).Separable :=
    separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm.ne') one_ne_zero
  rw [map_one] at hs
  exact hs.squarefree

theorem OMA.S_mo_300954.mulVec_pow (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (v : Fin n → ℂ) (h : A.mulVec v = μ • v) (k : ℕ) : (A ^ k).mulVec v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_300954.main := by
  intro n m A hm hA
  have hsq := OMA.S_mo_300954.sqfree_X_pow_sub_one m hm
  have haeval : aeval A (X ^ m - 1 : ℂ[X]) = 0 := by
    simp [hA]
  have hdvd : minpoly ℂ A ∣ X ^ m - 1 := minpoly.dvd ℂ A haeval
  refine ⟨?_, ⟨hdvd, hsq.squarefree_of_dvd hdvd⟩, ?_⟩
  · intro μ v hv h
    have h1 := OMA.S_mo_300954.mulVec_pow n A μ v h m
    rw [hA, Matrix.one_mulVec] at h1
    have hμ : μ ^ m = 1 := by
      by_contra hne
      have : (μ ^ m - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
      rcases smul_eq_zero.1 this with h2 | h2
      · exact hne (sub_eq_zero.1 h2)
      · exact hv h2
    exact ⟨hμ, Complex.norm_eq_one_of_pow_eq_one hμ hm.ne'⟩
  · have haeval' : aeval (Matrix.toLin' A) (X ^ m - 1 : ℂ[X]) = 0 := by
      have : Matrix.toLin' A = Matrix.toLinAlgEquiv' A := rfl
      rw [this, aeval_algEquiv, AlgHom.comp_apply, haeval]
      simp
    have hss : Module.End.IsSemisimple (Matrix.toLin' A) :=
      Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq haeval'
    rw [← hss.isFinitelySemisimple.iSup_maxGenEigenspace_eq_top_iff]
    exact Module.End.iSup_maxGenEigenspace_eq_top _

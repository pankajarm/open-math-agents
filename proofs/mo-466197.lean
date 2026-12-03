import OMAStatements.S_mo_466197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  intro f
  letI inst : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
  constructor
  · rintro ⟨-, hfin⟩
    intro x _
    exact Algebra.IsIntegral.isIntegral x
  · intro hint
    refine ⟨ha, ?_⟩
    have hadj : Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A) = ⊤ := by
      rw [eq_top_iff]
      intro x hxt
      clear hxt
      have hx : x ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin hy
      | algebraMap r =>
        have : algebraMap k A r = algebraMap (MvPolynomial (Fin d) k) A (MvPolynomial.C r) := by
          change algebraMap k A r = f (MvPolynomial.C r)
          simp [f]
        rw [this]
        exact Subalgebra.algebraMap_mem _ _
      | add y z _ _ hy hz => exact add_mem hy hz
      | mul y z _ _ hy hz => exact mul_mem hy hz
    have hfg := fg_adjoin_of_finite (R := MvPolynomial (Fin d) k) s.finite_toSet hint
    rw [hadj, Algebra.top_toSubmodule] at hfg
    exact ⟨hfg⟩


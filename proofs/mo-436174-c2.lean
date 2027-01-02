import OMAStatements.S_mo_436174_c2
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_436174_c2

private theorem extract {m n k : ℕ} (j : Ix m n k) (x : Ix m n k → ℚ) :
    (∑ u, pairing j u * x u) = x j := by
  have hk (u : Ix m n k) :
      (m - j.val.1.val + u.val.1.val = m ∧
       n - j.val.2.val + u.val.2.val = n) ↔ j = u := by
    constructor
    · intro h
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> omega
    · rintro rfl
      omega
  simp [pairing, hk]

theorem OMA.solution : type_of% @OMA.S_mo_436174_c2.main := by
  intro m n k V W h
  let P := V.projection W h
  let e (j : Ix m n k) : Ix m n k → ℚ := Pi.single j 1
  let A : Cycle m n k := fun j => P (e j)
  have col (j : Ix m n k) : A j ∈ V := Submodule.projection_apply_mem h (e j)
  have acts (x : Ix m n k → ℚ) : act A x = P x := by
    have decomp : (∑ j, x j • e j) = x := by
      funext u
      simp [Finset.sum_apply, e, Pi.single_apply]
    unfold act
    simp_rw [extract]
    have eq := congrArg P decomp
    rw [map_sum] at eq
    simpa only [map_smul, A] using eq
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · funext j
    unfold compose
    rw [acts]
    exact Submodule.projection_apply_of_mem_left h (col j)
  · intro x
    constructor
    · intro hx
      exact ⟨x, (acts x).trans (Submodule.projection_apply_of_mem_left h hx)⟩
    · rintro ⟨y, rfl⟩
      rw [acts]
      exact Submodule.projection_apply_mem h y
  · intro x hx
    rw [acts]
    exact Submodule.projection_apply_of_mem_right h hx
  · intro K inst ι
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨A j, col j, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      have hfix : act A v = v :=
        (acts v).trans (Submodule.projection_apply_of_mem_left h hv)
      have rep : ι ∘ v = ∑ j, ι (v j) • (ι ∘ A j) := by
        funext u
        have hu := congrFun hfix u
        simp only [act, extract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu
        simpa only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using (congrArg ι hu).symm
      change ι ∘ v ∈ Submodule.span K (Set.range fun j => ι ∘ A j)
      rw [rep]
      apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

import OMAStatements.S_mo_256596
import Mathlib

-- Credit: @pankajarm

open scoped InnerProductSpace

theorem OMA.X207w1.leib_eq {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    OMA.S_mo_256596.leibnizMatrix A B =
      Matrix.kroneckerMap (· * ·) A 1 + Matrix.kroneckerMap (· * ·) 1 B := by
  ext p q
  simp only [OMA.S_mo_256596.leibnizMatrix, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

theorem OMA.X207w1.sub_kr {m n : ℕ} (A A' : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.kroneckerMap (· * ·) (A - A') B =
      Matrix.kroneckerMap (· * ·) A B - Matrix.kroneckerMap (· * ·) A' B := by
  ext p q; simp [Matrix.kroneckerMap_apply, sub_mul]

theorem OMA.X207w1.kr_sub {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B B' : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.kroneckerMap (· * ·) A (B - B') =
      Matrix.kroneckerMap (· * ·) A B - Matrix.kroneckerMap (· * ·) A B' := by
  ext p q; simp [Matrix.kroneckerMap_apply, mul_sub]

theorem OMA.X207w1.skew_inner {α : Type} [Fintype α] (M : Matrix α α ℂ)
    (hM : ∀ i j, star (M j i) = -M i j) (f₁ f₂ : α → ℂ) :
    OMA.S_mo_256596.stdInner (M.mulVec f₁) f₂ + OMA.S_mo_256596.stdInner f₁ (M.mulVec f₂) = 0 := by
  simp only [OMA.S_mo_256596.stdInner, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => star (f₁ i) * (M i j * f₂ j)), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [hM]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_256596.main := by
  refine ⟨?_, ?_⟩
  · intro g _ _ m n ρV ρW hV hW hVs hWs
    refine ⟨fun x y => ?_, fun x f₁ f₂ => ?_⟩
    · simp only [OMA.X207w1.leib_eq, hV, hW, OMA.X207w1.sub_kr, OMA.X207w1.kr_sub, add_mul, mul_add,
        ← Matrix.mul_kronecker_mul, one_mul, mul_one]
      abel
    · apply OMA.X207w1.skew_inner
      intro p q
      simp only [OMA.S_mo_256596.leibnizMatrix, star_add]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
        simp [h1, h2, eq_comm, hVs, hWs] <;> ring
  · intro g _ _ V _ _ _ ρ hskew U hU
    refine ⟨?_, Submodule.inf_orthogonal_eq_bot U,
      Submodule.sup_orthogonal_of_hasOrthogonalProjection⟩
    intro x v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have h1 := hskew x u v
    rw [hv _ (hU x u hu), zero_add] at h1
    exact h1

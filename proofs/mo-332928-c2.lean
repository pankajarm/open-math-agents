import OMAStatements.S_mo_332928_c2
open OMA.S_mo_332928_c2 FunctionField
open scoped Polynomial nonZeroDivisors Classical

variable {A : Type} [AddCommGroup A] {n : ℕ}

private lemma transform (s : A ≃+ A) (D : Fin n → A) (w : Fin n → ℂ)
    (χ : AddChar A ℂ) (x : A) : hecke s D w χ x = value D w χ * χ (s x) := by
  change (∑ i, w i * χ (s x + D i)) = (∑ i, w i * χ (D i)) * _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddChar.map_add_eq_mul,mul_comm (χ (s x)),mul_assoc]

private lemma geometric [Fintype A] (s : A ≃+ A) (D : Fin n → A) (w : Fin n → ℂ) :
    LinearMap.trace ℂ (A → ℂ) (hecke s D w) =
      ∑ x : A, ∑ i, if s x + D i = x then w i else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ A),Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change (∑ i, w i * (Pi.single x (1 : ℂ) : A → ℂ) (s x + D i)) = _
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero]

private lemma spectral [Fintype A] (s : A ≃+ A) (D : Fin n → A) (w : Fin n → ℂ) :
    LinearMap.trace ℂ (A → ℂ) (hecke s D w) =
      ∑ χ : AddChar A ℂ, if ∀ x, χ (s x) = χ x then value D w χ else 0 := by
  let b := AddChar.complexBasis A
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro χ _
  let ψ := χ.compAddMonoidHom s.toAddMonoidHom
  have h : hecke s D w (b χ) = value D w χ • b ψ := by
    unfold b
    rw [AddChar.complexBasis_apply,AddChar.complexBasis_apply]
    funext x
    exact transform s D w χ x
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,h,map_smul,Finsupp.smul_apply,
    Module.Basis.repr_self_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  have fixed : ψ = χ ↔ ∀ x, χ (s x) = χ x := AddChar.ext_iff
  simp only [fixed]

theorem OMA.solution : type_of% @OMA.S_mo_332928_c2.main := by
  intro k F _ _ _ _ _ _ _ _ e n I w A D s T
  refine ⟨transform s D w,geometric s D w,spectral s D w,?_⟩
  have prin (i : Fin n) : D i = 0 ↔ Submodule.IsPrincipal (I i).val :=
    ClassGroup.mk0_eq_one_iff (I i).property
  unfold value
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,AddChar.sum_apply_eq_ite]
  have card : Fintype.card A = classNumber k F := Fintype.card_additive _
  by_cases h : Submodule.IsPrincipal (I i).val
  · rw [if_pos ((prin i).mpr h),if_pos h,card,mul_comm]
  · rw [if_neg (mt (prin i).mp h),if_neg h,mul_zero,mul_zero]

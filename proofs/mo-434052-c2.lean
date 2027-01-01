import OMAStatements.S_mo_434052_c2
open OMA.S_mo_434052_c2

private lemma compute (X F : Type) [Group F] [Fintype F] : concentrated X F := by
  constructor
  · intro u h
    refine ⟨fun x => u x (fun _ => 1), ?_, ?_⟩
    · intro x v
      have e : v = fun _ => v 0 * 1 := funext fun i => by rw [show i = 0 from Fin.ext (by omega),mul_one]
      exact (congrArg (u x) e).trans (h x (v 0) (fun _ => 1))
    exact fun b hb => funext fun x => (hb x (fun _ => 1)).symm
  intro n u hu hz
  let b : Co X F n := fun x v => (∑ y : F, u x (Fin.cons y v)) / Fintype.card F
  refine ⟨b,?_,?_⟩
  · intro x a v
    unfold b
    apply congrArg (· / (Fintype.card F : ℚ))
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro y
    have e : Fin.cons (α := fun _ : Fin (n+2) => F) (a*y) (fun i => a * v i) =
        (fun j => a * Fin.cons (α := fun _ : Fin (n+2) => F) y v j) := by
      funext j
      cases j using Fin.cases <;> simp
    change u x (Fin.cons y v) = u x (Fin.cons (a * y) (fun i => a * v i))
    rw [e,hu]
  funext x v
  have contract (y : F) :
      (∑ i : Fin (n+2), (-1 : ℚ)^i.val * u x (Fin.cons y (v ∘ i.succAbove))) =
      u x v := by
    have h : D u x (Fin.cons y v) = 0 := by rw [hz]; rfl
    rw [D,Fin.sum_univ_succ] at h
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,Fin.cons_comp_succ,
      Fin.val_succ,pow_succ,mul_neg_one,neg_mul,Finset.sum_neg_distrib,
      Fin.cons_comp_succ_succAbove,← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  have hF : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold D b
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_comm]
  simp_rw [contract]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hF]

theorem OMA.solution : type_of% @OMA.S_mo_434052_c2.main := by
  classical
  intro G X F _ _ _ _ _ _ σ g
  refine ⟨compute _ _,compute _ _,?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X), Module.finrank_pi]
  simp [Matrix.trace,Matrix.diag,Pi.single_apply,
    Fintype.card_subtype,Finset.sum_boole,eq_comm]

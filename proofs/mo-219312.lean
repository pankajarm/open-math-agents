import OMAStatements.S_mo_219312
import Mathlib
-- Credit: @pankajarm

open TensorProduct

lemma OMA.mo219312_eval {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (B : V →ₗ[k] V →ₗ[k] k) (A : Matrix ι ι k) (v : V) :
    OMA.S_mo_219312.contractRight B v (OMA.S_mo_219312.diagTensor b A)
      = ∑ i, (∑ j, A i j * B (b j) v) • b i := by
  unfold OMA.S_mo_219312.diagTensor
  simp only [map_sum, map_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have : OMA.S_mo_219312.contractRight B v (b i ⊗ₜ[k] b j) = B (b j) v • b i := rfl
  rw [this, smul_smul]

lemma OMA.mo219312_Bv {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Module.Basis ι k V) (B : V →ₗ[k] V →ₗ[k] k) (G : Matrix ι ι k)
    (hG : ∀ i j : ι, G i j = B (b i) (b j)) (v : V) (j : ι) :
    B (b j) v = ∑ l, b.repr v l * G j l := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, hG]

theorem OMA.solution : type_of% @OMA.S_mo_219312.main := by
  intro k V ι _ _ _ _ _ b B G hG _ A
  constructor
  · intro h
    have hAG : A * G = 1 := by
      ext i l
      have hl := h (b l)
      rw [OMA.mo219312_eval] at hl
      have := congrArg (fun w => b.repr w i) hl
      simp only [b.repr_sum_self, b.repr_self] at this
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finsupp.single_apply] at this
      simp only [← hG] at this
      rw [this]
      by_cases hil : i = l
      · subst hil; simp
      · simp [hil, Ne.symm hil]
    exact (invOf_eq_left_inv hAG).symm
  · intro hA v
    have hAG : A * G = 1 := by rw [hA]; exact invOf_mul_self G
    rw [OMA.mo219312_eval]
    conv_rhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    simp only [OMA.mo219312_Bv b B G hG v, Finset.mul_sum]
    rw [Finset.sum_comm]
    have := congrFun (congrFun hAG i)
    calc ∑ y, ∑ x, A i x * (b.repr v y * G x y)
        = ∑ y, (A * G) i y * b.repr v y := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ = b.repr v i := by
          rw [hAG]
          simp [Matrix.one_apply]

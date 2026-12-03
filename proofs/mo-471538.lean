import OMAStatements.S_mo_471538
import Mathlib

namespace OMA.W258X

theorem inner_eq (W : Matrix (Fin 2) (Fin 2) ℝ) (i j i' : Fin 2) (z : Fin 2 → ℝ) :
    (fun t : ℝ => ∑ j', (W + t • Matrix.single i j (1 : ℝ)) i' j' * z j') =
      fun t => (∑ j', W i' j' * z j') + t * ∑ j', Matrix.single i j (1 : ℝ) i' j' * z j' := by
  funext t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem term_deriv (σ : ℝ → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) (i j i' : Fin 2)
    (z : Fin 2 → ℝ) (yv : ℝ) (hσ : DifferentiableAt ℝ σ (∑ j', W i' j' * z j')) :
    HasDerivAt (fun t : ℝ => (OMA.S_mo_471538.network σ (W + t • Matrix.single i j 1) z i' - yv) ^ 2)
      (2 * (OMA.S_mo_471538.network σ W z i' - yv) ^ 1 *
        (deriv σ (∑ j', W i' j' * z j') * (∑ j', Matrix.single i j (1 : ℝ) i' j' * z j'))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ∑ j', (W + t • Matrix.single i j (1 : ℝ)) i' j' * z j')
      (∑ j', Matrix.single i j (1 : ℝ) i' j' * z j') 0 := by
    rw [inner_eq]
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (∑ j', Matrix.single i j (1 : ℝ) i' j' * z j')).const_add
      (∑ j', W i' j' * z j')
    simpa using this
  have h0 : (∑ j', (W + (0 : ℝ) • Matrix.single i j (1 : ℝ)) i' j' * z j') = ∑ j', W i' j' * z j' := by
    simp
  have h2 : HasDerivAt (fun t : ℝ => σ (∑ j', (W + t • Matrix.single i j (1 : ℝ)) i' j' * z j'))
      (deriv σ (∑ j', W i' j' * z j') * (∑ j', Matrix.single i j (1 : ℝ) i' j' * z j')) 0 := by
    have hσ' : HasDerivAt σ (deriv σ (∑ j', W i' j' * z j'))
        (∑ j', (W + (0 : ℝ) • Matrix.single i j (1 : ℝ)) i' j' * z j') := by
      rw [h0]; exact hσ.hasDerivAt
    exact hσ'.comp (0 : ℝ) h1
  have h3 := (h2.sub_const yv).pow 2
  have h4 : OMA.S_mo_471538.network σ W z i' =
      σ (∑ j', (W + (0 : ℝ) • Matrix.single i j (1 : ℝ)) i' j' * z j') := by
    rw [h0]; rfl
  rw [h4]
  convert h3 using 1
  all_goals rfl

end OMA.W258X

open OMA.W258X in
theorem OMA.solution : type_of% @OMA.S_mo_471538.main := by
  intro n σ x y W η hσ z i
  have hG : ∀ i j, OMA.S_mo_471538.lossGradient σ x y W i j =
      ∑ r, 2 * (OMA.S_mo_471538.network σ W (x r) i - y r i) *
        deriv σ (∑ k, W i k * x r k) * x r j := by
    intro i j
    have hd : HasDerivAt (fun t : ℝ => OMA.S_mo_471538.loss σ x y (W + t • Matrix.single i j 1))
        (∑ r, ∑ i', 2 * (OMA.S_mo_471538.network σ W (x r) i' - y r i') ^ 1 *
          (deriv σ (∑ j', W i' j' * x r j') *
            (∑ j', Matrix.single i j (1 : ℝ) i' j' * x r j'))) 0 := by
      unfold OMA.S_mo_471538.loss
      apply HasDerivAt.fun_sum
      intro r _
      apply HasDerivAt.fun_sum
      intro i' _
      exact term_deriv σ W i j i' (x r) (y r i') (hσ r i')
    unfold OMA.S_mo_471538.lossGradient
    rw [hd.deriv]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply]
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  unfold OMA.S_mo_471538.network
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.sub_apply, Matrix.smul_apply, hG, smul_eq_mul]
  rfl

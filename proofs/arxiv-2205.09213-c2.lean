import OMAStatements.S_arxiv_2205_09213_c2
import Mathlib

namespace WF03e

lemma energy_expand {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (r y : Fin N → ℝ) :
    OMA.S_arxiv_2205_09213_c2.energy B r y =
      (1 / 2) * ∑ i, ∑ j, y i * (B i j * y j) - ∑ i, r i * y i := by
  unfold OMA.S_arxiv_2205_09213_c2.energy
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

end WF03e

open WF03e in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_09213_c2.main := by
  intro N B r x hB hx hpos
  set d : ℝ → Fin N → ℝ := fun t i => x t i * (r i - B.mulVec (x t) i) with hd
  have hcomp : ∀ t i, HasDerivAt (fun s => x s i) (d t i) t := fun t i =>
    (hasDerivAt_pi.1 (hx t)) i
  have hderiv : ∀ t, HasDerivAt (fun s => OMA.S_arxiv_2205_09213_c2.energy B r (x s))
      (-∑ i, x t i * (r i - B.mulVec (x t) i) ^ 2) t := by
    intro t
    simp only [energy_expand]
    have h1 : HasDerivAt (fun s => ∑ i, ∑ j, x s i * (B i j * x s j))
        (∑ i, ∑ j, (d t i * (B i j * x t j) + x t i * (B i j * d t j))) t := by
      apply HasDerivAt.fun_sum; intro i _
      apply HasDerivAt.fun_sum; intro j _
      exact (hcomp t i).mul ((hcomp t j).const_mul (B i j))
    have h2 : HasDerivAt (fun s => ∑ i, r i * x s i) (∑ i, r i * d t i) t := by
      apply HasDerivAt.fun_sum; intro i _
      exact (hcomp t i).const_mul (r i)
    refine ((h1.const_mul (1 / 2)).fun_sub h2).congr_deriv ?_
    have sym : ∑ i, ∑ j, x t i * (B i j * d t j) = ∑ i, ∑ j, d t i * (B i j * x t j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hB.apply i j]; ring
    have hBx : ∀ i, B.mulVec (x t) i = ∑ j, B i j * x t j := fun i => rfl
    simp only [Finset.sum_add_distrib, sym]
    have e : ∀ i, ∑ j, d t i * (B i j * x t j) = d t i * B.mulVec (x t) i := by
      intro i; rw [hBx, Finset.mul_sum]
    simp only [e, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← two_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hd]
    ring
  refine ⟨hderiv, ?_⟩
  apply antitone_of_deriv_nonpos
  · exact fun t => (hderiv t).differentiableAt
  · intro t
    rw [(hderiv t).deriv]
    have : 0 ≤ ∑ i, x t i * (r i - B.mulVec (x t) i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hpos t i) (sq_nonneg _))
    linarith

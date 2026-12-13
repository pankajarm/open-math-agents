import OMAStatements.S_mo_214734
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_214734

theorem aux_inner {d : ℕ} (F V : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ)
    (hF : ∀ y : Fin d → ℝ, deriv (fun τ => F y τ) t = -V y t * Real.sqrt (gradSq F y t))
    (hn : ∀ y : Fin d → ℝ, gradSq F y t = 1) (i : Fin d) :
    partialSpace (fun y => deriv (fun τ => F y τ) t) x i =
      - partialSpace (fun y => V y t) x i := by
  have h : (fun y => deriv (fun τ => F y τ) t) = fun y => - V y t := by
    funext y; rw [hF y, hn y]; simp
  rw [h]
  unfold partialSpace
  exact deriv.neg

theorem aux_hasDeriv {d : ℕ} (F V : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ)
    (hF : ∀ y : Fin d → ℝ, deriv (fun τ => F y τ) t = -V y t * Real.sqrt (gradSq F y t))
    (hn : ∀ y : Fin d → ℝ, gradSq F y t = 1)
    (hd : ∀ i : Fin d,
        HasDerivAt (fun τ => partialSpace (fun y => F y τ) x i)
          (partialSpace (fun y => deriv (fun τ => F y τ) t) x i) t) :
    HasDerivAt (fun τ => (1 / 2 : ℝ) * gradSq F x τ)
        (- ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i) t := by
  have hs : HasDerivAt (fun τ => ∑ i : Fin d, (partialSpace (fun y => F y τ) x i) ^ 2)
      (∑ i : Fin d, ((2 : ℕ) : ℝ) * (partialSpace (fun y => F y t) x i) ^ (2 - 1) *
        partialSpace (fun y => deriv (fun τ => F y τ) t) x i) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hd i).fun_pow 2)
  have h2 := hs.const_mul (1 / 2 : ℝ)
  unfold gradSq
  refine h2.congr_deriv ?_
  simp only [aux_inner F V x t hF hn, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast; ring

theorem aux_all :
    ∀ {d : ℕ} (F V : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ),
      (∀ y : Fin d → ℝ, deriv (fun τ => F y τ) t = -V y t * Real.sqrt (gradSq F y t)) →
      (∀ y : Fin d → ℝ, gradSq F y t = 1) →
      (∀ i : Fin d,
        HasDerivAt (fun τ => partialSpace (fun y => F y τ) x i)
          (partialSpace (fun y => deriv (fun τ => F y τ) t) x i) t) →
      (∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ => V (Function.update x i s) t) (x i)) →
      HasDerivAt (fun τ => (1 / 2 : ℝ) * gradSq F x τ)
        (- ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i) t ∧
      (deriv (fun τ => (1 / 2 : ℝ) * gradSq F x τ) t = 0 ↔
        ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i = 0) := by
  intro d F V x t hF hn hd _
  have h := aux_hasDeriv F V x t hF hn hd
  refine ⟨h, ?_⟩
  rw [h.deriv, neg_eq_zero]

end OMA.S_mo_214734

theorem OMA.solution : type_of% @OMA.S_mo_214734.main := OMA.S_mo_214734.aux_all

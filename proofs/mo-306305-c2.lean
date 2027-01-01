import OMAStatements.S_mo_306305_c2
import Mathlib

namespace Normal306305

open OMA.S_mo_306305_c2 Polynomial

/-- the line parametrisation `t ↦ [1 : t : 0]` as a vector of polynomials. -/
noncomputable def q (K : Type) [Field K] : Fin 3 → K[X] := ![1, X, 0]

theorem q_deg (K : Type) [Field K] (j : Fin 3) : (q K j).natDegree ≤ 1 := by
  fin_cases j <;> simp [q]

theorem restrict_deg {K : Type} [Field K] (f : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval (q K) f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro j _
  refine Polynomial.natDegree_pow_le.trans ?_
  have := q_deg K j
  nlinarith

theorem restrict_eval {K : Type} [Field K] (f : MvPolynomial (Fin 3) K) (a : K) :
    (MvPolynomial.aeval (q K) f).eval a = MvPolynomial.eval (linePt a) f := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rw [← MvPolynomial.aeval_eq_eval]
  congr 1
  congr 1
  funext j
  fin_cases j <;> simp [q, linePt]

end Normal306305

open OMA.S_mo_306305_c2 Normal306305 in
theorem OMA.solution : type_of% @OMA.S_mo_306305_c2.main := by
  intro K _ s d t ht hds
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    have := congrFun h 0
    simp [linePt] at this
  · intro i j hij a h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [linePt] at h0 h1
    subst h0
    rw [one_mul] at h1
    exact hij (ht h1)
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro f hf hall
    set g := MvPolynomial.aeval (q K) f
    have hdeg : g.natDegree < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      have : g.natDegree ≤ d := (restrict_deg f).trans hf.totalDegree_le
      omega
    have hinj : Function.Injective (fun i : Fin k => t i.succ) := by
      intro a b h
      exact Fin.succ_injective _ (ht h)
    have hroots : ∀ i : Fin k, g.eval (t i.succ) = 0 := by
      intro i
      rw [restrict_eval, hall i.succ]
      simp [Fin.succ_ne_zero]
    have hg : g = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g hinj hroots hdeg
    have h0 := hall 0
    rw [← restrict_eval] at h0
    change g.eval (t 0) = _ at h0
    rw [hg] at h0
    simp at h0

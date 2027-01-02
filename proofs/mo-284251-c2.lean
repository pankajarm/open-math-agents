import OMAStatements.S_mo_284251_c2
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_mo_284251_c2

namespace PascalTruncation

private theorem support (display : Bool) (r c : Index) (hn : entry display r c ≠ 0) :
    possible display r c := by
  have hk : c.1 ≤ r.1 := by
    by_contra h
    exact hn (by simp [entry, h])
  refine ⟨hk, ?_⟩
  cases display
  · have hd : r.1 - c.1 ≤ r.2 := by
      by_contra h
      exact hn (by simp [entry, hk, h])
    have hc : c.2 ≤ r.2 - (r.1 - c.1) := by
      by_contra h
      exact hn (by simp [entry, hk, hd, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)])
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have hd : r.1 - c.1 ≤ c.2 := by
      by_contra h
      exact hn (by simp [entry, hk, h])
    have hc : c.2 - (r.1 - c.1) ≤ r.2 := by
      by_contra h
      exact hn (by simp [entry, hk, hd, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)])
    simp only [↓reduceIte]
    omega

private theorem cover (display : Bool) (R C U V : Finset Index)
    (h : ∀ r ∈ R, ∀ c ∈ C, possible display r c → r ∈ U ∨ c ∈ V) :
    RankLE display R C (U.card + V.card) := by
  let u : Index → Index ⊕ Index → ℚ :=
    fun r => Sum.elim (fun i => if r = i then 1 else 0)
      (fun j => if r ∈ U then 0 else entry display r j)
  let v : Index ⊕ Index → Index → ℚ :=
    Sum.elim (fun i c => entry display i c) (fun j c => if c = j then 1 else 0)
  refine ⟨Index ⊕ Index, U.disjSum V, u, v, (Finset.card_disjSum U V).le, ?_⟩
  intro r hr c hc
  rw [Finset.sum_disjSum]
  simp only [u, v, Sum.elim_inl, Sum.elim_inr, ite_mul, mul_ite, zero_mul, one_mul,
    mul_zero, mul_one, Finset.sum_ite_eq]
  by_cases hu : r ∈ U
  · simp [hu]
  by_cases hv : c ∈ V
  · simp [hu, hv]
  have h0 : entry display r c = 0 := by
    by_contra hn
    exact (h r hr c hc (support display r c hn)).elim hu hv
  simp [h0, hu, hv]

end PascalTruncation

open PascalTruncation

theorem OMA.solution : type_of% @OMA.S_mo_284251_c2.main := by
  intro display R C
  refine ⟨cover display R C, ?_⟩
  intro a b
  apply cover
  intro r hr c hc hp
  simp only [Finset.mem_filter, hr, hc, true_and]
  unfold possible at hp
  cases display <;> simp at hp <;> omega

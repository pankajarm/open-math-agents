import OMAStatements.S_mo_268538_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open OMA.S_mo_268538_c2

variable {n m : ℕ} {K : Type} [Field K]

private theorem central {a : Fin n → K} (ha : Function.Injective a)
    (r : Fin n → K) : numerator a r = 0 ↔ r = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (a i)
    change (∑ t, r t * ∏ j ∈ Finset.univ.erase t, (a i - a j)) = 0 at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hi
    · have nz : (∏ j ∈ Finset.univ.erase i, (a i - a j)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        exact sub_ne_zero.mpr (fun eq => (Finset.mem_erase.mp hj).1 (ha eq).symm)
      exact (mul_eq_zero.mp hi).resolve_right nz
    intro t _ ht
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ht,Finset.mem_univ _⟩)
        (by simp),mul_zero]
  rintro rfl
  funext x
  simp [numerator]

private theorem separate {tail : Fin n → Fin m} (h : Function.Injective tail)
    {r : Fin n → K} (hr : balanced tail r) : r = 0 := by
  funext i
  simpa [h.eq_iff] using hr (tail i)

private theorem pair {tail : Fin n → Fin m} {i j : Fin n} (h : tail i = tail j)
    (t : Fin m) :
    (∑ k : Fin n, if tail k = t then
      ((if k=i then 1 else 0) - (if k=j then 1 else 0) : K) else 0) = 0 := by
  have dist (k : Fin n) :
      (if tail k = t then ((if k=i then 1 else 0) - (if k=j then 1 else 0) : K) else 0) =
      (if k=i then (if tail i = t then (1:K) else 0) else 0) -
        (if k=j then (if tail j = t then (1:K) else 0) else 0) := by
    by_cases hi : k = i
    · subst k
      by_cases hj : i = j <;> by_cases hi : tail i = t <;> simp_all
    by_cases hj : k = j
    · subst k
      by_cases hj : tail j = t <;> simp [hi,hj]
    simp [hi,hj]
  simp only [dist,Finset.sum_sub_distrib]
  simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_268538_c2.main := by
  intro n m K _ a tail hn ha ht
  refine ⟨?_,?_,?_,?_,central ha,?_,?_⟩
  · rintro (_|t)
    · simp [selfInt]; omega
    obtain ⟨i,hi⟩ := ht t
    have h : 0 < (Finset.univ.filter fun j => tail j = t).card :=
      Finset.card_pos.mpr ⟨i,by simp [hi]⟩
    simp only [selfInt]
    omega
  · rintro (_|t) h
    · simp [selfInt]; omega
    · simp [genus] at h
  · simp only [genus,selfInt]; omega
  · intro r hr
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => hr t)
    rw [Finset.sum_comm] at h
    simpa using h
  · intro h r hr
    exact (central ha r).mpr (separate h hr)
  constructor
  · rintro ⟨r,b,hr,hne,_⟩ h
    exact hne ((central ha r).mpr (separate h hr))
  intro h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  let r := fun k : Fin n => ((if k=i then 1 else 0) - (if k=j then 1 else 0) : K)
  refine ⟨r,fun _ => 1,pair e,?_,fun t => .inl one_ne_zero⟩
  intro hzero
  have := congrFun ((central ha r).mp hzero) i
  simp [r,ne] at this

import OMAStatements.S_mo_420306_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_420306_c2

theorem OMA.solution : type_of% @OMA.S_mo_420306_c2.main := by
  intro K I A B k fi ni decI a ma b mb F T m s nz formula
  let spot (i : I) (c : K) : A := F.symm (fun j => if i = j then c / m i else 0)
  have eval (i : I) (c : K) : T (s (spot i c)) = c := by
    rw [formula]
    simp [spot, mul_ite]
    rw [mul_comm, div_mul_cancel₀ _ (nz i)]
  constructor
  · intro y
    obtain ⟨i⟩ := ni
    refine ⟨spot i (T y), T.injective ?_⟩
    exact eval i _
  · constructor
    · intro inj
      constructor
      intro i j
      by_contra h
      have eq : spot i 1 = spot j 1 := inj (T.injective ((eval i 1).trans (eval j 1).symm))
      have bad := congrArg (fun x => F x i) eq
      simp [spot, Ne.symm h, nz] at bad
    · intro sub x y he
      apply F.injective
      funext i
      have hh := congrArg T he
      rw [formula, formula] at hh
      have single (z : A) : (∑ j, m j * F z j) = m i * F z i := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro j _ hji
        exact (hji (sub.elim j i)).elim
      rw [single, single] at hh
      exact mul_left_cancel₀ (nz i) hh

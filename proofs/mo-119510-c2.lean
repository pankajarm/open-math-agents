import OMAStatements.S_mo_119510_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open OMA.S_mo_119510_c2

theorem OMA.solution : type_of% @OMA.S_mo_119510_c2.main := by
  intro M O f _ _ N d J m n S H P hPS hND hUp
  have base (e : Fix (lifted O f)) : f e.val.1 = e.val.1 :=
    congrArg (fun u : Disk O => u.1) e.property
  let E : Fix f ≃ Fix (lifted O f) :=
    { toFun := fun x => ⟨sectionAt O x.val, congrArg (sectionAt O) x.property⟩
      invFun := fun e => ⟨e.val.1, base e⟩
      left_inv := fun x => rfl
      right_inv := fun e => by
        apply Subtype.ext
        change sectionAt O e.val.1 = e.val
        have hh : sectionAt O (f e.val.1) = e.val := e.property
        rw [base e] at hh
        exact hh }
  have determinant (x : M) :
      det (N+1) (displacement (normal (J x))) = det N (displacement (J x)) := by
    rw [det, Finset.sum_eq_single (0 : Fin (N+1))]
    · have minor : (fun r c : Fin N =>
          displacement (normal (J x)) r.succ ((0 : Fin (N+1)).succAbove c)) =
          displacement (J x) := by
        funext r c
        simp [displacement, normal]
      rw [minor]
      simp [displacement, normal]
    · intro j _ hj
      simp [displacement, normal, Ne.symm hj]
    · simp
  have tr : lef (upstairs S H P) = lef H := by
    unfold lef
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    unfold upstairs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, H k i j * (∑ b, P k j b * S k b i) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by simp [hPS]
  refine ⟨⟨E,fun x => rfl⟩,determinant,tr,?_⟩
  have hup := hUp (by
    intro e
    rw [determinant]
    exact hND ⟨e.val.1,base e⟩)
  refine Eq.trans ?_ (hup.trans tr)
  apply Fintype.sum_equiv E
  intro x
  change indexAt (J x.val) = indexAt (normal (J x.val))
  unfold indexAt
  rw [determinant]

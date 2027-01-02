import OMAStatements.S_arxiv_2002_05861_c2
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2002_05861_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05861_c2.main := by
  rintro u a b ⟨I,fi,d,c,N,hd,hu⟩
  let v := fun n : ℕ => (a*n+b) * u n
  let w := fun n : ℕ => (∑ i, c i * v (n+d i)) - v n
  let r := fun i => c i * (a*(d i : ℚ))
  have form (n : ℕ) (hn : N ≤ n) : w n = ∑ i, r i * u (n+d i) := by
    unfold w v
    rw [hu n hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold r
    rw [Nat.cast_add]
    ring
  have wr (n : ℕ) (hn : N ≤ n) : w n = ∑ i, c i * w (n+d i) := by
    rw [form n hn]
    calc
      _ = ∑ j, ∑ i, r j * (c i * u (n+d j+d i)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, ← hu (n+d j) (by omega)]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [form _ (by omega), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.add_right_comm n (d j)]
        ring
  let D : I ⊕ I × I → ℕ := Sum.elim d (fun t => d t.1 + d t.2)
  let C : I ⊕ I × I → ℚ := Sum.elim (fun i => 2*c i) (fun t => -(c t.1*c t.2))
  refine ⟨I ⊕ I × I, inferInstance, D, C, N, ?_, ?_⟩
  · rintro (i|⟨i,j⟩)
    · exact hd i
    · exact Nat.add_pos_left (hd i) _
  intro n hn
  change v n = ∑ i, C i * v (n+D i)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have eq := wr n hn
  unfold w at eq
  apply sub_eq_zero.mp
  calc
    _ = ((∑ i, c i * ((∑ j, c j * v (n+d i+d j)) - v (n+d i))) -
      ((∑ i, c i * v (n+d i)) - v n)) := by
        simp only [C,D,Sum.elim_inl,Sum.elim_inr, mul_sub, Finset.sum_sub_distrib,
          neg_mul, Finset.sum_neg_distrib, mul_assoc, Nat.add_assoc, ← Finset.mul_sum]
        ring
    _ = 0 := sub_eq_zero.mpr eq.symm

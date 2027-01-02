import OMAStatements.S_mo_460951_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_460951_c2

theorem OMA.solution : type_of% @OMA.S_mo_460951_c2.main := by
  constructor
  · intro V I _ _ d m a w h τ hh rank flip sym
    have total : (∑ i, mass d m i) = (∑ v, d v) * h := by
      unfold mass
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, rank, Finset.sum_mul]
    have reflection :
        (∑ i, a i * mass d m i) = w * ((∑ v, d v) * h) - ∑ i, a i * mass d m i := by
      calc
        _ = ∑ i, a (τ i) * mass d m (τ i) :=
          (Equiv.sum_comp τ (fun i => a i * mass d m i)).symm
        _ = _ := by
          simp_rw [flip, sym, sub_mul]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, total]
    have regroup : (∑ v, d v * mean h a m v) = (∑ i, a i * mass d m i) / h := by
      unfold mean mass
      simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (d _) (a _)]
    rw [regroup, div_eq_iff hh]
    linarith
  · intro V _ d r h hh
    have ave (v : V) :
        mean h (fun b : Bool => if b then 1 else 0) (twoStep h r) v = r v / h := by
      simp [mean, Fintype.sum_bool, twoStep]
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [ave, ← mul_div_assoc, ← Finset.sum_div]
      rw [div_eq_iff hh]
      congr 1
      ring
    · have hi : mass d (twoStep h r) true = ∑ v, d v * r v := by simp [mass, twoStep]
      have lo : mass d (twoStep h r) false = (∑ v, d v) * h - ∑ v, d v * r v := by
        simp [mass, twoStep, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hi, lo]
      constructor <;> intro hx <;> linarith
    · intro hd hr
      simp_rw [hr, mul_zero, Finset.sum_const_zero]
      exact Ne.symm (div_ne_zero (mul_ne_zero hd hh) (by norm_num))

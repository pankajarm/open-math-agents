import OMAStatements.S_arxiv_2308_08034_c2
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open OMA.S_arxiv_2308_08034_c2 Finset

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08034_c2.main := by
  classical
  intro I _ A w m L hm ha hs hw he hl hcase
  constructor
  · rcases hcase with h0 | ⟨_,i,hi⟩
    · refine ⟨0,2,fun _ => 1,?_⟩
      simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
      omega
    · refine ⟨0,2,fun j => 1 + if i = j then 1 else 0,?_⟩
      simp [mul_add, sum_add_distrib, hi]
      all_goals omega
  rintro r hr ⟨odd,sep⟩ ⟨a,e,c,hdeg,hval⟩
  have bound : r ≤ m := by
    by_contra fail
    have en : e ≠ 0 := by
      intro h
      rw [h,mul_zero] at hdeg
      omega
    have small : e < 6 := by
      by_contra h
      have := Nat.mul_le_mul_left r (show 6 ≤ e by omega)
      omega
    have evenSum : 2 ∣ ∑ i, w i * c i :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hw i) _
    have lead : e = 1 ∨ e = 3 ∨ e = 5 → A ≤ A*a := by
      intro h
      have pos : 1 ≤ a := by
        by_contra h0
        rw [show a=0 by omega,mul_zero] at hdeg
        rcases h with h|h|h <;> rw [h] at hdeg <;> omega
      simpa using Nat.mul_le_mul_left A pos
    have vals : e = 1 ∨ e = 2 ∨ e = 4 := by
      by_contra h
      have := lead (by omega)
      have := Nat.mul_le_mul_left r (show 3 ≤ e by omega)
      omega
    have cp : ∀ i, 1 ≤ c i := by
      intro i
      by_contra h
      obtain ⟨p,hp,hj,hn⟩ := sep i
      have base : p ∣ A*a + ∑ j, w j * c j := by
        refine dvd_add (dvd_mul_of_dvd_left hp _) (Finset.dvd_sum ?_)
        intro j _
        by_cases eq : j = i
        · simp [eq,show c i = 0 by omega]
        exact dvd_mul_of_dvd_left (hj j eq) _
      have he' : p ∣ r*e :=
        (Nat.dvd_add_iff_right base).mpr (by rw [hdeg]; exact dvd_mul_of_dvd_right hp 2)
      exact hn (dvd_trans he' (Nat.mul_dvd_mul_left r (by
        rcases vals with v|v|v <;> rw [v] <;> decide)))
    have ht : (∑ i, w i * c i) = (∑ i, w i) + ∑ i, w i * (c i - 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      have h := congrArg (fun t => w i * t) (show 1+(c i-1)=c i by have := cp i; omega)
      simpa [mul_add] using h.symm
    rw [ht] at hdeg
    have et : e = 2 := by
      rcases vals with v|v|v
      · have := lead (Or.inl v)
        rw [v] at hdeg
        omega
      · exact v
      · rw [v] at hdeg
        omega
    rw [et] at hdeg
    rcases hcase with hz | ⟨hfour,i,hi⟩
    · omega
    have az : a = 0 := by
      by_contra h
      have := Nat.mul_le_mul_left A (show 1 ≤ a by omega)
      omega
    rw [az,mul_zero] at hdeg
    by_cases hc : ∀ i, c i = 1
    · simp [hc] at hdeg
      omega
    push Not at hc
    obtain ⟨j,hj⟩ := hc
    have hmin : L ≤ ∑ k, w k * (c k - 1) := by
      refine (hl j).trans (le_trans ?_ (Finset.single_le_sum
        (f := fun k => w k * (c k - 1)) (fun k _ => Nat.zero_le _) (mem_univ j)))
      simpa using Nat.mul_le_mul_left (w j) (show 1 ≤ c j - 1 by have := cp j; omega)
    omega
  refine ⟨bound,?_⟩
  intro D hD
  exact one_div_le_one_div_of_le (mul_pos hD (by exact_mod_cast hr))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast bound) hD.le)

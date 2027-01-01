import OMAStatements.S_arxiv_1903_00610_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1903_00610_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_00610_c2.main := by
  intro C hC n c d mu deg mult e hn hd hdeg hm adj he low
  have bound : ∀ t, (n : ℝ) * (e * mult t) ≤ ((n : ℝ) + 1 - excess d) * deg t := by
    intro t
    rw [← adj t]
    calc
      _ = ∑ _i : Fin n, e * mult t := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => low t i
  refine ⟨bound, ?_, ?_⟩
  · obtain ⟨t⟩ := hC
    have b := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) (mul_pos he (hm t))) (bound t)
    have f : (0 : ℝ) < (n : ℝ) + 1 - excess d :=
      pos_of_mul_pos_left b (hdeg t).le
    have g : (excess d : ℝ) < (n : ℝ) + 1 := sub_pos.mp f
    exact_mod_cast g
  intro t hline integral high j
  obtain ⟨a,ha⟩ := high
  have one : ∀ i, 1 ≤ mu t i := by
    intro i
    obtain ⟨z,hz⟩ := integral i
    have hpos := lt_of_lt_of_le (mul_pos he (hm t)) (low t i)
    rw [hz] at hpos ⊢
    have h : 0 < z := by exact_mod_cast hpos
    have h' : 1 ≤ z := by omega
    exact_mod_cast h'
  have line : (n : ℝ) + 1 ≤ ∑ i, mu t i := by
    calc
      _ = ∑ i : Fin n, ((1 : ℝ) + if i = a then 1 else 0) := by
        simp [Finset.sum_add_distrib]
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
        · simp
        · intro b _ h; simp [h]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i = a
        · subst i; norm_num; exact ha
        · simpa [h] using one i
  rw [adj t,hline,mul_one] at line
  have hle : (excess d : ℝ) ≤ 0 := by linarith
  have hz : excess d ≤ 0 := by exact_mod_cast hle
  have hj : d j - 1 ≤ excess d :=
    Finset.single_le_sum (f := fun i => d i - 1) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have hp := hd j
  omega

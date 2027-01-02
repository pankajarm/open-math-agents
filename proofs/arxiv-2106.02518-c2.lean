import OMAStatements.S_arxiv_2106_02518_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2106_02518_c2 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02518_c2.main := by
  classical
  intro I K _ _ m d S hout hin
  let w : I → I → ℝ := fun i j => (m i j : ℝ) * d i * d j
  have hn (i j : I) : 0 ≤ w i j := by unfold w; positivity
  have hw (i : I) (hi : i ∈ S) (j : I) (hj : j ∉ S) : w i j = 0 := by
    by_cases h : d i = 0
    · simp [w,h]
    by_cases k : d j = 0
    · simp [w,k]
    simp [w, hout i hi j hj (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero k)]
  have ht : (∑ i ∈ S, selfWeight m d i * d i) = ∑ i ∈ S, ∑ j ∈ Sᶜ, w j i := by
    have h (i : I) (hi : i ∈ S) :
        selfWeight m d i * d i =
          ((∑ j ∈ S, w j i) - ∑ j ∈ S, w i j) + ∑ j ∈ Sᶜ, w j i := by
      unfold selfWeight
      rw [sum_mul, ← sum_add_sum_compl S, ← sum_sub_distrib]
      congr 1
      · apply sum_congr rfl
        intro j _
        unfold w
        ring
      · apply sum_congr rfl
        intro j hj
        have t := hw i hi j (mem_compl.mp hj)
        unfold w at *
        linarith only [t]
    rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, sum_comm (s := S) (t := S),
      sub_self, zero_add]
  have hpos : 1 ≤ ∑ i ∈ S, selfWeight m d i * d i := by
    obtain ⟨i, hi, j, hj, di, dj, hji⟩ := hin
    rw [ht]
    calc
      (1:ℝ) ≤ w j i := by
        unfold w
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hji dj) di))
      _ ≤ ∑ k ∈ Sᶜ, w k i := single_le_sum (fun k _ => hn k i) (mem_compl.mpr hj)
      _ ≤ _ := single_le_sum (fun k _ => sum_nonneg (fun j _ => hn j k)) hi
  refine ⟨hpos, ?_⟩
  intro θ _ hθ ρ
  constructor
  · intro i hi j hj a v
    by_cases h : d i = 0
    · have hv : v = 0 := by funext t; have := t.isLt; omega
      rw [hv, map_zero]
    by_cases k : d j = 0
    · funext t
      have := t.isLt
      omega
    have := hout i hi j hj (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero k)
    exact False.elim ((Nat.not_lt_zero a.val) (this ▸ a.isLt))
  · have hdiff : (∑ i ∈ S, selfWeight m d i * d i) - (∑ i ∈ S, θ i * d i) ≤
        ∑ i ∈ S, |θ i - selfWeight m d i| * d i := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      rw [← sub_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith only [hdiff, hθ, hpos]

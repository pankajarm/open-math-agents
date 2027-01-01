import OMAStatements.S_mo_456216_c2
import Mathlib

namespace MO456216C2
open OMA.S_mo_456216_c2

theorem iter_zero (n k : ℕ) :
    ((shiftCap n)^[k] ⟨0, by norm_num, by norm_num⟩).1 = min ((k : ℝ) / (n + 1)) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftCap]
    simp only [ih]
    have hn : (0 : ℝ) < n + 1 := by positivity
    push_cast
    rcases le_total ((k : ℝ) / (n + 1)) 1 with h | h
    · rw [min_eq_left h, add_div]
    · rw [min_eq_right h]
      have : (1 : ℝ) ≤ (k + 1) / (n + 1) := by
        rw [add_div]; have : (0:ℝ) ≤ 1 / (n+1) := by positivity
        linarith
      rw [min_eq_right (by linarith [show (0:ℝ) ≤ 1/(n+1) by positivity]), min_eq_right this]

end MO456216C2

open OMA.S_mo_456216_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_456216_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ f g x
    unfold iterDist
    refine le_trans ?_ (le_iSup _ x)
    exact le_trans (by simp) (le_iSup _ 1)
  · intro n
    unfold shiftCap
    fun_prop
  · intro n x
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [shiftCap]
    have h1 := x.2.2
    have hp : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    rw [abs_le]
    constructor
    · rcases le_total (x.1 + 1 / (n + 1)) 1 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · have := min_le_left (x.1 + 1 / (n + 1)) 1
      linarith
  · intro n
    apply le_antisymm
    · unfold iterDist
      refine iSup_le fun x => iSup_le fun k => ?_
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      have a1 := ((shiftCap n)^[k] x).2.1
      have a2 := ((shiftCap n)^[k] x).2.2
      have b1 := ((id : Set.Icc (0:ℝ) 1 → _)^[k] x).2.1
      have b2 := ((id : Set.Icc (0:ℝ) 1 → _)^[k] x).2.2
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le]; constructor <;> linarith
    · unfold iterDist
      refine le_trans ?_ (le_iSup _ (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0:ℝ) 1))
      refine le_trans ?_ (le_iSup _ (n + 1))
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq, MO456216C2.iter_zero]
      simp only [Function.iterate_id, id_eq]
      have hn : (0 : ℝ) < n + 1 := by positivity
      push_cast
      rw [div_self hn.ne', min_self]
      simp

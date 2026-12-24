import OMAStatements.S_mo_293141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293141.main := by
  intro n M hn H
  have key : ∀ p : ℝ, 0 ≤ p → (OMA.S_mo_293141.Above M p ↔ 2 * ((n : ℝ)-1) ≤ p) := by
    intro p hp
    constructor
    · intro hA
      by_contra hlt
      push Not at hlt
      set q := (p + 2 * ((n : ℝ)-1))/2 with hq
      have hpq : p < q := by rw [hq]; linarith
      have hq0 : 0 < q := lt_of_le_of_lt hp hpq
      have hr : 0 < (n : ℝ)-1-q/2 := by rw [hq]; linarith
      obtain ⟨c, C, hc, h⟩ := H q hq0 (((n : ℝ)-1-q/2)/2) (by linarith)
      have hs := hA q hpq
      have ht := hs.tendsto_atTop_zero
      have : ∀ k : ℕ, c ≤ M q k := by
        intro k
        refine le_trans ?_ (h k).1
        have : (1:ℝ) ≤ Real.exp (k * ((n : ℝ)-1-q/2-((n : ℝ)-1-q/2)/2)) := by
          apply Real.one_le_exp
          apply mul_nonneg (Nat.cast_nonneg k)
          linarith
        nlinarith
      have := ge_of_tendsto' ht this
      linarith
    · intro hle q hpq
      have hq0 : 0 < q := lt_of_le_of_lt hp hpq
      have hr : (n : ℝ)-1-q/2 < 0 := by linarith
      obtain ⟨c, C, hc, h⟩ := H q hq0 (-((n : ℝ)-1-q/2)/2) (by linarith)
      have hg : Summable (fun k : ℕ => C * Real.exp (k * (((n : ℝ)-1-q/2) + -((n : ℝ)-1-q/2)/2))) := by
        apply Summable.mul_left
        apply Real.summable_exp_nat_mul_iff.mpr
        linarith
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => (h k).2) hg
      exact le_trans (mul_nonneg hc.le (Real.exp_pos _).le) (h k).1
  refine ⟨key, ?_⟩
  rw [key 2 (by norm_num)]
  constructor
  · intro h
    have : (n:ℝ) ≤ 2 := by linarith
    have : n ≤ 2 := by exact_mod_cast this
    omega
  · intro h
    subst h
    norm_num

import OMAStatements.S_mo_283370_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_283370_c2

theorem OMA.solution : type_of% @OMA.S_mo_283370_c2.main := by
  intro I W F h c hp fits zero top strict shift i j n
  have nonneg (m : ℕ) : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hp.le
  have bound (l : I) (x : ℝ) (hx : 0 ≤ x) (hw : x ≤ W l) : F l x ≤ 1 := by
    rcases hw.eq_or_lt with e|e
    · rw [e,top]
    · rw [← top l]
      exact (strict l _ _ hx e le_rfl).le
  have aux (m : ℕ) : (m : ℝ)*h ≤ W i →
      (m : ℝ)*h ≤ W j ∧ F i (m*h) = (m : ℝ)*c ∧ F j (m*h) = (m : ℝ)*c := by
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero,zero_mul,zero]
      exact ⟨hp.le.trans (fits j),trivial,trivial⟩
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
      intro hw
      obtain ⟨hj,ei,ej⟩ := ih (by linarith)
      have u := shift i _ (nonneg m) hw
      have sm := bound i _ (add_nonneg (nonneg m) hp.le) hw
      have v := shift j (W j-h) (by linarith [fits j]) (by linarith)
      rw [sub_add_cancel, top] at v
      have hj' : (m : ℝ)*h+h ≤ W j := by
        by_contra hno
        have t := strict j (W j-h) (m*h) (by linarith [fits j]) (by linarith) hj
        linarith
      exact ⟨hj',by rw [u,ei],by rw [shift j _ (nonneg m) hj',ej]⟩
  intro hi
  obtain ⟨hj,ei,ej⟩ := aux n hi
  refine ⟨hj,ej,fun e => ?_⟩
  apply le_antisymm _ hj
  by_contra hno
  have t := strict j _ _ (nonneg n) (lt_of_not_ge hno) le_rfl
  rw [← e,top] at ei
  rw [ej,top] at t
  linarith

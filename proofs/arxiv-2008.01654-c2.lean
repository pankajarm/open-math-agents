import OMAStatements.S_arxiv_2008_01654_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2008_01654_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654_c2.main := by
  intro t x r hr ht hx ux htx hxx n
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  obtain ⟨ap,asq⟩ := hr (2*t) (by linarith)
  obtain ⟨bp,bsq⟩ := hr (2*x) (by linarith)
  have al : 17/10 ≤ r (2*t) := by nlinarith
  have bl : 5/4 ≤ r (2*x) := by nlinarith
  have bu : r (2*x) ≤ 3/2 := by nlinarith
  have step (k : Nat) : part t r (k+1) x = 1 - part t r k x / r (2*x) := by
    rw [part, if_pos xp, hxx]
  have box (k : Nat) : 0 ≤ part t r k x ∧ part t r k x ≤ 1 := by
    induction k with
    | zero => rw [part]; exact ⟨le_rfl,zero_le_one⟩
    | succ k ih =>
      rw [step]
      have h := div_nonneg ih.1 bp.le
      have hu : part t r k x / r (2*x) ≤ 1 := (div_le_iff₀ bp).mpr (by linarith [ih.2])
      constructor <;> linarith
  have q : part t r n x / r (2*x) ≤ 4/5 := (div_le_iff₀ bp).mpr (by linarith [(box n).2])
  have lo : 1/5 ≤ part t r (n+1) x := by rw [step]; linarith
  have q' : 2/15 ≤ part t r (n+1) x / r (2*x) := (le_div_iff₀ bp).mpr (by linarith)
  have hi : part t r (n+2) x ≤ 13/15 := by rw [step]; linarith
  have q'' : part t r (n+2) x / r (2*x) ≤ 52/75 := (div_le_iff₀ bp).mpr (by linarith)
  have neg : ¬ 0 < -x := by linarith
  rw [part, if_pos tp, htx, part, if_neg neg, neg_sq, hxx, mul_neg, neg_neg]
  have endBound : (1 + part t r (n+2) x / r (2*x)) / r (2*t) ≤ 254/255 :=
    (div_le_iff₀ ap).mpr (by linarith)
  linarith

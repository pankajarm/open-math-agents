import OMAStatements.S_arxiv_1901_05276_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1901_05276_c2

open Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_05276_c2.main := by
  intro E A hE hA hG
  obtain ⟨G,one,⟨C,hC⟩,front⟩ := hG
  let S : Set ℝ := {r | (r : ℂ) ∈ G}
  have ne : S.Nonempty := ⟨1, by change ((1 : ℝ) : ℂ) ∈ G; simpa using one⟩
  have bd : BddAbove S := ⟨C, fun x hx => hC x hx⟩
  let s := sSup S
  have hit : edge G s := by
    intro d hd
    obtain ⟨a,ha,lo⟩ := exists_lt_of_lt_csSup ne (show s - d < sSup S from sub_lt_self _ hd)
    have hi : a ≤ s := le_csSup bd ha
    constructor
    · refine ⟨a,ha,?_⟩
      rw [← ofReal_sub, normSq_ofReal]
      have hp := mul_pos (show 0 < d + (a-s) by linarith) (show 0 < d - (a-s) by linarith)
      nlinarith
    · refine ⟨((s+d/2 : ℝ) : ℂ),?_,?_⟩
      · intro hin
        have : s+d/2 ≤ s := le_csSup bd (show s+d/2 ∈ S from hin)
        linarith
      · rw [← ofReal_sub, normSq_ofReal]
        nlinarith [mul_pos hd hd]
  obtain ⟨N,avoid⟩ := hA _ (front _ hit)
  apply avoid (N+1) (Nat.le_succ _)
  clear avoid
  induction N with
  | zero =>
    rw [orbit, orbit]
    apply hE
    simp [inv_im]
  | succ n ih =>
    rw [orbit]
    apply hE
    rw [add_im, inv_im, ih, div_one, add_neg_cancel]

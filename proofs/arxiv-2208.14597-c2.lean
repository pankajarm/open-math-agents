import OMAStatements.S_arxiv_2208_14597_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2208_14597_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597_c2.main := by
  intro P logN F D h B mono triangle base bars
  constructor
  · rintro ⟨_, lower⟩ r hr
    have ex : ∃ p, B p < r := by
      by_contra! none
      exact hr.not_ge (lower _ none)
    obtain ⟨p, hp⟩ := ex
    refine ⟨p, ?_⟩
    intro k
    obtain ⟨N,hN⟩ := (bars p).1 r hp k
    exact ⟨N,fun n hn => le_trans (mono (Nat.le_add_left _ _)) (hN n hn)⟩
  · intro finite
    constructor
    · intro p
      by_contra! bad
      let c := (B p+h)/2
      obtain ⟨_,lo⟩ := (base p).2 c (by unfold c; linarith)
      obtain ⟨N,hi⟩ := (bars p).1 c (by unfold c; linarith) 0
      obtain ⟨n, hn, gt⟩ := lo N
      exact gt.not_ge (le_trans (mono (Nat.le_add_right _ _)) (hi n hn))
    · intro c below
      by_contra! bad
      let r := (h+c)/2
      let s := (r+c)/2
      have hr : h < r := by unfold r; linarith
      have hs : 0 < s-r := by unfold s r; linarith
      obtain ⟨p,hp⟩ := finite r hr
      obtain ⟨k,hk⟩ := (bars p).2 s (by unfold s r; linarith [below p])
      obtain ⟨N,hN⟩ := hp k
      obtain ⟨M,hM⟩ := (base p).1 r hr k
      obtain ⟨T,hT⟩ := exists_nat_gt (1 / (s-r))
      obtain ⟨n,hn,gt⟩ := hk (max T (max N M))
      have big := lt_of_lt_of_le hT (Nat.cast_le.mpr (show T ≤ n by omega))
      have gap := (div_lt_iff₀ hs).mp big
      have hi := triangle (F p n) (D p k n)
      have bound : max (logN (F p n)) (logN (D p k n)) ≤ r*n :=
        max_le (hM n (by omega)) (hN n (by omega))
      linarith

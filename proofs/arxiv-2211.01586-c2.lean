import OMAStatements.S_arxiv_2211_01586_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2211_01586_c2

private theorem solveRows {K : Type} [CommRing K] (a b x y l : K)
    (c : corner a b x y l) :
    let z := l^2 - (a+b)*l + 3*a*b
    eigen a b x y l l (l*x - z) z (l*y) := by
  dsimp [eigen]
  refine ⟨rfl, by ring, rfl, by ring, ?_, ?_, ?_⟩
  all_goals
    rcases c with ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩
    all_goals ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_01586_c2.main := by
  intro K inst a b x y l c r s t u
  constructor
  · rintro ⟨hr,hs,hu,ht,_⟩
    subst r
    have h : t = l^2 - (a+b)*l + 3*a*b := by
      calc
        t = (3 * -(a*b) + (a+b)*l + t) - (3 * -(a*b) + (a+b)*l) := by ring
        _ = l^2 - (a+b)*l + 3*a*b := by rw [ht]; ring
    rw [h] at hs
    exact ⟨rfl, eq_sub_iff_add_eq.mpr hs, h, hu⟩
  · rintro ⟨hr,hs,ht,hu⟩
    rw [hr,hs,ht,hu]
    exact solveRows a b x y l c

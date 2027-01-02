import OMAStatements.S_arxiv_2207_04275_c2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2207_04275_c2

private theorem singleBound (C : Curve) (h : ok C) : meet C ≤ OMA.S_arxiv_2207_04275_c2.sq C := by
  rcases h with h | ⟨ha,hb,hd⟩
  · subst C
    decide
  unfold meet OMA.S_arxiv_2207_04275_c2.sq
  have ht : 0 ≤ C.d-C.a-C.b := by omega
  have h1 : C.d-C.a-C.b ≤ (C.d-C.a-C.b)^2 := by
    by_cases hz : C.d-C.a-C.b = 0
    · rw [hz]
      decide
    · have h' : 0 ≤ C.d-C.a-C.b-1 := by omega
      linarith [mul_nonneg ht h']
  linarith [mul_nonneg ht ha, mul_nonneg ht hb, mul_nonneg ha hb]

private theorem listBound (L : List Curve) (h : ∀ C ∈ L, ok C) :
    (L.map meet).sum ≤ (L.map OMA.S_arxiv_2207_04275_c2.sq).sum := by
  induction L with
  | nil => exact le_rfl
  | cons c L ih =>
    have h' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (singleBound c (h c (by simp))) h'

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_04275_c2.main := by
  intro L e U Q p q good he0 he2 nef cross hp low high rr
  have h := listBound L good
  have bound : -2 ≤ U := by omega
  exact ⟨bound,by omega⟩

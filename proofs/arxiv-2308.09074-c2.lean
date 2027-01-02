import OMAStatements.S_arxiv_2308_09074_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2308_09074_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_09074_c2.main := by
  intro B GW one h0 h1 h2 h3 poly law
  obtain ⟨a,b,c,h⟩ := poly
  have v1 := h 1 (by decide)
  have v2 := h 2 (by decide)
  have v3 := h 3 (by decide)
  norm_num [h1,h2,h3] at v1 v2 v3
  have ha : a = 8 := by linarith
  have hb : b = -12 := by linarith
  have hc : c = -2 := by linarith
  have coeff (k : Nat) : (B k).2 = term k := by
    by_cases hk : k = 0
    · subst k
      norm_num [term,h0]
    · rw [h k (by omega),ha,hb,hc]
      simp only [term,if_neg hk]
      ring
  have pair (ks : List Nat) : trunc B ks = (1,24 + (ks.map term).sum) := by
    induction ks with
    | nil => simp [trunc]
    | cons k ks ih =>
      simp only [trunc,ih,times,one,coeff,List.map_cons,List.sum_cons]
      congr 1 <;> ring
  have formula (ks) : GW ks = 24 + (ks.map term).sum := by rw [law,pair]
  refine ⟨formula,?_,?_,?_⟩
  · intro k l hk hl
    simp [formula,term,hk.ne',hl.ne']
    ring
  · intro k hk
    simp [formula,term,hk.ne']
    ring
  · intro k ks hk
    simp [formula,term,hk.ne']
    ring

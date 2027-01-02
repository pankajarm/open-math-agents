import OMAStatements.S_arxiv_1810_01526_c2
import Mathlib.Init

open OMA.S_arxiv_1810_01526_c2

private theorem passes (s t : List Int) (p q : Int → Bool)
    (len : s.length ≤ t.length)
    (h : ∀ i ∈ s, p i = true → ∀ j ∈ t, q j = true) :
    (s.filter p).length ≤ (t.filter q).length := by
  by_cases hs : ∃ i ∈ s, p i = true
  · obtain ⟨i,hi,hp⟩ := hs
    have he : t.filter q = t := List.filter_eq_self.mpr (h i hi hp)
    rw [he]
    exact Nat.le_trans (List.length_filter_le _ _) len
  · have he : s.filter p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      exact hs ⟨i, List.mem_filter.mp hi⟩
    rw [he]
    exact Nat.zero_le _

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_01526_c2.main := by
  intro B L h d e hb hl lower upper base a q
  constructor
  · apply passes _ _ _ _ (base a).1
    intro i hi hp j hj
    have h₁ := hb a i hi
    have h₂ := of_decide_eq_true hp
    apply decide_eq_true
    rcases List.mem_append.mp hj with h | h
    · have := hl _ _ h
      omega
    · have := hl _ _ h
      omega
  · apply passes _ _ _ _ (base a).2
    intro i hi hp j hj
    have h₁ := hb (-a) i hi
    have h₂ := of_decide_eq_true hp
    apply decide_eq_true
    rcases List.mem_append.mp hj with h | h
    · have := hl _ _ h
      omega
    · have := hl _ _ h
      omega

import OMAStatements.S_mo_33796_c2
import Mathlib

namespace MO33796C2

open OMA.S_mo_33796_c2

theorem feas_append {α : Type} (p d : α → ℕ) (l : List α) (j : α) :
    Feasible p d (l ++ [j]) ↔ Feasible p d l ∧ (l.map p).sum + p j ≤ d j := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by simp; omega)
      rwa [List.take_append_of_le_length (by omega), List.getElem_append_left hk] at this
    · have := h l.length (by simp)
      rw [List.take_of_length_le (by simp)] at this
      simpa using this
  · rintro ⟨h1, h2⟩ k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k l.length with hk' | hk'
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hk']
      exact h1 k hk'
    · have hk2 : k = l.length := by omega
      subst hk2
      rw [List.take_of_length_le (by simp)]
      simpa using h2

end MO33796C2

open OMA.S_mo_33796_c2 MO33796C2 in
theorem OMA.solution : type_of% @OMA.S_mo_33796_c2.main := by
  intro α _ p d T
  constructor
  · rintro ⟨l, hnd, rfl, hf⟩
    induction l using List.reverseRecOn with
    | nil => intro S hS hne; simp at hS; subst hS; simp at hne
    | append_singleton l j ih =>
      rw [feas_append] at hf
      have hnd' : l.Nodup := hnd.sublist (List.sublist_append_left _ _)
      have hj : j ∉ l := by
        rw [List.nodup_append] at hnd
        intro hjl; exact hnd.2.2 j hjl j (by simp) rfl
      intro S hS hne
      by_cases hjS : j ∈ S
      · refine ⟨j, hjS, ?_⟩
        calc ∑ i ∈ S, p i ≤ ∑ i ∈ (l ++ [j]).toFinset, p i := Finset.sum_le_sum_of_subset hS
          _ = ((l ++ [j]).map p).sum := List.sum_toFinset _ hnd
          _ = (l.map p).sum + p j := by simp
          _ ≤ d j := hf.2
      · apply ih hnd' hf.1 S _ hne
        intro x hx
        have := hS hx
        simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at this ⊢
        rcases this with h | h
        · exact h
        · simp at h; subst h; exact absurd hx hjS
  · intro h
    induction T using Finset.strongInduction with
    | H T ih =>
      rcases T.eq_empty_or_nonempty with rfl | hT
      · exact ⟨[], by simp, by simp, fun k hk => by simp at hk⟩
      · obtain ⟨j, hjT, hjs⟩ := h T le_rfl hT
        obtain ⟨l, hnd, hl, hf⟩ := ih (T.erase j) (Finset.erase_ssubset hjT)
          (fun S hS hne => h S (hS.trans (Finset.erase_subset _ _)) hne)
        have hj : j ∉ l := by
          intro hjl
          have : j ∈ l.toFinset := List.mem_toFinset.2 hjl
          rw [hl] at this; simp at this
        have hnd2 : (l ++ [j]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, by simp, ?_⟩
          intro a ha b hb hab
          simp at hb; subst hb; subst hab; exact hj ha
        refine ⟨l ++ [j], hnd2, ?_, ?_⟩
        · rw [List.toFinset_append, hl]
          ext x; by_cases hx : x = j <;> simp [hx, hjT]
        · rw [feas_append]
          refine ⟨hf, ?_⟩
          have : ∑ i ∈ T, p i = (l.map p).sum + p j := by
            rw [← Finset.sum_erase_add _ _ hjT, ← hl, List.sum_toFinset _ hnd]
          omega

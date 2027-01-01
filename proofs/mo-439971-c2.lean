import OMAStatements.S_mo_439971_c2
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Finset.Basic

open OMA.S_mo_439971_c2

theorem OMA.solution : type_of% @OMA.S_mo_439971_c2.main := by
  intro F G incl tails
  have dense : ∀ X : Set ℕ, X ∉ F → ∀ k : ℕ,
      IsDense {p : Condition F | ∃ a ∈ p.stem, k < a ∧ a ∉ X} := by
    intro X hx k p
    have h : ¬ p.pool ∩ {n | k < n} ⊆ X :=
      fun hs => hx (Filter.mem_of_superset (Filter.inter_mem p.large (tails k)) hs)
    obtain ⟨a, ⟨ha, hk⟩, hout⟩ := Set.not_subset.mp h
    let q : Condition F := {
      stem := insert a p.stem
      pool := p.pool ∩ {n | a < n}
      large := Filter.inter_mem p.large (tails a)
      later := by
        intro b hb c hc
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hc.2
        · exact p.later b hb c hc.1 }
    refine ⟨q, ⟨a, Finset.mem_insert_self _ _, hk, hout⟩,
      Finset.subset_insert _ _, fun _ hb => hb.1, ?_⟩
    intro b hb hnot
    have e := (Finset.mem_insert.mp hb).resolve_right hnot
    exact e.symm ▸ ha
  refine ⟨⟨?_, ?_⟩, fun X _ hx => dense X hx⟩
  · intro keep
    refine le_antisymm (Filter.le_def.mpr ?_) (Filter.le_def.mpr incl)
    intro X hX
    by_contra hx
    let p : Condition G := ⟨∅, X, hX, by simp⟩
    obtain ⟨q, ⟨a, ha, _, hout⟩, r, hrp, hrq⟩ := keep _ (dense X hx 0) p
    exact hout (hrp.2.2 a (hrq.1 ha) (by simp [p]))
  · rintro rfl D hD p
    obtain ⟨q, hq, he⟩ := hD p
    exact ⟨q, hq, q, he, fun _ h => h, fun _ h => h, fun _ h hn => (hn h).elim⟩

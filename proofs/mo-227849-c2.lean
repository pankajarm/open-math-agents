import OMAStatements.S_mo_227849_c2
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Basic

open OMA.S_mo_227849_c2

theorem OMA.solution : type_of% @OMA.S_mo_227849_c2.main := by
  intro I X _ _ wf f emb S hs comp
  by_cases sub : S.Subsingleton
  · obtain ⟨a, ha⟩ := hs
    exact ⟨a, ⟨ha, Or.inl ⟨sub, ha⟩⟩, fun y hy => sub hy.1 ha⟩
  have split : {i | Splits f S i}.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply sub
    intro x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · obtain ⟨i, _, hi⟩ := (emb x y).mp h
      exact False.elim (no ⟨i, x, hx, y, hy, hi⟩)
    · exact h
    · obtain ⟨i, _, hi⟩ := (emb y x).mp h
      exact False.elim (no ⟨i, y, hy, x, hx, hi⟩)
  obtain ⟨i, hi, first⟩ := wf.has_min _ split
  change Splits f S i at hi
  change ∀ j, Splits f S j → ¬ j < i at first
  have lo : (Low f S i).Nonempty := by
    let D : Set ℕ := {n | ∃ x ∈ S, (f x).digit i = n}
    obtain ⟨x, hx⟩ := hs
    have wfN : WellFounded ((· < ·) : ℕ → ℕ → Prop) := Nat.lt_wfRel.wf
    obtain ⟨n, ⟨y, hy, ey⟩, mn⟩ := wfN.has_min D ⟨_, x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    intro z hz
    rw [ey]
    exact le_of_not_gt (mn _ ⟨z, hz, rfl⟩)
  have bound : ∃ y ∈ S, ∀ x ∈ Low f S i, x ≤ y := by
    obtain ⟨a, ha, y, hy, hlt⟩ := hi
    refine ⟨y, hy, ?_⟩
    intro x hx
    apply le_of_lt
    apply (emb x y).mpr
    refine ⟨i, ?_, lt_of_le_of_lt (hx.2 a ha) hlt⟩
    intro j hj
    rcases lt_trichotomy ((f x).digit j) ((f y).digit j) with h | h | h
    · exact False.elim (first j ⟨x, hx.1, y, hy, h⟩ hj)
    · exact h
    · exact False.elim (first j ⟨y, hy, x, hx.1, h⟩ hj)
  obtain ⟨z, hz⟩ := comp (Low f S i) (fun _ hx => hx.1) lo bound
  refine ⟨z, ⟨hz.1, Or.inr ⟨i, hi, first, hz⟩⟩, ?_⟩
  intro y sel
  rcases sel.2 with ⟨h, _⟩ | ⟨j, hj, first', hy⟩
  · exact (sub h).elim
  · have hji : j = i := le_antisymm (le_of_not_gt (first' i hi)) (le_of_not_gt (first j hj))
    subst j
    exact le_antisymm (hy.2.2 z hz.1 hz.2.1) (hz.2.2 y hy.1 hy.2.1)

import OMAStatements.S_mo_452394_c2
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_452394_c2

theorem OMA.solution : type_of% @OMA.S_mo_452394_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ u
    constructor
    · intro h
      have atom (S : Finset A) : u S ↔ ∃ a ∈ S, u {a} := by
        induction S using Finset.induction_on with
        | empty => simp [h.1]
        | @insert a S ha ih =>
          have hs : Disjoint ({a} : Finset A) S := by simpa
          have hu : ({a} : Finset A) ∪ S = insert a S := by ext; simp
          rw [← hu, (h.2 _ _ hs).1, ih]
          simp
      have unique (a b : A) (ha : u {a}) (hb : u {b}) : a = b := by
        by_contra hn
        have hs : Disjoint ({a} : Finset A) {b} := by simpa
        exact (h.2 _ _ hs).2 ⟨ha, hb⟩
      by_cases hx : ∃ a, u {a}
      · obtain ⟨a, ha⟩ := hx
        refine ⟨some a, ?_, ?_⟩
        · intro S
          rw [atom]
          constructor
          · rintro ⟨b, hb, hu⟩
            exact ⟨b, congrArg some (unique a b ha hu), hb⟩
          · rintro ⟨b, he, hb⟩
            cases he
            exact ⟨_, hb, ha⟩
        · intro y hy
          simpa [hit] using (hy {a}).mp ha
      · refine ⟨none, ?_, ?_⟩
        · intro S
          rw [atom]
          exact ⟨fun ⟨a, _, ha⟩ => (hx ⟨a, ha⟩).elim, fun ⟨_, he, _⟩ => nomatch he⟩
        · rintro (_ | b) hy
          · rfl
          · exact (hx ⟨b, (hy {b}).mpr ⟨b, rfl, by simp⟩⟩).elim
    · rintro ⟨x, hx, _⟩
      constructor
      · simp [hx, hit]
      · intro S T h
        cases x with
        | none => simp [hx, hit]
        | some a =>
          simp only [hx]
          simp [hit, Finset.mem_union]
          exact fun ha hb => Finset.disjoint_left.mp h ha hb
  · intro A B x y S
    cases x <;> cases y <;> simp [smash, hit]
  · intro A B C D f g x y
    cases x <;> cases y <;> simp [smash]
    all_goals split <;> rfl

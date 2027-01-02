import OMAStatements.S_mo_490190_c2
import Mathlib.Data.Nat.Basic

open OMA.S_mo_490190_c2

theorem OMA.solution : type_of% @OMA.S_mo_490190_c2.main := by
  intro E hz
  obtain ⟨z,hz⟩ := hz
  have clash {P : Truth} {x y : ℕ} (hp : P x) (hn : negR E P y) : False :=
    (hn x hp).choose_spec.2
  have point (P : Truth) : (∃ x, emR E P x) ∧ (∃ y, weakR E P y) := by
    by_cases h : ∃ x, P x
    · obtain ⟨x,hx⟩ := h
      have hn : negR E (negR E P) 0 := fun _ hh => (clash hx hh).elim
      exact ⟨⟨2*x,.inl ⟨x,rfl,hx⟩⟩,⟨0,.inl ⟨0,rfl,hn⟩⟩⟩
    · have hn : negR E P 0 := fun b hb => (h ⟨b,hb⟩).elim
      exact ⟨⟨1,.inr ⟨0,rfl,hn⟩⟩,⟨1,.inr ⟨0,rfl,hn⟩⟩⟩
  constructor
  · intro P
    refine ⟨z, fun n => ⟨0,hz n,?_⟩⟩
    intro b hb
    obtain ⟨_,he⟩ := (point (P n)).1
    exact (clash he hb).elim
  · let P : ℕ → Truth := fun n _ => ∀ b, E n n ≠ some (2*b)
    have odd (a b : ℕ) (h : E a a = some (2*b+1)) : P a 0 := by
      intro c hc
      have he := Option.some.inj (h.symm.trans hc)
      omega
    refine ⟨P, fun n => point (P n), ?_, ?_⟩
    · rintro ⟨a,ha⟩
      obtain ⟨x,hx,⟨b,rfl,hb⟩|⟨b,rfl,hb⟩⟩ := ha a
      · exact hb b hx
      · exact clash (odd a b hx) hb
    · rintro ⟨a,ha⟩
      obtain ⟨x,hx,⟨b,rfl,hb⟩|⟨b,rfl,hb⟩⟩ := ha a
      · have h : negR E (P a) 0 := fun _ hp => (hp b hx).elim
        exact clash h hb
      · exact clash (odd a b hx) hb

import OMAStatements.S_mo_492686_c2
import Mathlib.Init

open OMA.S_mo_492686_c2

theorem OMA.solution : type_of% @OMA.S_mo_492686_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b x y ⟨rfl, h⟩ c
    rcases h with rfl | h
    · exact Iff.rfl
    · exact ⟨fun _ => Or.inr h, fun _ => Or.inr h⟩
  · exact ⟨fun _ b => b, fun _ _ => ⟨0, fun _ _ => rfl⟩, fun _ _ => Or.inl rfl⟩
  · rintro ⟨F, hF, valid, ext⟩
    let zero : Bits := fun _ => false
    have forced (b : Bool) : F zero b = b := by
      obtain ⟨n, hn⟩ := hF zero b
      let pulse : Bits := fun i => decide (i = n)
      have hp : ¬ blank pulse := by
        intro h
        have := h n
        simp [pulse] at this
      have eq : F pulse b = F zero b := hn pulse (by
        intro i hi
        simp [pulse, zero, Nat.ne_of_lt hi])
      rcases valid pulse b with h | h
      · exact eq.symm.trans h.symm
      · exact (hp h).elim
    have := ext zero false zero true ⟨rfl, Or.inr (fun _ => rfl)⟩
    rw [forced, forced] at this
    contradiction

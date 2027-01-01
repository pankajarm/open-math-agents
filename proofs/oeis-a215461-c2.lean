import OMAStatements.S_oeis_a215461_c2
import Mathlib.Init

open OMA.S_oeis_a215461_c2

private theorem smallPrime (p : Nat) (h : p = 3 ∨ p = 5 ∨ p = 7) : prime p := by
  have check : ∀ p d : Fin 8, (p.val = 3 ∨ p.val = 5 ∨ p.val = 7) →
      d.val ∣ p.val → d.val = 1 ∨ d.val = p.val := by decide +kernel
  refine ⟨by omega,?_⟩
  intro d hd
  have := Nat.le_of_dvd (show 0 < p by omega) hd
  exact check ⟨p,by omega⟩ ⟨d,by omega⟩ h hd

theorem OMA.solution : type_of% @OMA.S_oeis_a215461_c2.main := by
  intro n hn
  have choice : ∃ p : Nat, (p = 3 ∨ p = 5 ∨ p = 7) ∧
      3 ∣ 2*n-p ∧ 9 ≤ 2*n-p := by
    have hr : (2*n)%3 = 0 ∨ (2*n)%3 = 1 ∨ (2*n)%3 = 2 := by omega
    rcases hr with h|h|h
    · exact ⟨3,Or.inl rfl,by omega,by omega⟩
    · exact ⟨7,Or.inr (Or.inr rfl),by omega,by omega⟩
    · exact ⟨5,Or.inr (Or.inl rfl),by omega,by omega⟩
  obtain ⟨p,hp,hd,hl⟩ := choice
  refine ⟨p,2*n-p,hp,by omega,by omega,smallPrime p hp,?_,hd,hl,by omega⟩
  intro h
  have he := h.2 3 hd
  omega

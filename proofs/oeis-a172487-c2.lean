import OMAStatements.S_oeis_a172487_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a172487_c2

private theorem residue (p : Nat) (hp : term p) (h : 3 < p) : p%6 = 5 := by
  have h₂ : ¬2 ∣ p := by
    intro hd
    have := hp.1.eq_one_or_self_of_dvd 2 hd
    omega
  have h₃ : ¬3 ∣ p := by
    intro hd
    have := hp.1.eq_one_or_self_of_dvd 3 hd
    omega
  have h₄ : ¬3 ∣ p+2 := by
    intro hd
    have := hp.2.1.eq_one_or_self_of_dvd 3 hd
    omega
  have h₅ : p%3 = 2 := by
    have hm : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
    rcases hm with hm|hm|hm
    · exact False.elim (h₃ (Nat.dvd_of_mod_eq_zero hm))
    · exact False.elim (h₄ ⟨p/3+1,by omega⟩)
    · exact hm
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a172487_c2.main := by
  refine ⟨?_,?_,?_,?_,by decide⟩
  · intro p q hp hq h hl
    have h₁ := residue _ hp h
    have h₂ := residue _ hq (by omega)
    omega
  · unfold term semi
    decide +kernel
  · unfold term semi
    decide +kernel
  · have finite : ∀ i : Fin 17, term i.val → i.val = 3 := by
      unfold term semi
      decide +kernel
    exact fun p h => finite ⟨p,h⟩

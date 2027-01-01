import OMAStatements.S_oeis_a210467_c2
import Mathlib.Init

open OMA.S_oeis_a210467_c2

private theorem oddLarge (x : Nat) (hx : p32 x) (h : 2 < x) : x%2 = 1 := by
  by_cases he : 2 ∣ x
  · have hi : 2 = (1 : Nat) := hx.1.2 ⟨2,h⟩ he
    omega
  · omega

private theorem firstTwo (n : Nat) (hn : n = 2 ∨ n = 3) : least n 2 := by
  have hp2 : p32 2 := by unfold p32 prime; decide
  have hp5 : p32 5 := by unfold p32 prime; decide
  have hp11 : p32 11 := by unfold p32 prime; decide
  refine ⟨⟨hp2,5,by decide,hp5,?_,?_⟩,?_⟩
  · intro r hr hs h
    have := h.2
    omega
  · rcases hn with rfl | rfl
    · refine ⟨5,by decide,by decide,hp5,?_⟩
      intro y hy hz hp
      have := hp.2
      have ho := oddLarge y hp (by omega)
      omega
    · refine ⟨11,by decide,by decide,hp11,?_⟩
      intro y hy hz hp
      have := hp.2
      have ho := oddLarge y hp (by omega)
      omega
  · intro r hr
    exact hr.1.1.1

theorem OMA.solution : type_of% @OMA.S_oeis_a210467_c2.main := by
  have h2 := firstTwo 2 (Or.inl rfl)
  have h3 := firstTwo 3 (Or.inr rfl)
  have hs : nextPrime 2 3 :=
    ⟨by decide,by unfold prime; decide,fun _ h _ => h⟩
  refine ⟨h2,h3,hs,?_⟩
  intro h
  have := h 2 2 3 (by decide) h2 hs
  omega

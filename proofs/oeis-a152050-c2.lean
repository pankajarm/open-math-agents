import OMAStatements.S_oeis_a152050_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a152050_c2

private theorem oddLower (L p : Nat) (h : complete p L) : L % 2 = 1 := by
  have hn : L ≠ 2 := by
    intro he
    have hp := h.2.1
    rw [he] at hp
    exact (by decide : ¬Nat.Prime (2+2)) hp
  by_cases hd : 2 ∣ L
  · have := h.1.eq_one_or_self_of_dvd 2 hd
    omega
  · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a152050_c2.main := by
  refine ⟨?_,?_,by decide,?_,?_⟩
  · intro h
    obtain ⟨L,hl,hc⟩ := h 5 5 (by decide) (by decide) (by decide)
    have h₅ : ∀ i : Fin 5, ¬complete 5 i.val := by
      unfold complete
      decide +kernel
    exact h₅ ⟨L,hl⟩ hc
  · intro L h
    have ho := oddLower _ _ h
    have hd : 2 ∣ 2+L+1 := by omega
    have := h.2.2.eq_one_or_self_of_dvd 2 hd
    omega
  · unfold complete
    decide
  · intro L h
    have low : ∀ i : Fin 11, ¬complete 29 i.val := by
      unfold complete
      decide +kernel
    by_cases hl : L < 11
    · exact False.elim (low ⟨L,hl⟩ h)
    · omega

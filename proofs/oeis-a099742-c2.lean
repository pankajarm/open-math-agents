import OMAStatements.S_oeis_a099742_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a099742_c2

private theorem twinMod (p : Nat) (hp : 3 < p) (h : twin p) : p%3 = 2 := by
  have h₁ : ¬3 ∣ p := by
    intro hd
    have := h.1.eq_one_or_self_of_dvd 3 hd
    omega
  have h₂ : ¬3 ∣ p+2 := by
    intro hd
    have := h.2.eq_one_or_self_of_dvd 3 hd
    omega
  omega

private theorem square (b : Nat) :
    b*b%3 = if b%3 = 0 then 0 else 1 := by
  rw [Nat.mul_mod]
  have : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
  rcases this with h|h|h <;> rw [h] <;> decide

private theorem residue (p b : Nat) (hp : 3 < p) (h : twin p) (hb : good p b) :
    b%3 = 1 := by
  have hm := twinMod p hp h
  have hn := twinMod _ (Nat.lt_trans hp hb.2.1) hb.2.2
  have hg : gap p b % 3 ≠ 0 := by
    have hs := square b
    unfold gap
    split <;> split at hs <;> omega
  have ht := square (gap p b)
  rw [if_neg hg] at ht
  unfold target at hn
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a099742_c2.main := by
  refine ⟨residue,?_,?_,?_,?_,by decide,by unfold twin; decide⟩
  · exact ⟨by unfold twin; decide,by unfold good twin; decide,fun _ h => h.1⟩
  · exact ⟨by unfold twin; decide,by unfold good twin; decide,fun _ h => h.1⟩
  · exact ⟨by unfold twin; decide,by unfold good twin; decide,fun _ h => h.1⟩
  · have ht : twin 17 := by unfold twin; decide
    refine ⟨ht,by unfold good twin; decide +kernel,?_⟩
    intro c hc
    have hh := residue 17 c (by decide) ht hc
    have hl := hc.1
    have h₁ : c ≠ 1 := by
      rintro rfl
      exact (by unfold good twin; decide +kernel : ¬good 17 1) hc
    have h₄ : c ≠ 4 := by
      rintro rfl
      exact (by unfold good twin; decide +kernel : ¬good 17 4) hc
    omega

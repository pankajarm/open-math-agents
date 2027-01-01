import OMAStatements.S_oeis_a093343_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a093343_c2

private theorem primeSquareMod24 (p : Nat) (hp : p.Prime) (hl : 3 < p) : p*p%24 = 1 := by
  have h₂ : ¬2 ∣ p := by
    intro h
    have := hp.eq_one_or_self_of_dvd 2 h
    omega
  have h₃ : ¬3 ∣ p := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 h
    omega
  have h : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val*i.val%24 = 1 := by decide
  rw [Nat.mul_mod]
  exact h ⟨p%24,by omega⟩ (by change ¬ 2 ∣ p%24; omega) (by change ¬ 3 ∣ p%24; omega)

private theorem examplePair : adjacent 3 5 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro n hn hu
  rw [show n = 4 by omega]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a093343_c2.main := by
  refine ⟨?_,⟨examplePair,by decide,rfl⟩,⟨examplePair,by decide,rfl⟩,?_⟩
  · rintro p q a ⟨⟨hp,hq,hlt,hgap⟩,_,ha⟩
    have h₂ := hp.two_le
    by_cases he : p = 2
    · subst p
      have hu : q ≤ 3 := Nat.le_of_not_gt (fun h => hgap 3 (by decide) h (by decide))
      rw [show q = 3 by omega] at ha
      omega
    by_cases he : p = 3
    · subst p
      have hu : q ≤ 5 := Nat.le_of_not_gt (fun h => hgap 5 (by decide) h (by decide))
      have h₄ : q ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hq
      rw [show q = 5 by omega] at ha
      omega
    have hs := primeSquareMod24 p hp (by omega)
    have ht := primeSquareMod24 q hq (by omega)
    omega
  · rintro p q a b M ⟨⟨hp,hq,hlt,_⟩,_,ha⟩ ⟨_,_,hb⟩ hM hc
    let g := q-p
    have hg : 0 < g := by unfold g; omega
    have hu : g ≤ p := Nat.le_trans (Nat.le_mul_of_pos_left g hM) hc
    have he : 2*a + g*g = 2*b + 2*(p*g) := by
      change b = p*p+g*g at hb
      rw [ha,hb,show q = p + g by unfold g; omega]
      grind
    have h₁ := Nat.mul_le_mul_right g hu
    have h₂ := Nat.mul_pos hp.pos hg
    have h₃ : a-b ≤ p*g := by omega
    have h₄ : M*(a-b) ≤ p*p := calc
      M*(a-b) ≤ M*(p*g) := Nat.mul_le_mul_left _ h₃
      _ = p*(M*g) := Nat.mul_left_comm _ _ _
      _ ≤ p*p := Nat.mul_le_mul_left _ hc
    omega

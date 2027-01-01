import OMAStatements.S_oeis_a190423_c2
import Mathlib.Init

open OMA.S_oeis_a190423_c2

private theorem noneTwo (k : Nat) (h : works 2 k) : False := by
  obtain ⟨hk,_,hp⟩ := h
  have hh : (2+2*k)%2 ≠ 0 := hp.2 ⟨2,by omega⟩ (show 2 ≤ 2 by decide)
  omega

private theorem sieve (p k : Nat) (h : prime p) (hp : 3 < p) (hw : works p k) :
    6 ∣ k := by
  obtain ⟨_,h₁,h₂⟩ := hw
  have a : p%2 ≠ 0 := h.2 ⟨2,by omega⟩ (show 2 ≤ 2 by decide)
  have b : p%3 ≠ 0 := h.2 ⟨3,by omega⟩ (show 2 ≤ 3 by decide)
  have c : (p+k)%2 ≠ 0 := h₁.2 ⟨2,by omega⟩ (show 2 ≤ 2 by decide)
  have d : (p+k)%3 ≠ 0 := h₁.2 ⟨3,by omega⟩ (show 2 ≤ 3 by decide)
  have e : (p+2*k)%3 ≠ 0 := h₂.2 ⟨3,by omega⟩ (show 2 ≤ 3 by decide)
  have he : 2 ∣ k := by omega
  have ht : 3 ∣ k := by
    by_cases h1 : p%3 = 1
    · by_cases h2 : k%3 = 1 <;> omega
    · by_cases h2 : k%3 = 1 <;> omega
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) he ht

theorem OMA.solution : type_of% @OMA.S_oeis_a190423_c2.main := by
  have h₃ : prime 3 := by unfold prime; decide +kernel
  have h₅ : prime 5 := by unfold prime; decide +kernel
  have h32 : first 3 2 := by
    refine ⟨by unfold works prime; decide +kernel, ?_⟩
    rintro j ⟨hj,hp,_⟩
    have h : (3+j)%2 ≠ 0 := hp.2 ⟨2,by omega⟩ (show 2 ≤ 2 by decide)
    omega
  have h56 : first 5 6 := by
    refine ⟨by unfold works prime; decide +kernel, ?_⟩
    intro j hj
    have := sieve 5 j h₅ (by decide) hj
    have := hj.1
    omega
  refine ⟨noneTwo,⟨h₃,h32,?_⟩,⟨h₅,h56,?_⟩,sieve,?_⟩
  · intro q j hq hlt h
    have := hq.1
    have hq2 : q = 2 := by omega
    subst q
    exact False.elim (noneTwo j h.1)
  · intro q j hq hlt h
    have := hq.1
    by_cases he : q = 2
    · subst q
      exact False.elim (noneTwo j h.1)
    have ho : q%2 ≠ 0 := hq.2 ⟨2,by omega⟩ (show 2 ≤ 2 by decide)
    have he' : q = 3 := by omega
    subst q
    have := h.2 2 h32.1
    omega
  · rintro p k hp ⟨h,hk,hr⟩
    have := hr 5 6 h₅ hp h56
    have := sieve p k h (by omega) hk.1
    omega

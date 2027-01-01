import OMAStatements.S_mo_443924_c2
import Mathlib.Init

open OMA.S_mo_443924_c2

theorem OMA.solution : type_of% @OMA.S_mo_443924_c2.main := by
  intro f g hinv
  constructor
  · rintro ⟨⟨a, ⟨N, hN⟩, ha⟩, ⟨b, _, hb⟩⟩
    refine ⟨fun k => a (2*k+1), ⟨N, ?_⟩, ?_⟩
    · intro n hn
      exact hN _ (by omega)
    · intro k
      refine ⟨?_, ha _⟩
      have hg := hb (2*k)
      rw [if_pos (by omega)] at hg
      have hf := ha (2*k)
      have hs := hinv (2*k)
      omega
  · rintro ⟨h, ⟨N, hN⟩, he⟩
    let a : Nat → Nat := fun n => if n % 2 = 0 then 0 else h (n / 2)
    have hfin : FiniteCoeffs a := by
      refine ⟨2*N, fun n hn => ?_⟩
      dsimp [a]
      rw [hN _ (by omega)]
      split <;> rfl
    have hf : ∀ n, f n = a n := by
      intro n
      obtain ⟨h0,h1⟩ := he (n/2)
      dsimp [a]
      split
      · rw [show 2*(n/2) = n by omega] at h0
        exact h0
      · rw [show 2*(n/2)+1 = n by omega] at h1
        exact h1
    refine ⟨⟨a, hfin, hf⟩, a, hfin, fun n => ?_⟩
    have hs := hinv n
    rw [hf n] at hs
    split
    · next h0 =>
        have : a n = 0 := if_pos h0
        omega
    · omega

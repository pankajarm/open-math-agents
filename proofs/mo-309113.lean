import OMAStatements.S_mo_309113
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace OMA.S_mo_309113_Proof

open OMA.S_mo_309113

private lemma perv_le (p : Nat → Nat) (hp : IsPerversity p) :
    ∀ k : Nat, 2 ≤ k → p k ≤ k - 2 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.add_zero, hp.1]
    omega
  | succ m ih =>
    have hstep := hp.2 (2 + m) (by omega)
    have hprev := ih (by omega)
    rw [← Nat.add_assoc]
    omega

end OMA.S_mo_309113_Proof

theorem OMA.solution : type_of% @OMA.S_mo_309113.main := by
  open OMA.S_mo_309113 OMA.S_mo_309113_Proof in
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro i x h
    rcases i with ⟨i, hi⟩
    rcases x with ⟨x, hx⟩
    interval_cases i <;> interval_cases x <;> simp [cwNotStratified] at h ⊢
  · intro hfront
    have h := hfront ⟨1, by decide⟩ ⟨0, by decide⟩
      ⟨⟨0, by decide⟩, rfl, Or.inr rfl⟩ ⟨1, by decide⟩ rfl
    simp [cwNotStratified] at h
  · intro p hp
    have hle := perv_le p hp
    refine ⟨hle, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [dualPerv, hp.1]
    · intro k hk
      have h1 := hle k hk
      have h2 := hle (k + 1) (by omega)
      have hstep := hp.2 k hk
      simp only [dualPerv]
      omega
    · intro k hk
      have h1 := hle k hk
      simp only [dualPerv]
      omega
    · intro k hk
      have h1 := hle k hk
      simp only [dualPerv]
      omega
  · exact ⟨rfl, fun _ _ => by simp [zeroPerv]⟩
  · exact ⟨rfl, fun k hk => by simp only [topPerv]; omega⟩
  · exact ⟨rfl, fun k hk => by simp only [lowerMidPerv]; omega⟩
  · exact ⟨rfl, fun k hk => by simp only [upperMidPerv]; omega⟩
  · intro k hk; simp only [dualPerv, zeroPerv, topPerv]; omega
  · intro k hk; simp only [dualPerv, lowerMidPerv, upperMidPerv]; omega
  · intro n p b hn hp hpd i hi
    have hle := perv_le p hp n hn
    dsimp only [ihSuspBetti, dualPerv]
    by_cases h1 : i < n - 1 - p n
    · have h2 : ¬(n - i < n - 1 - (n - 2 - p n)) := by omega
      have h3 : ¬(n - i = n - 1 - (n - 2 - p n)) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have hidx : n - i - 1 = n - 1 - i := by omega
      rw [hidx]
      exact hpd i (by omega)
    · by_cases h2 : i = n - 1 - p n
      · have h3 : ¬(n - i < n - 1 - (n - 2 - p n)) := by omega
        have h4 : n - i = n - 1 - (n - 2 - p n) := by omega
        rw [if_neg h1, if_pos h2]
        simp [h3, h4]
      · have h3 : n - i < n - 1 - (n - 2 - p n) := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have hidx : n - 1 - (i - 1) = n - i := by omega
        rw [← hidx]
        exact hpd (i - 1) (by omega)
  · decide
  · intro i hi
    interval_cases i <;> decide

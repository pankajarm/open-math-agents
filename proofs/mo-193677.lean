import OMAStatements.S_mo_193677
import Mathlib

namespace OMA_H_S
open OMA.S_mo_193677

variable {S I O : Type}

theorem equiv [Fintype I] (m : Model S I O) (k : ℕ) : ∀ (n : ℕ) (B : Set S),
    win m k n B ↔ ∃ p : Plan I O n, ∀ s ∈ B, run m k n p s := by
  intro n
  induction n with
  | zero =>
    intro B
    constructor
    · intro h
      exact ⟨(), fun s hs => h s hs⟩
    · rintro ⟨p, hp⟩ s hs
      exact hp s hs
  | succ n ih =>
    intro B
    constructor
    · rintro ⟨i, hl, hw⟩
      have h : ∀ o, ∃ p : Plan I O n, ∀ s ∈ cell m B i o, run m k n p s :=
        fun o => (ih _).1 (hw o)
      choose f hf using h
      refine ⟨(i, f), fun s hs => ⟨hl s hs, ?_⟩⟩
      exact hf _ _ ⟨s, hs, rfl, rfl⟩
    · rintro ⟨p, hp⟩
      refine ⟨p.1, fun s hs => (hp s hs).1, fun o => (ih _).2 ⟨p.2 o, ?_⟩⟩
      rintro t ⟨s, hs, rfl, rfl⟩
      exact (hp s hs).2

theorem reach [Fintype I] (m : Model S I O) (k : ℕ) : ∀ (n : ℕ) (p : Plan I O n) (s : S),
    run m k n p s → k ≤ Fintype.card I := by
  intro n
  induction n with
  | zero =>
    intro p s h
    have h' : k ≤ score m s := h
    refine le_trans h' ?_
    unfold score
    exact Finset.card_le_univ _
  | succ n ih =>
    intro p s h
    exact ih _ _ h.2

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_193677.main := by
  intro S I O _ _ _ m n B
  refine ⟨fun k => OMA_H_S.equiv m k n B, ?_⟩
  intro hB h0
  classical
  refine ⟨Nat.findGreatest (fun k => OMA.S_mo_193677.win m k n B) (Fintype.card I),
    Nat.findGreatest_le _, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun k => OMA.S_mo_193677.win m k n B)
      (Nat.zero_le _) h0
  · intro p
    by_contra hc
    push Not at hc
    obtain ⟨s, hs⟩ := hB
    have hle := OMA_H_S.reach m _ n p s (hc s hs)
    have hw := (OMA_H_S.equiv m _ n B).2 ⟨p, hc⟩
    have := Nat.le_findGreatest (P := fun k => OMA.S_mo_193677.win m k n B) hle hw
    omega

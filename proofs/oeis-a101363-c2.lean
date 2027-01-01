import OMAStatements.S_oeis_a101363_c2
import Mathlib.Data.Fintype.Card

open OMA.S_oeis_a101363_c2

private theorem span (N d m : Nat) (l r : Fin m → Nat) (h : crossing N d l r) :
    m+1 ≤ d ∧ m+1 ≤ N-d := by
  obtain ⟨hd,hn,hs,hc⟩ := h
  let left : Fin m → Fin (d-1) := fun i => ⟨l i - 1,by have := hs i; omega⟩
  let right : Fin m → Fin (N-d-1) := fun i => ⟨r i - (d+1),by have := hs i; omega⟩
  have hl : Function.Injective left := by
    intro i j he
    have hval : l i - 1 = l j - 1 := congrArg Fin.val he
    by_cases h : i = j
    · exact h
    have := hc i j h
    have hi := hs i
    have hj := hs j
    omega
  have hr : Function.Injective right := by
    intro i j he
    have hval : r i - (d+1) = r j - (d+1) := congrArg Fin.val he
    by_cases h : i = j
    · exact h
    have := hc i j h
    have hi := hs i
    have hj := hs j
    omega
  have h₁ := Fintype.card_le_of_injective left hl
  have h₂ := Fintype.card_le_of_injective right hr
  simp only [Fintype.card_fin] at h₁ h₂
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a101363_c2.main := by
  refine ⟨span,?_⟩
  intro k d m l r hk hc hs
  have := span _ _ _ l r hc
  omega

import OMAStatements.S_mo_451709
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_451709

open OMA.S_mo_451709

theorem part1 {S : Type*} (Proof : ℕ → S → Prop) (neg : S → S)
    (hn : ∀ s : S, neg (neg s) = s) (s : S) :
    ¬ (StrongProv Proof neg s ∧ StrongProv Proof neg (neg s)) := by
  rintro ⟨⟨x, hx, hxa⟩, ⟨y, hy, hya⟩⟩
  have h1 := hxa y hy
  have h2 := hya x (by rw [hn]; exact hx)
  omega

open Classical in
theorem part2 {S : Type*} (Proof : ℕ → S → Prop) (neg : S → S)
    (hn : ∀ s : S, neg (neg s) = s) (h : ∀ s : S, ∃ x : ℕ, Proof x s)
    (hd : ∀ (x : ℕ) (s : S), ¬ (Proof x s ∧ Proof x (neg s))) (s : S) :
    StrongProv Proof neg s ∨ StrongProv Proof neg (neg s) := by
  have hx := Nat.find_spec (h s)
  have hy := Nat.find_spec (h (neg s))
  rcases lt_trichotomy (Nat.find (h s)) (Nat.find (h (neg s))) with hlt | heq | hgt
  · left
    refine ⟨Nat.find (h s), hx, fun z hz => ?_⟩
    have := Nat.find_min' (h (neg s)) hz
    omega
  · exact absurd ⟨hx, heq ▸ hy⟩ (hd _ s)
  · right
    refine ⟨Nat.find (h (neg s)), hy, fun z hz => ?_⟩
    rw [hn] at hz
    have := Nat.find_min' (h s) hz
    omega

theorem part3 {S : Type*} (Proof : ℕ → S → Prop) (neg : S → S) (s : S) (c : ℕ)
    (h1 : ∃ x : ℕ, x < c ∧ Proof x s) (h2 : ∀ y : ℕ, Proof y (neg s) → c ≤ y) :
    StrongProv Proof neg s := by
  obtain ⟨x, hxc, hx⟩ := h1
  exact ⟨x, hx, fun y hy => lt_of_lt_of_le hxc (h2 y hy)⟩

end OMA.X217w1_451709

theorem OMA.solution : type_of% @OMA.S_mo_451709.main := by
  intro S Proof neg hn
  exact ⟨OMA.X217w1_451709.part1 Proof neg hn, OMA.X217w1_451709.part2 Proof neg hn,
    OMA.X217w1_451709.part3 Proof neg⟩

import OMAStatements.S_oeis_a133266_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a133266_c2

private lemma bounds (l : List Nat) (h : ∀ x ∈ l, 2 ≤ x) :
    ∀ s : Nat, subsum l s → s ≤ l.sum ∧ (s = 0 ∨ 2 ≤ s) := by
  induction l with
  | nil =>
    intro s hs
    change s = 0 at hs
    simp [hs]
  | cons y t ih =>
    have hy := h y (by simp)
    have ht : ∀ x ∈ t, 2 ≤ x := fun a ha => h a (List.mem_cons_of_mem y ha)
    intro s hs
    rw [List.sum_cons]
    rcases hs with h0 | ⟨u,hu,e⟩
    · have := ih ht s h0
      omega
    · have := ih ht u hu
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a133266_c2.main := by
  classical
  intro l h b
  let r := b+l.sum+1
  have huge : b < r.factorial := by
    have := Nat.self_le_factorial r
    unfold r at *
    omega
  have ok : allowed l b r.factorial := by
    refine ⟨huge, ?_⟩
    intro s hs pos
    have lim := bounds l h s hs
    have dvd := Nat.dvd_factorial pos (show s ≤ r by unfold r; omega)
    apply Nat.not_prime_of_dvd_of_ne (Nat.dvd_add dvd (Nat.dvd_refl s))
    · omega
    · omega
  have ex : ∃ m, allowed l b m := ⟨_,ok⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, Nat.find_min' ex ok, fun _ hk => Nat.find_min' ex hk⟩

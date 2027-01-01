import OMAStatements.S_mo_454661_c2
import Mathlib

namespace TwoTransC2

open OMA.S_mo_454661_c2 Equiv

lemma exists_ne {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : ∃ y : Fin n, y ≠ x := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
  simp at this; omega

lemma invariant_all {n : ℕ} (H : Subgroup (Perm (Fin n))) (hn : 2 ≤ n) (hH : TwoTransitive H)
    (R : Fin n → Fin n → Prop) (hR : ∀ h ∈ H, Preserves h R) (f : Perm (Fin n)) :
    Preserves f R := by
  intro x y hxy
  by_cases hxy' : x = y
  · subst hxy'
    obtain ⟨z, hz⟩ := exists_ne hn x
    obtain ⟨h, hh, h1, -⟩ := hH x z (f x) (f z) (Ne.symm hz) (fun e => hz (f.injective e).symm)
    have := hR h hh x x hxy
    rwa [h1] at this
  · obtain ⟨h, hh, h1, h2⟩ := hH x y (f x) (f y) hxy' (fun e => hxy' (f.injective e))
    have := hR h hh x y hxy
    rwa [h1, h2] at this

lemma some_perm {n : ℕ} (x y x' y' : Fin n) (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∃ σ : Perm (Fin n), σ x = x' ∧ σ y = y' := by
  set y₁ := swap x x' y with hy₁
  have hy₁x' : y₁ ≠ x' := by
    intro e
    have : swap x x' y = swap x x' x := by rw [← hy₁, e, swap_apply_left]
    exact hxy ((swap x x').injective this).symm
  refine ⟨swap y₁ y' * swap x x', ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left]
    exact swap_apply_of_ne_of_ne (Ne.symm hy₁x') hxy'
  · rw [Perm.mul_apply, ← hy₁, swap_apply_left]

lemma alt_two_trans {n : ℕ} (hn : 4 ≤ n) : TwoTransitive (alternatingGroup (Fin n)) := by
  intro x y x' y' hxy hxy'
  obtain ⟨σ, h1, h2⟩ := some_perm x y x' y' hxy hxy'
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · exact ⟨σ, Perm.mem_alternatingGroup.mpr hs, h1, h2⟩
  · have hcard : 1 < ((Finset.univ : Finset (Fin n)) \ {x', y'}).card := by
      have h2' := Finset.card_le_two (a := x') (b := y')
      have := Finset.le_card_sdiff ({x', y'} : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hz hw
    refine ⟨swap z w * σ, ?_, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hzw, hs]
      decide
    · rw [Perm.mul_apply, h1]
      exact swap_apply_of_ne_of_ne (Ne.symm hz.1) (Ne.symm hw.1)
    · rw [Perm.mul_apply, h2]
      exact swap_apply_of_ne_of_ne (Ne.symm hz.2) (Ne.symm hw.2)

end TwoTransC2

theorem OMA.solution : type_of% @OMA.S_mo_454661_c2.main := by
  refine ⟨fun n H hn hH R hR f => TwoTransC2.invariant_all H hn hH R hR f, ?_⟩
  intro n hn
  refine ⟨TwoTransC2.alt_two_trans hn, ?_⟩
  rintro ⟨R, hR⟩
  have hall := TwoTransC2.invariant_all (alternatingGroup (Fin n)) (by omega)
    (TwoTransC2.alt_two_trans hn) R (fun h hh => (hR h).mp hh)
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have hmem := (hR (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)).mpr
    (hall (Equiv.swap _ _))
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap h01] at hmem
  exact absurd hmem (by decide)

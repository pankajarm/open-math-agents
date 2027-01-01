import OMAStatements.S_wp_gan_gross_prasad_conjecture_c2
import Mathlib.Data.Complex.Basic

open OMA.S_wp_gan_gross_prasad_conjecture_c2

theorem OMA.solution : type_of% @OMA.S_wp_gan_gross_prasad_conjecture_c2.main := by
  intro l u v
  have support : ∀ a, Intertwines l u v a → ∀ i, a i ≠ 0 → i.val + v = l + u := by
    intro a ha i hi
    have he := mul_right_cancel₀ hi (ha 2 (by exact two_ne_zero) i)
    have hnat : (2 : ℕ) ^ (i.val + v) = 2 ^ (l+u) := by exact_mod_cast he
    exact Nat.pow_right_injective (by decide : (2 : ℕ) ≥ 2) hnat
  constructor
  · rintro ⟨hl, hu⟩
    let j : Fin (2*l+1) := ⟨l+u-v, by omega⟩
    have hj : j.val + v = l+u := by dsimp [j]; omega
    refine ⟨j, hj, fun a => ⟨fun h => ?_, ?_⟩⟩
    · refine ⟨a j, ?_, ?_⟩
      · intro i
        split
        · next h => rw [h]
        · next hne =>
            by_contra hn
            have he := support a h i hn
            exact hne (Fin.ext (by omega))
      · intro c hc
        simpa using (hc j).symm
    · rintro ⟨c, hc, _⟩ z hz i
      rw [hc]
      split
      · next h => rw [h, hj]
      · simp
  · intro h a ha i
    by_contra hn
    have hs := support a ha i hn
    omega

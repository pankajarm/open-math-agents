import OMAStatements.S_mo_117296_c2
import Mathlib.Init

open OMA.S_mo_117296_c2

theorem OMA.solution : type_of% @OMA.S_mo_117296_c2.main := by
  intro n hn
  have profile (x y : Nat) : (∀ d : Nat, d ∣ n → (d ∣ x ↔ d ∣ y)) ↔
      Nat.gcd n x = Nat.gcd n y := by
    constructor
    · intro h
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left n x)
          ((h _ (Nat.gcd_dvd_left n x)).mp (Nat.gcd_dvd_right n x))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left n y)
          ((h _ (Nat.gcd_dvd_left n y)).mpr (Nat.gcd_dvd_right n y))
    · intro he d hd
      have hq : d ∣ Nat.gcd n x ↔ d ∣ Nat.gcd n y := by rw [he]
      simpa only [Nat.dvd_gcd_iff, hd, true_and] using hq
  refine ⟨profile, ?_⟩
  constructor
  · intro h d hd
    by_cases hnd : n ∣ d
    · exact Or.inr (Nat.dvd_antisymm hd hnd)
    have hnot : ¬ n ∣ 1 := fun hu => Nat.not_le_of_lt hn (Nat.le_of_dvd (by decide) hu)
    have he := h d 1 (iff_of_false hnd hnot)
    rw [Nat.gcd_eq_right hd, Nat.gcd_one_right] at he
    exact Or.inl he
  · intro h x y hxy
    apply (profile x y).mp
    intro d hd
    rcases h d hd with rfl | rfl
    · exact iff_of_true (Nat.one_dvd _) (Nat.one_dvd _)
    · exact hxy

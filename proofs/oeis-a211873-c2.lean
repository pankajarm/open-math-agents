import OMAStatements.S_oeis_a211873_c2
import Mathlib.Init

open OMA.S_oeis_a211873_c2

private theorem liftRoot (b p : Nat) (hd : p ∣ value (b%p)) : p ∣ value b := by
  have id (x t : Nat) :
      value (x+p*t) = value x + p*(t*(4*x+2*p*t+3)) := by
    unfold value
    grind
  have he := id (b%p) (b/p)
  rw [Nat.mod_add_div] at he
  rw [he]
  exact Nat.dvd_add hd (Nat.dvd_mul_right _ _)

private theorem avoid (b p : Nat) (hb : 0 < b) (hq : prime (value b))
    (hp : 1 < p) (hu : p ≤ 7) : ¬ p ∣ value (b%p) := by
  intro hd
  have hh := hq.2 p (liftRoot b p hd)
  unfold value at hh
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a211873_c2.main := by
  constructor
  · intro b _
    have he : numeral b = value b := by
      simp [numeral,value]
      grind
    rw [he]
  · intro b hb hq
    have h2 := avoid b 2 hb hq (by decide) (by decide)
    have h5 := avoid b 5 hb hq (by decide) (by decide)
    have h7 := avoid b 7 hb hq (by decide) (by decide)
    refine ⟨?_,?_,?_,?_,?_⟩
    · by_cases he : b%2 = 0
      · exact he
      rw [show b%2 = 1 by omega] at h2
      exact False.elim (h2 (by decide))
    · intro he
      rw [he] at h5
      exact h5 (by decide)
    · intro he
      rw [he] at h5
      exact h5 (by decide)
    · intro he
      rw [he] at h7
      exact h7 (by decide)
    · intro he
      rw [he] at h7
      exact h7 (by decide)

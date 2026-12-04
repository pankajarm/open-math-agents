import OMAStatements.S_oeis_a327597
import Mathlib

namespace OMA.W213.A327597

open OMA.S_oeis_a327597

theorem key (n : ℕ) (h : 32 < ratio n) : ratio (n + 1) ≤ 32 := by
  have hc : term (n + 2) = (term (n + 1) + term n + 1) / Nat.gcd (term (n + 1) + term n + 1) (term (n + 1)) := by
    rw [term]
  unfold ratio at h ⊢
  set a := term (n + 1) with ha
  set b := term n with hb
  set c := term (n + 2) with hcdef
  have hab : (b : ℝ) < a := by
    by_contra hh
    rw [not_lt] at hh
    have : ((a : ℝ) + b) / ((a : ℝ) - b) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hab' : b < a := by exact_mod_cast hab
  have h31 : (31 : ℝ) * a < 33 * b := by
    rw [lt_div_iff₀ (by linarith)] at h
    linarith
  show ((c : ℝ) + a) / ((c : ℝ) - a) ≤ 32
  set g := Nat.gcd (a + b + 1) a with hg
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  rcases Nat.lt_or_ge 1 g with g2 | g1
  · have : c ≤ a := by
      rw [hc]
      calc (a + b + 1) / g ≤ (a + b + 1) / 2 := Nat.div_le_div_left (by omega) (by omega)
        _ ≤ a := by omega
    have hca : (c : ℝ) ≤ a := by exact_mod_cast this
    have : ((c : ℝ) + a) / ((c : ℝ) - a) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · have g1' : g = 1 := by omega
    have : c = a + b + 1 := by rw [hc, g1', Nat.div_one]
    rw [this]
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have : (0:ℝ) ≤ b := by positivity
    linarith

end OMA.W213.A327597

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327597.main) := by
  rintro ⟨h1, -⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  have h2 := OMA.W213.A327597.key N (hN N le_rfl).1
  have h3 := (hN (N + 1) (by omega)).1
  linarith

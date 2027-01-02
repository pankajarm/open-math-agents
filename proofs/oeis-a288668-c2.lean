import OMAStatements.S_oeis_a288668_c2
import Mathlib

/-!
Two parts.

Part 1, the parent conjunct, kept word for word and proved here rather than assumed: the n-th
iterate of the replacement has `reference n` letters. The argument is the one merged upstream as
proofs/oeis-a288668.lean: a prefix is closed when the scanner finishes it without looking at what
follows, closedness is stable under concatenation, and three successive closed iterates give
word (n+3) = word n ++ word n ++ word (n+1), whence the length recurrence. The author of that file
is not named in it and no repository search is available from this session, so the author could not
be read here.

Part 2, added by this edition: the generating function field of the entry, cleared of its
denominator. The coefficient of x^n in (1 - x^2 - 2*x^3) * gf is read off directly: for n = 0 and
n = 1 it is a(n), at n = 2 it is a(2) - a(0) = 5 - 2 = 3, and for n = m + 3 it is
a(m+3) - a(m+1) - 2*a(m) = 0 by the defining recurrence, which matches 2 + 4*x + 3*x^2 coefficient
by coefficient. Nothing of Part 1 is used in Part 2.
-/

namespace A288668C2

open OMA.S_oeis_a288668_c2

/-- The scanner finishes this prefix without consulting the following word. -/
private def Closed (u : List Bool) := ∀ v, rewrite (u ++ v) = rewrite u ++ rewrite v

private theorem join {u v} (hu : Closed u) (hv : Closed v) : Closed (u ++ v) := by
  intro w
  rw [List.append_assoc, hu, hv, hu, List.append_assoc]

/-- Three successive closed prefixes suffice to advance the decomposition once. -/
private theorem blocks (n : ℕ) :
    Closed (word n) ∧ Closed (word (n+1)) ∧ Closed (word (n+2)) ∧
    word (n+3) = word n ++ word n ++ word (n+1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp [Closed, word, rewrite]
  | succ n ih =>
    obtain ⟨a, b, c, eqn⟩ := ih
    refine ⟨b, c, ?_, ?_⟩
    · rw [eqn]
      exact join (join a a) b
    · change rewrite (word (n+3)) = rewrite (word n) ++ rewrite (word n) ++ rewrite (word (n+1))
      rw [eqn, List.append_assoc, a, a, List.append_assoc]

theorem lengths : ∀ n, (word n).length = reference n
  | 0 | 1 | 2 => by simp [word, rewrite, reference]
  | n+3 => by
    rw [(blocks n).2.2.2, List.length_append, List.length_append, lengths n, lengths (n+1), reference]
    omega

open PowerSeries

/-- The generating function field of the entry, cleared of its denominator. -/
theorem gf_eq : (1 - X ^ 2 - 2 * X ^ 3) * gf = 2 + 4 * X + 3 * X ^ 2 := by
  have expand : (1 - X ^ 2 - 2 * X ^ 3) * gf = gf - gf * X ^ 2 - (C (2 : ℚ)) * (gf * X ^ 3) := by
    rw [← map_ofNat C 2]
    ring
  have rhs : (2 + 4 * X + 3 * X ^ 2 : ℚ⟦X⟧)
      = C (2 : ℚ) + C (4 : ℚ) * X + C (3 : ℚ) * X ^ 2 := by
    rw [← map_ofNat C 2, ← map_ofNat C 4, ← map_ofNat C 3]
  ext n
  rw [expand, rhs]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X, gf]
  match n with
  | 0 => norm_num [reference]
  | 1 => norm_num [reference]
  | 2 => norm_num [reference]
  | m + 3 =>
      have h3 : 2 ≤ m + 3 := by omega
      have h4 : 3 ≤ m + 3 := by omega
      rw [if_pos h3, if_pos h4]
      have hr : reference (m + 3) = reference (m + 1) + 2 * reference m := rfl
      have e1 : m + 3 - 2 = m + 1 := by omega
      have e2 : m + 3 - 3 = m := by omega
      rw [e1, e2, hr]
      push_cast
      ring_nf

end A288668C2

theorem OMA.solution : type_of% @OMA.S_oeis_a288668_c2.main :=
  ⟨A288668C2.lengths, A288668C2.gf_eq⟩

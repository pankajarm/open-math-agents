import OMAStatements.S_oeis_a287439_c2
import Mathlib

-- Edition of oeis-a287439. The namespace OMA.P287439c2 holds the merged parent proof
-- proofs/oeis-a287439.lean, credited in its header to @blakestone-x, with its declarations wrapped
-- in that namespace and its final theorem turned into parent_main; the last lemma adds the
-- generating function of the entry's formula field.

open PowerSeries OMA.S_oeis_a287439_c2

namespace OMA.P287439c2

inductive Tile where
  | a | b | c

def bits : Tile → List Bool
  | .a => [false, false]
  | .b => [true, false, false, false]
  | .c => [false, true, false]

def morph : Tile → List Tile
  | .a => [.b]
  | .b => [.a, .c, .a]
  | .c => [.a, .a]

def expand (s : List Tile) := s.flatMap morph
def decode (s : List Tile) := s.flatMap bits

theorem commute (s : List Tile) : rewrite (decode s) = decode (expand s) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have h (v : List Bool) : rewrite (bits t ++ v) = decode (morph t) ++ rewrite v := by
      cases t <;> rfl
    simpa only [expand, decode, List.flatMap_cons, List.flatMap_append] using
      (h (decode s)).trans (congrArg (decode (morph t) ++ ·) ih)

def orbit : ℕ → List Tile
  | 0 => [.a]
  | n+1 => expand (orbit n)

theorem encode_word (n : ℕ) : word n = decode (orbit n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg rewrite ih).trans (commute _)

def size (s : List Tile) : ℤ := (decode s).length

theorem recurrence (s : List Tile) :
    size (expand (expand (expand s))) = 2 * size (expand s) + 2 * size s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases t <;> simp [expand, size, decode, morph, bits] at ih ⊢ <;> omega

/-- Kimberling's letter-count conjecture, the parent main, proved here and not assumed. -/
theorem parent_main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  intro n
  rw [encode_word]
  show size (orbit n) = reference n
  induction n using reference.induct with
  | case1 | case2 | case3 => decide
  | case4 n ih₁ ih₀ =>
    rw [reference, ← ih₁, ← ih₀]
    exact recurrence (orbit n)

/-- The generating function of the entry, read as an identity in the power series ring. -/
theorem gfEq : gf * (-1 + 2 * X ^ 2 + 2 * X ^ 3) = -2 - 4 * X - 3 * X ^ 2 := by
  have hx : (2 : ℚ⟦X⟧) * X ^ 2 = X ^ 2 * C (2 : ℚ) := by
    rw [← map_ofNat (C : ℚ →+* _) 2]; ring
  have hy : (2 : ℚ⟦X⟧) * X ^ 3 = X ^ 3 * C (2 : ℚ) := by
    rw [← map_ofNat (C : ℚ →+* _) 2]; ring
  rw [hx, hy]
  ext n
  match n with
  | 0 => simp [gf, reference, mul_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_pow',
      ← map_ofNat (C : ℚ →+* _)]
  | 1 => simp [gf, reference, mul_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_pow',
      ← map_ofNat (C : ℚ →+* _)]
  | 2 =>
    simp [gf, reference, mul_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_pow',
      ← map_ofNat (C : ℚ →+* _)]
    norm_num
  | (k+3) =>
    simp [gf, mul_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_pow',
      ← map_ofNat (C : ℚ →+* _), reference]
    push_cast
    ring

end OMA.P287439c2

open OMA.P287439c2 OMA.S_oeis_a287439_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287439_c2.main :=
  ⟨parent_main, gfEq⟩

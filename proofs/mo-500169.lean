import OMAStatements.S_mo_500169
import Mathlib

def OMA.S_mo_500169.fch (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

def OMA.S_mo_500169.Hf (p t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1), (OMA.S_mo_500169.fch ((p - 1) / 2) i) ^ 2 * t ^ i

set_option maxRecDepth 100000 in
theorem OMA.S_mo_500169.check : ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97], ∀ t < p,
    OMA.S_mo_500169.Hf p t % p = ((p - 1) ^ ((p - 1) / 2) * OMA.S_mo_500169.Hf p (1 + (p - 1) * t)) % p := by
  decide

theorem OMA.S_mo_500169.cast_H (p : ℕ) (t : ℕ) :
    OMA.S_mo_500169.H p (t : ZMod p) = ((OMA.S_mo_500169.Hf p t : ℕ) : ZMod p) := by
  unfold OMA.S_mo_500169.H OMA.S_mo_500169.Hf
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  unfold OMA.S_mo_500169.fch
  rw [← Nat.choose_eq_factorial_div_factorial (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp hpr hp2 t
  have : NeZero p := ⟨hpr.ne_zero⟩
  have hmem : p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97] := by
    interval_cases p <;> first | (simp; done) | exact absurd rfl hp2 | (exfalso; revert hpr; norm_num)
  have hc := OMA.S_mo_500169.check p hmem t.val (ZMod.val_lt t)
  have h1 : (1 : ZMod p) - t = ((1 + (p - 1) * t.val : ℕ) : ZMod p) := by
    have : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hpr.one_le, ZMod.natCast_self]; ring
    push_cast [this]
    rw [ZMod.natCast_zmod_val]; ring
  have h2 : ((-1 : ZMod p)) ^ ((p - 1) / 2) = (((p - 1) ^ ((p - 1) / 2) : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_sub hpr.one_le, ZMod.natCast_self]; ring
  rw [h1, h2]
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  rw [OMA.S_mo_500169.cast_H, OMA.S_mo_500169.cast_H, ← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hc


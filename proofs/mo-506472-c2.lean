import OMAStatements.S_mo_506472_c2
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_506472_c2 ZMod Finset AddChar
variable {N : ℕ} [NeZero N]

private lemma oddSaw : Function.Odd (saw (N := N)) := by
  intro j
  rcases eq_or_ne j 0 with rfl | h
  · simp [saw]
  have : NeZero j := ⟨h⟩
  simp only [saw, neg_eq_zero, if_neg h, val_neg_of_ne_zero, Nat.cast_sub j.val_lt.le]
  field_simp [NeZero.ne (N : ℂ)] <;> ring

private lemma rotNe {k : ZMod N} (h : k ≠ 0) : rot k ≠ 1 := by
  unfold rot
  rw [← (stdAddChar (N := N)).map_zero_eq_one, Ne, injective_stdAddChar.eq_iff]
  exact neg_ne_zero.mpr h

variable [Fact (1 < N)]

private lemma sawStep (j : ZMod N) :
    saw (j-1) - saw j = -1 / (N:ℂ) + (if j=0 then 1/2 else 0) +
      (if j=1 then 1/2 else 0) := by
  simp only [saw, sub_eq_zero]
  rcases eq_or_ne j 0 with rfl | h
  · rw [zero_sub, val_neg_of_ne_zero, val_one, Nat.cast_sub (Nat.le_of_lt (Fact.out : 1 < N))]
    simp only [val_zero, Nat.cast_zero, Nat.cast_one, if_true]
    field_simp [NeZero.ne (N : ℂ)] <;> ring
  have hj : (1 : ZMod N).val ≤ j.val := by
    rw [val_one]
    exact Nat.pos_of_ne_zero ((j.val_eq_zero).not.mpr h)
  rw [val_sub hj, Nat.cast_sub hj, val_one, Nat.cast_one, if_neg h]
  field_simp [NeZero.ne (N : ℂ)] <;> ring

private lemma transform (k : ZMod N) : factor (rot k) = -2 * dft saw k := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h := dft_odd_iff.mpr (oddSaw (N := N)) 0
    rw [neg_zero] at h
    simp only [factor, rot, neg_zero, map_zero_eq_one, sub_self, div_zero]
    linear_combination h
  have hz : ∑ j : ZMod N, stdAddChar (-(j*k)) = 0 := by
    simp_rw [mul_comm _ k, ← neg_mul]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))
  have shift : rot k * dft saw k - dft saw k = (1 + rot k)/2 := by
    calc
      _ = ∑ j : ZMod N, stdAddChar (-(j*k)) * (saw (j-1) - saw j) := by
        simp only [dft_apply, smul_eq_mul, mul_sum, mul_sub, sum_sub_distrib]
        congr 1
        refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j => ?_
        rw [show (Equiv.addRight (1 : ZMod N)) j = j + 1 by rfl, add_sub_cancel_right, ← mul_assoc, rot,
          ← AddChar.map_add_eq_mul, show -k + -(j*k) = -((j+1)*k) by ring]
      _ = _ := by
        simp only [sawStep, mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_mul]
        simp [hz, rot, map_zero_eq_one]
        <;> ring
  apply (div_eq_iff (sub_ne_zero.mpr (rotNe hk).symm)).mpr
  linear_combination -2 * shift

theorem OMA.solution : type_of% @OMA.S_mo_506472_c2.main := by
  intro N hn hN a
  constructor
  · intro k hk
    refine ⟨rotNe hk, rotNe fun h => hk ?_⟩
    simpa using congrArg (fun t => (a⁻¹).val * t) h
  have hsum : (∑ k : ZMod N, dft saw k * dft saw (a.val*k)) =
      -(N : ℂ) * ∑ j : ZMod N, saw j * saw (a.val*j) := by
    calc
      _ = ∑ k : ZMod N, ∑ j : ZMod N, stdAddChar (-(k*(a.val*j))) * dft saw k * saw j := by
        refine sum_congr rfl fun k _ => ?_
        rw [dft_apply saw (a.val*k), mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [show k*(a.val*j) = j*(a.val*k) by ring, smul_eq_mul]
        ring
      _ = ∑ j : ZMod N, dft (dft saw) (a.val*j) * saw j := by
        rw [sum_comm]
        simp only [← sum_mul, dft_apply, smul_eq_mul]
      _ = _ := by
        rw [mul_sum, dft_dft]
        refine sum_congr rfl fun j _ => ?_
        simp only [smul_eq_mul, oddSaw (a.val*j)]
        ring
  rw [sum_erase _]
  · have hfac (k : ZMod N) : factor (rot k) * factor (rot (a.val*k)) =
        4 * (dft saw k * dft saw (a.val*k)) := by
      rw [transform, transform]
      ring
    simp_rw [hfac]
    rw [← mul_sum, hsum]
    field_simp [NeZero.ne (N : ℂ)] <;> ring
  · simp [factor, rot, map_zero_eq_one]

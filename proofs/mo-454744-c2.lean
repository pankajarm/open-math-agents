import OMAStatements.S_mo_454744_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_454744_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_454744_c2.main := by
  intro a b c d e f _ha hd ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  let A := a*c-b^2
  let B := 2*a*e-2*b*d
  let C := a*f-d^2
  let m := k+1+B.natAbs+C.natAbs
  have hA : 1 ≤ A := by unfold A; omega
  have linear (N : ℕ) (hn : m ≤ N) : 1 ≤ A*(N:ℤ)+B := by
    have h0 := mul_le_mul_of_nonneg_right hA (Int.natCast_nonneg N)
    unfold m at hn
    rw [one_mul] at h0
    omega
  have expandDisc (N : ℕ) :
      disc a b c d e f N = (A*(N:ℤ)+B)*N + C := by
    unfold disc A B C
    ring
  refine ⟨m,?_,?_⟩
  · intro N hn
    have hkN : k+1 ≤ N := by unfold m at hn; omega
    have hnR : (k:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hkN
    have hp : 0 < (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hN : 0 < (N:ℝ) := hp.trans_le hnR
    refine ⟨one_div_pos.mpr hN,(one_div_le_one_div_of_le hp hnR).trans_lt hk,?_,?_⟩
    · rintro ⟨u,v,w,z⟩
      have iff : (w:ℝ) = 1 / (N:ℝ) * v ↔ (N:ℤ)*w = v := by
        rw [div_mul_eq_mul_div,one_mul,eq_div_iff hN.ne',mul_comm]
        exact_mod_cast Iff.rfl
      simp only [lies,iff,integralPair,Prod.mk.injEq]
      constructor
      · rintro ⟨hv,hz⟩
        refine ⟨(u,w),⟨rfl,hv,rfl,hz.symm⟩,?_⟩
        intro y hy
        exact Prod.ext hy.1 hy.2.2.1
      · rintro ⟨y,⟨_,hv,hw,hz⟩,_⟩
        exact ⟨hw ▸ hv,hz.symm⟩
    · rw [expandDisc]
      have hh := mul_le_mul_of_nonneg_right (linear N hn) (Int.natCast_nonneg N)
      rw [one_mul] at hh
      unfold m at hn
      omega
  · intro i j hij
    have hlt : ((m+i:ℕ):ℤ) < ((m+j:ℕ):ℤ) := by omega
    have h0 := linear (m+i) (by omega)
    have hpos : 0 < A*((m+i:ℕ):ℤ)+B + A*((m+j:ℕ):ℤ) :=
      add_pos_of_pos_of_nonneg (by omega)
        (mul_nonneg (by omega) (Int.natCast_nonneg _))
    have hv := mul_pos (sub_pos.mpr hlt) hpos
    change disc a b c d e f (m+i) < disc a b c d e f (m+j)
    rw [expandDisc,expandDisc]
    linarith

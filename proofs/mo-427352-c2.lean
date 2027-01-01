import OMAStatements.S_mo_427352_c2
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_427352_c2

theorem OMA.solution : type_of% @OMA.S_mo_427352_c2.main := by
  intro G _ z y p q a b comm hz gen rel bez
  let w := z ^ a * y ^ b
  have hc := (comm.zpow_left a).zpow_right b
  have wp : w ^ p = z := by
    unfold w
    rw [hc.mul_zpow, zpow_comm y b p, rel, ← zpow_mul, ← zpow_mul,
      ← zpow_add, bez, zpow_one]
  have wq : w ^ q = y := by
    have bez' : p*a + b*q = 1 := by rw [Int.mul_comm p a, Int.mul_comm b q, bez]
    unfold w
    rw [hc.mul_zpow, zpow_comm z a q, ← rel, ← zpow_mul, ← zpow_mul,
      ← zpow_add, bez', zpow_one]
  refine ⟨wp, wq, ?_, ?_⟩
  · intro m n h
    change w ^ m = w ^ n at h
    apply hz
    change z ^ m = z ^ n
    rw [← wp, zpow_comm w p m, h, zpow_comm w n p]
  · intro x
    obtain ⟨i,j,h⟩ := gen x
    refine ⟨p*i+q*j, ?_⟩
    change w ^ (p*i+q*j) = x
    rw [zpow_add, zpow_mul, zpow_mul, wp, wq, ← h]

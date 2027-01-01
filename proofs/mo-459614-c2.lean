import OMAStatements.S_mo_459614_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_459614_c2

theorem OMA.solution : type_of% @OMA.S_mo_459614_c2.main := by
  intro N S T _ _ k J p η hex hj ht hp hη
  obtain ⟨g, hg⟩ := (hex 240).mpr ((hj 240).mpr ⟨1, rfl⟩)
  have div (x : N) : (240 : ℤ) ∣ k x :=
    (hj _).mp ((hex _).mp ⟨x, rfl⟩)
  have coord (x : N) (n : ℤ) : tors (x - n • g) ↔ k x = 240 * n := by
    rw [← ht, map_sub, map_zsmul, hg, Int.zsmul_eq_mul, mul_comm n]
    omega
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hg]
    rfl
  · intro x h
    obtain ⟨n, hn⟩ := div x
    rw [hp, hn] at h ⊢
    omega
  · intro x
    obtain ⟨n, hn⟩ := div x
    refine ⟨n, (coord x n).mpr hn, ?_⟩
    intro m hm
    have := (coord x m).mp hm
    omega
  · intro x n
    rw [coord, hp]
    omega
  · intro n
    obtain ⟨s, hs⟩ := hη (n • g)
    refine ⟨s, hs, ?_⟩
    rw [hs, hp, map_zsmul, hg, Int.zsmul_eq_mul]
    omega

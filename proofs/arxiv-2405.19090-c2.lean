import OMAStatements.S_arxiv_2405_19090_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090_c2.main := by
  classical
  intro I V inst modl v T adj H sym nondeg inv span gram x hx
  obtain ⟨y, hy⟩ := Classical.not_forall.mp (show ¬∀ z, H x z = 0 from fun h => hx (nondeg x h))
  obtain ⟨s, a, ex⟩ := span x
  obtain ⟨t, b, ey⟩ := span y
  obtain ⟨n, Z, factor⟩ := gram (s ∪ t)
  let q (k : Fin n) := ∑ i ∈ s, a i * Z i k
  have one (j : I) (hj : j ∈ s ∪ t) :
      H x (T j v) = ∑ k : Fin n, q k * Z j k := by
    rw [sym, ex, map_sum]
    simp only [map_smul, smul_eq_mul]
    unfold q
    simp only [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sym (T j v), inv, factor i (mem_union_left _ hi) j hj, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have many (w : V) (u : Finset I) (c : I → ℝ)
      (ew : w = ∑ i ∈ u, c i • T i v) (hu : u ⊆ s ∪ t) :
      H x w = ∑ k : Fin n, q k * (∑ j ∈ u, c j * Z j k) := by
    rw [ew, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [one j (hu hj), Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have xx : H x x = ∑ k : Fin n, q k * q k := many x s a ex (subset_union_left)
  rw [xx]
  refine lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) ?_
  intro hz
  have vanish := (sum_mul_self_eq_zero_iff univ q).mp hz.symm
  apply hy
  rw [many y t b ey subset_union_right]
  exact sum_eq_zero fun k hk => by rw [vanish k hk, zero_mul]

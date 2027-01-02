import OMAStatements.S_arxiv_2311_01234_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2311_01234_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01234_c2.main := by
  intro V I s u tail positive budget residual ε ep
  let δ := ε/2
  have dp : 0 < δ := half_pos ep
  have ds : 0 < δ^2 := sq_pos_of_pos dp
  have one (n k : ℕ) :
      δ*(I (u n k))^2 ≤ δ^2 * I (fun v => (u n k v)^2) +
        I (fun v => (s k v*u n k v)^2) := by
    let r := δ * I (u n k)
    have expand : (fun v => (r-(δ^2+(s k v)^2)*u n k v)^2 / (δ^2+(s k v)^2)) =
        r^2 • (fun v => 1/(δ^2+(s k v)^2)) - (2*r) • u n k +
        δ^2 • (fun v => (u n k v)^2) + (fun v => (s k v*u n k v)^2) := by
      funext v
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      have ne := (add_pos_of_pos_of_nonneg ds (sq_nonneg (s k v))).ne'
      field_simp
      ring
    have p := positive n k δ r dp
    rw [expand] at p
    simp only [map_add,map_sub,map_smul,smul_eq_mul] at p
    have b := mul_le_mul_of_nonneg_left (tail k δ dp) (sq_nonneg r)
    have h : r^2*(1/δ) = δ*(I (u n k))^2 := by
      unfold r
      field_simp
    rw [h] at b
    unfold r at p b
    linarith only [p,b]
  obtain ⟨N,hN⟩ := residual (δ^2) ds
  refine ⟨N,?_⟩
  intro n hn T
  have summed := Finset.sum_le_sum (s:=T) (fun i _ => one n i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at summed
  apply lt_of_mul_lt_mul_left _ dp.le
  have mass := mul_le_mul_of_nonneg_left (budget n T) ds.le
  have goal : δ*ε = δ^2+δ^2 := by unfold δ; ring
  rw [goal]
  linarith only [summed,mass,hN n hn T]

import OMAStatements.S_arxiv_2601_11271_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic

open OMA.S_arxiv_2601_11271_c2

open Finset

private theorem concentrate {W : Type} {d : ℕ} {L : W → Finset W} {m : W → W → ℕ}
    {D U r : Dims W} (h : WeylRanks L m D U r) (c : ∀ w j, j ≠ d → D w j = 0) :
    (∀ w j, r w j = 0) ∧ (∀ w j, j ≠ d → U w j = 0) := by
  have van (w j) (ne : j ≠ d) : U w j = 0 ∧ r w j = 0 ∧ r w (j+1) = 0 := by
    have e := (h w).2 j
    have sum : (∑ t ∈ L w, m w t * D t j) = 0 :=
      sum_eq_zero (fun i _ => by rw [c i j ne,mul_zero])
    rw [sum,c w j ne] at e
    omega
  refine ⟨?_,fun w j e => (van w j e).1⟩
  intro w j
  by_cases e : j ≠ d
  · exact (van w j e).2.1
  cases j with
  | zero => exact (h w).1
  | succ i => exact (van w i (by omega)).2.2

private theorem middle (d : ℕ) (f : ℕ → ℕ) (c : ∀ j, j ≠ d → f j = 0) :
    euler d f = (-1 : ℤ)^d * f d := by
  unfold euler
  rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  intro i _ ne
  rw [c i ne,Nat.cast_zero,mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_11271_c2.main := by
  intro W d ht L m D E U V r s lt u v c eq
  obtain ⟨rz,uc⟩ := concentrate (d := d) u (fun w j e => (c w j e).1)
  obtain ⟨sz,vc⟩ := concentrate (d := d) v (fun w j e => (c w j e).2)
  have uv : U = V := by
    funext w j
    by_cases e : j = d
    · subst j
      have g := eq w
      rw [middle d _ (uc w),middle d _ (vc w)] at g
      have z : (-1 : ℤ)^d ≠ 0 := pow_ne_zero _ (by decide)
      exact Nat.cast_injective (mul_left_cancel₀ z g)
    rw [uc w j e, vc w j e]
  have de : D = E := by
    funext w j
    induction w using WellFounded.induction (measure ht).wf with
    | h w ih =>
      have h1 := (u w).2 j
      have h2 := (v w).2 j
      have t : (∑ i ∈ L w, m w i * D i j) = ∑ i ∈ L w, m w i * E i j := by
        apply sum_congr rfl
        intro i hi
        rw [ih i (lt w i hi)]
      rw [t,rz,rz,uv] at h1
      rw [sz,sz] at h2
      exact Nat.add_right_cancel (h1.trans h2.symm)
  exact ⟨fun w j => ⟨rz w j,sz w j⟩, uv, de, by rw [de]⟩

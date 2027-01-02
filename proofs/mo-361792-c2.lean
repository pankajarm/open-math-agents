import OMAStatements.S_mo_361792_c2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

open OMA.S_mo_361792_c2

open Polynomial
variable {n : ℕ}

private theorem act (a : Params n) (v : Plane) (l : List (Fin n)) (h : l.Nodup) :
    l.foldr (root a) v =
      (v.1 + X^(n%2) * (∑ i ∈ l.toFinset, C (a i) * X^i.val) * v.2,v.2) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [List.foldr_cons,ih hl,List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
    simp only [root,Prod.mk.injEq,and_true,pow_add]
    ring

private theorem formula (a : Params n) (v : Plane) :
    product a v = (v.1 + X^(n%2) * poly a * v.2,v.2) := by
  unfold product
  rw [act a v _ (Finset.nodup_toList _)]
  simp [poly]

private theorem project (a : Params n) : bott a = lattice a := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [formula]
    change X^(n+n%2) ∣ u.1 + _ - _
    rw [add_sub_cancel_right]
    exact hu
  intro hv
  refine ⟨(v.1 - X^(n%2) * poly a * v.2,v.2),hv,?_⟩
  rw [formula]
  simp

private theorem coeffAt (a : Params n) (i : Fin n) :
    (poly a).coeff i.val = a i := by
  rw [poly,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ h
  rw [coeff_C_mul_X_pow,if_neg (fun e => h (Fin.ext e.symm))]

private theorem unique (a b : Params n) (eq : lattice b = lattice a) : b = a := by
  have hv : (X^(n%2) * poly b,1) ∈ lattice b := by simp [lattice]
  rw [eq] at hv
  change X^(n+n%2) ∣ X^(n%2) * poly b - X^(n%2) * poly a * 1 at hv
  rw [mul_one,← mul_sub] at hv
  obtain ⟨q,hq⟩ := hv
  funext i
  have e := congrArg (fun p : ℂ[X] => p.coeff (i.val+n%2)) hq
  rw [coeff_X_pow_mul,coeff_sub,coeffAt,coeffAt,coeff_X_pow_mul',
    if_neg (by omega),sub_eq_zero] at e
  exact e

theorem OMA.solution : type_of% @OMA.S_mo_361792_c2.main := by
  intro n a
  have eq (b : Params n) : bott b = lattice a ↔ b = a := by
    rw [project]
    exact ⟨unique a b,fun h => congrArg lattice h⟩
  have one : Nat.card {b : Params n // bott b = lattice a} = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨⟨a,(eq a).mpr rfl⟩,fun v => Subtype.ext ((eq v.1).mp v.2)⟩
  refine ⟨formula a,eq,one,?_⟩
  intro H B S loc inj hs hb
  apply inj
  rw [hb,one,hs]
  rfl

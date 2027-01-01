import OMAStatements.S_mo_500872_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

open OMA.S_mo_500872_c2

namespace Nodal500872
variable {K : Type} [Field K]

lemma agree {a b : Chart K} (h : edge a b) : phi a = phi b := by
  obtain ⟨hi,hj,hv,hz⟩ := h
  simp only [phi,hi,hj,← hz,pow_succ,Prod.mk.injEq,and_true]
  constructor
  · calc
      _ = a.u * (a.u * a.v)^a.i * (a.v * b.u) := by rw [hv,mul_one]
      _ = _ := by ring
  · calc
      _ = a.v * ((a.u*a.v)^b.j * (b.u * b.v)) := by rw [← hz]
      _ = b.v * (a.u*a.v)^b.j * (a.v * b.u) := by ring
      _ = _ := by rw [hv,mul_one]

lemma invariant {a b : Chart K} (h : glued a b) : phi a = phi b := by
  induction h with
  | rel _ _ h => exact agree h
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h g => exact h.trans g

lemma normalize (k : ℕ) (a : Chart K) (hk : a.i + a.j = k) (hx : (phi a).1 ≠ 0) :
    glued a ⟨0,k,(phi a).1,(phi a).2.2 / (phi a).1⟩ := by
  obtain ⟨i,j,u,v⟩ := a
  change i + j = k at hk
  induction i generalizing j u v with
  | zero =>
    rw [zero_add] at hk
    subst j
    simp only [phi,pow_zero,mul_one] at hx ⊢
    rw [mul_div_cancel_left₀ v hx]
    exact .refl _
  | succ i ih =>
    let a : Chart K := ⟨i+1,j,u,v⟩
    let b : Chart K := ⟨i,j+1,u*(u*v),u⁻¹⟩
    have hu : u ≠ 0 := by intro h; simp [phi,h] at hx
    have link : edge b a := by
      refine ⟨rfl,rfl,inv_mul_cancel₀ hu,?_⟩
      change u * (u*v) * u⁻¹ = u*v
      rw [mul_comm u (u*v), mul_assoc, mul_inv_cancel₀ hu, mul_one]
    have eq := agree link
    change glued a ⟨0,k,(phi a).1,(phi a).2.2 / (phi a).1⟩
    rw [← eq]
    exact .trans _ b _ (.symm _ _ (.rel _ _ link))
      (ih (j+1) (u*(u*v)) u⁻¹ (by change (phi b).1 ≠ 0; rwa [eq]) (by omega))

end Nodal500872
open Nodal500872

theorem OMA.solution : type_of% @OMA.S_mo_500872_c2.main := by
  intro K _ k
  refine ⟨?_,?_,?_⟩
  · intro x y z
    constructor
    · intro h
      by_cases hx : x = 0
      · have hz : z = 0 := by
          by_contra hz
          exact pow_ne_zero (k+1) hz (by rw [← h,hx,zero_mul])
        exact ⟨⟨k,0,0,y⟩,rfl,by simp [phi,hx,hz]⟩
      · have he : x * (z / x) = z := mul_div_cancel₀ z hx
        refine ⟨⟨0,k,x,z/x⟩,zero_add _,?_⟩
        simp only [phi,he,pow_zero,mul_one,Prod.mk.injEq,true_and,and_true]
        apply mul_left_cancel₀ hx
        rw [← mul_assoc, he, h, pow_succ, mul_comm]
    · rintro ⟨a,ha,eq⟩
      simp only [phi, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      rw [← ha,pow_succ,pow_add]
      ring
  · intro a b ha hb hn
    refine ⟨fun eq => ?_, invariant⟩
    by_cases hx : (phi a).1 = 0
    · have hz : (phi a).2.2 = 0 := by
        change a.u * (a.u * a.v)^a.i = 0 at hx
        change a.u * a.v = 0
        by_contra hz
        exact mul_ne_zero (left_ne_zero_of_mul hz) (pow_ne_zero _ hz) hx
      have right (c : Chart K) (hc : c.i + c.j = k) (h : phi c = phi a) :
          c = ⟨k,0,0,(phi a).2.1⟩ := by
        have hy : (phi c).2.1 ≠ 0 := by
          rw [h]
          exact fun hh => hn (Prod.ext hx (Prod.ext hh hz))
        have zero : c.u*c.v = 0 := by change (phi c).2.2 = 0; rwa [h]
        have j : c.j = 0 := by
          by_contra hj
          simp [phi,zero,zero_pow hj] at hy
        have hu : c.u = 0 := (mul_eq_zero.mp zero).resolve_right
          (by intro hv; simp [phi,hv] at hy)
        rw [← h]
        obtain ⟨i,j',u,v⟩ := c
        change i + j' = k at hc
        change j' = 0 at j
        change u = 0 at hu
        subst j' u
        simp [phi,← hc]
      have ab := (right a ha rfl).trans (right b hb eq.symm).symm
      rw [ab]
      exact .refl _
    · have ga := normalize k a ha hx
      have gb := normalize k b hb (by rwa [← eq])
      rw [eq] at ga
      exact .trans _ _ _ ga (.symm _ _ gb)
  · rintro ⟨i,j,u,v⟩ hk hp
    change i+j = k at hk
    simp only [phi,Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,hz⟩
      rcases mul_eq_zero.mp hz with h|h
      · by_cases hj : j = 0
        · simp [hj] at hy
          exact Or.inr ⟨hy,by omega⟩
        · exact Or.inl ⟨h,Nat.pos_of_ne_zero hj⟩
      · by_cases hi : i = 0
        · simp [hi] at hx
          exact Or.inl ⟨hx,by omega⟩
        · exact Or.inr ⟨h,Nat.pos_of_ne_zero hi⟩
    · rintro (⟨rfl,hj⟩|⟨rfl,hi⟩)
      · simp [zero_pow hj.ne']
      · simp [zero_pow hi.ne']

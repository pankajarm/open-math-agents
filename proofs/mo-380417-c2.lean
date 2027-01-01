import OMAStatements.S_mo_380417_c2
import Mathlib.Algebra.Ring.Action.Field
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Group.Subgroup.Basic

open OMA.S_mo_380417_c2

namespace ChenFiber

variable {G : Type} [Group G] (D : Subgroup G) {L : Type} [Field L]
  [MulSemiringAction D L]

private noncomputable def localValue (x : G) (z : L) (y : G) : L := by
  classical
  exact if h : x⁻¹ * y ∈ D then (⟨x⁻¹ * y, h⟩ : D)⁻¹ • z else 0

private theorem mem (x : G) (z : L) : localValue D x z ∈ fiber D L := by
  classical
  intro y d
  unfold localValue
  rw [← mul_assoc]
  by_cases h : x⁻¹ * y ∈ D
  · have hm := D.mul_mem h d.property
    rw [dif_pos hm, dif_pos h]
    change ((⟨x⁻¹ * y, h⟩ : D) * d)⁻¹ • z = _
    rw [mul_inv_rev, mul_smul]
  · rw [dif_neg ((D.mul_mem_cancel_right d.property).not.mpr h), dif_neg h, smul_zero]

private theorem atSelf (x : G) (z : L) : localValue D x z x = z := by
  classical
  unfold localValue
  rw [dif_pos (show x⁻¹ * x ∈ D by simp)]
  have h : (⟨x⁻¹ * x, by simp⟩ : D) = 1 := Subtype.ext (inv_mul_cancel _)
  rw [h, inv_one, one_smul]

private theorem along (x y : G) (h : x⁻¹ * y ∈ D) (f : fiber D L) :
    f.val y = (⟨x⁻¹ * y, h⟩ : D)⁻¹ • f.val x := by
  have e := f.property x (⟨x⁻¹ * y, h⟩ : D)
  change f.val (x * (x⁻¹ * y)) = _ at e
  rwa [mul_inv_cancel_left] at e

end ChenFiber

open ChenFiber

theorem OMA.solution : type_of% @OMA.S_mo_380417_c2.main := by
  intro G _ I D hID L _ _ hker
  have surj (x : G) : Function.Surjective (fun f : fiber D L => f.val x) :=
    fun z => ⟨⟨localValue D x z, ChenFiber.mem D x z⟩, atSelf D x z⟩
  have sep (x y : G) : (∀ f : fiber D L, f.val x = 0 ↔ f.val y = 0) ↔ x⁻¹ * y ∈ D := by
    constructor
    · intro ha
      by_contra hn
      have hy : localValue D x (1 : L) y = 0 := by
        classical
        exact dif_neg hn
      have hx : localValue D x (1 : L) x = 0 :=
        (ha ⟨_, ChenFiber.mem D x (1 : L)⟩).mpr hy
      exact one_ne_zero ((atSelf D x (1 : L)).symm.trans hx)
    · intro h f
      rw [along D x y h f]
      constructor
      · intro hx
        rw [hx, smul_zero]
      · intro hy
        simpa using congrArg (fun z : L => (⟨x⁻¹ * y, h⟩ : D) • z) hy
  refine ⟨?_, surj, sep, ?_⟩
  · intro a f hf g d
    exact (congrArg f (mul_assoc a g (d : G)).symm).trans (hf (a * g) d)
  · intro x y
    constructor
    · intro he
      have hd := (sep x y).mp (fun f => by rw [he f])
      let d : D := ⟨x⁻¹ * y, hd⟩
      apply (hker d).mp
      intro z
      obtain ⟨f, rfl⟩ := surj x z
      have eq : f.val x = d⁻¹ • f.val x := (he f).trans (along D x y hd f)
      exact (congrArg (fun w : L => d • w) eq).trans (smul_inv_smul _ _)
    · intro hi f
      have hd := hID hi
      rw [along D x y hd f]
      exact ((hker ((⟨x⁻¹ * y, hd⟩ : D)⁻¹)).mpr (I.inv_mem hi) _).symm

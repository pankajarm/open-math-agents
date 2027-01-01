import OMAStatements.S_mo_138724_c2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_138724_c2.main := by
  intro R V W U Z _ _ _ _ _ _ _ _ _ d e a b comm L
  have h : range d ≤ (range e).comap b := by
    rintro _ ⟨v, rfl⟩
    exact ⟨a v, (comm v).symm⟩
  let δ := (range d).mapQ (range e) b h
  have cond (w : W) (u : U) : (w, u) ∈ L ↔ b w = e u := by
    simp [L, sub_eq_add_neg, ← sub_eq_zero]
  have compat (z : L) : b z.val.1 = e z.val.2 := (cond _ _).mp z.property
  let Q := (range d).mkQ.comp ((LinearMap.fst R W U).comp L.subtype)
  have hz (z : L) : Q z ∈ ker δ := by
    apply mem_ker.mpr
    change (range e).mkQ (b z.val.1) = 0
    exact (Submodule.Quotient.mk_eq_zero (range e)).mpr ⟨z.val.2, (compat z).symm⟩
  let H := Q.codRestrict (ker δ) hz
  have rel (z : L) (v : V) (he : b z.val.1 = b (d v)) :
      ∃ t, e t = 0 ∧ z.val.2 = a v + t := by
    refine ⟨z.val.2 - a v, ?_, by abel⟩
    rw [map_sub, ← compat z, he, comm, sub_self]
  refine ⟨δ, H, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨w, rfl⟩ := (range d).mkQ_surjective s
    change (range e).mkQ (b w) = 0 at hs
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero (range e)).mp hs
    exact ⟨⟨(w,u), (cond w u).mpr hu.symm⟩, rfl⟩
  · intro z
    rw [← Subtype.val_inj]
    change (range d).mkQ z.val.1 = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨t, ht, ht'⟩ := rel z v (congrArg b hv.symm)
      exact ⟨v, t, ht, Prod.ext hv.symm ht'⟩
    · rintro ⟨v, t, _, ht⟩
      exact ⟨v, (congrArg Prod.fst ht).symm⟩
  · intro z
    constructor
    · rintro ⟨w, hw, he⟩
      change (range d).mkQ z.val.1 = (range d).mkQ w at he
      have hq : (range d).mkQ (z.val.1 - w) = 0 := by rw [map_sub, he, sub_self]
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero (range d)).mp hq
      exact ⟨v, rel z v (by rw [hv, map_sub, hw, sub_zero])⟩
    · rintro ⟨v, t, ht, hu⟩
      refine ⟨z.val.1 - d v, ?_, ?_⟩
      · rw [map_sub, compat z, hu, map_add, ht, add_zero, comm, sub_self]
      · have hq : (range d).mkQ (d v) = 0 := (Submodule.Quotient.mk_eq_zero (range d)).mpr ⟨v, rfl⟩
        rw [map_sub, hq, sub_zero]
        rfl

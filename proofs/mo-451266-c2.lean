import OMAStatements.S_mo_451266_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic

open OMA.S_mo_451266_c2

theorem OMA.solution : type_of% @OMA.S_mo_451266_c2.main := by
  intro B E F _ _ _ _ _ _ b e f i hi ri toE toF
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.toLinearMap.comp i, ⟨u.injective.comp hi.1, ?_⟩, ?_⟩
    · intro n M
      exact (hu.2 n (fun a c => i (M a c))).trans (hi.2 n M)
    · intro T hT fixT y
      let S := u.symm.toLinearMap.comp (T.comp u.toLinearMap)
      have hS : Contracts f f S := by
        intro n M
        change f n (fun a c => u.symm (T (u (M a c)))) ≤ f n M
        have rev := hu.2 n (fun a c => u.symm (T (u (M a c))))
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at rev
        rw [← rev]
        exact (hT n (fun a c => u (M a c))).trans (hu.2 n M).le
      have fs (x : B) : S (i x) = i x := by
        change u.symm (T (u (i x))) = i x
        have hh : T (u (i x)) = u (i x) := fixT x
        rw [hh, u.symm_apply_apply]
      have h : u.symm (T (u (u.symm y))) = u.symm y := ri S hS fs (u.symm y)
      rw [u.apply_symm_apply] at h
      exact u.symm.injective h
  · rintro ⟨j, hj, rj⟩
    obtain ⟨u, hu, ui⟩ := toE i hi j (fun n M => (hj.2 n M).le)
    obtain ⟨v, hv, vj⟩ := toF j hj i (fun n M => (hi.2 n M).le)
    have vu : ∀ x, v (u x) = x := ri (v.comp u)
      (fun n M => (hv n (fun a c => u (M a c))).trans (hu n M))
      (fun x => (congrArg v (ui x)).trans (vj x))
    have uv : ∀ y, u (v y) = y := rj (u.comp v)
      (fun n M => (hu n (fun a c => v (M a c))).trans (hv n M))
      (fun x => (congrArg u (vj x)).trans (ui x))
    let w : F ≃ₗ[ℂ] E := { u with invFun := v, left_inv := vu, right_inv := uv }
    refine ⟨w, w.injective, ?_⟩
    intro n M
    refine le_antisymm (hu n M) ?_
    have h := hv n (fun a c => u (M a c))
    simp only [vu] at h
    exact h

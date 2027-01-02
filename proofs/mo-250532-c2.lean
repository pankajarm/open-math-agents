import OMAStatements.S_mo_250532_c2
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Real.Basic

open OMA.S_mo_250532_c2

theorem OMA.solution : type_of% @OMA.S_mo_250532_c2.main := by
  intro G X V S _ _ _ _ _ _ _ ev push J D b R T Λ κ he hp hd hr hb ht g x
  have hc (u v w : S) : curvatureComm D (push g u) (push g v) (push g w) =
      push g (curvatureComm D u v w) := by
    unfold curvatureComm
    rw [hd, hd, hd, hd, hd, hd, ← map_sub (push g) (D u v) (D v u), hd, map_sub, map_sub]
  have hR (v w : V) :
      R (g • x) (J g x v) (J g x w) = (J g x).conj (R x v w) := by
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := (J g x).surjective z
    obtain ⟨u, rfl⟩ := he x z
    obtain ⟨v, rfl⟩ := he x v
    obtain ⟨w, rfl⟩ := he x w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hr,
      ← hp g x v, ← hp g x w, ← hp g x u, hr, hc, hp]
  have hric (v w : V) : ric (R (g • x)) (J g x v) (J g x w) = ric (R x) v w := by
    simp only [ric, LinearMap.compr₂_apply, hR, LinearMap.trace_conj']
  have hraise : (b (g • x)).symm.toLinearMap.comp (ric (R (g • x))) =
      (J g x).conj ((b x).symm.toLinearMap.comp (ric (R x))) := by
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := (J g x).surjective v
    apply (b (g • x)).injective
    apply LinearMap.ext
    intro w
    obtain ⟨w, rfl⟩ := (J g x).surjective w
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hric, hb]
  have hs : scalar (b (g • x)) (R (g • x)) = scalar (b x) (R x) := by
    unfold scalar
    rw [hraise, LinearMap.trace_conj']
  have hE (v w : V) : einstein (b (g • x)) (R (g • x)) Λ (J g x v) (J g x w) =
      einstein (b x) (R x) Λ v w := by
    simp only [einstein, hric, hs, hb]
  refine ⟨hR, hric, hs, hE, ?_⟩
  constructor
  · intro h v w
    obtain ⟨v, rfl⟩ := (J g x).surjective v
    obtain ⟨w, rfl⟩ := (J g x).surjective w
    rw [hE, ht, h]
  · intro h v w
    rw [← hE v w, h, ht]

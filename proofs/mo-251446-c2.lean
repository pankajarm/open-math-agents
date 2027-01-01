import OMAStatements.S_mo_251446_c2
import Mathlib.LinearAlgebra.Dimension.DivisionRing
open OMA.S_mo_251446_c2 MvPolynomial Projectivization Module
open scoped LinearAlgebra.Projectivization

theorem OMA.solution : type_of% @OMA.S_mo_251446_c2.main := by
  intro K _ n d P Q hPQ
  have h : Function.Injective (pencil P Q) :=
    (linearIndependent_pair_iff_ne.mpr hPQ).fintypeLinearCombination_injective
  refine ⟨h, Projectivization.map_injective (pencil P Q) h, ?_, ?_, ?_⟩
  · rw [Projectivization.map_mk]
    have ha : pencil P Q ![1,0] = P.rep := by
      simp [pencil, Fintype.linearCombination_apply, Fin.sum_univ_two]
    simpa only [ha] using (mk_rep P)
  · rw [Projectivization.map_mk]
    have hb : pencil P Q ![0,1] = Q.rep := by
      simp [pencil, Fintype.linearCombination_apply, Fin.sum_univ_two]
    simpa only [hb] using (mk_rep Q)
  · intro z m
    let R := Projectivization.map (pencil P Q) h z
    have hR : R.rep.val ≠ 0 := fun e => R.rep_nonzero (Subtype.ext e)
    have inj : Function.Injective (times R.rep m) := by
      intro F G eq
      have u : R.rep.val * F.val = R.rep.val * G.val := congrArg Subtype.val eq
      exact Subtype.ext (mul_left_cancel₀ hR u)
    have : Module.Finite K (H K n (d+m)) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (n+1)) K (d+m))
    have hdim := (LinearMap.range (times R.rep m)).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj inj] at hdim
    exact hdim

import OMAStatements.S_mo_53898_c2
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
open OMA.S_mo_53898_c2 Topology

set_option maxHeartbeats 650000 in
theorem OMA.solution : type_of% @OMA.S_mo_53898_c2.main := by
  intro V S _ _ _ _ P q onto rep inv op
  let e := Pi.basisFun ℝ (Fin 3)
  let D := e.det.compLinearMap P
  choose w hw using fun i => onto (e i)
  have hD : D w = 1 := by
    change e.det (fun i => P (w i)) = 1
    rw [show (fun i => P (w i)) = ⇑e from funext hw, e.det_self]
  have nd : D ≠ 0 := fun h => one_ne_zero (hD.symm.trans (by rw [h]; rfl))
  have big (U : Set S) (hU : IsOpen U) (hu : q D ∈ U) : U = Set.univ := by
    obtain ⟨W,ho,hwq⟩ := op U hU
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨f,hf,hc,rfl⟩ := rep x
    obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra! h
      exact hf (AlternatingMap.ext h)
    let a := Function.update v 0 ((f v)⁻¹ • v 0)
    have norm : f a = 1 := by
      unfold a
      rw [f.map_update_smul, Function.update_eq_self, smul_eq_mul, inv_mul_cancel₀ hv]
    let B : Three →ₗ[ℝ] V := e.constr ℝ a
    have det : f.compLinearMap B = e.det := by
      have hb : (f.compLinearMap B) e = 1 := by
        simpa only [AlternatingMap.compLinearMap_apply, B, Module.Basis.constr_basis] using norm
      exact (AlternatingMap.eq_smul_basis_det e (f.compLinearMap B)).trans (by rw [hb,one_smul])
    let A : Module.End ℝ V := B.comp P
    have fa : f.compLinearMap A = D := by
      change f.compLinearMap (B ∘ₗ P) = _
      rw [← AlternatingMap.compLinearMap_assoc, det]
    let g (t : ℝ) := f.compLinearMap (A - algebraMap ℝ (Module.End ℝ V) t)
    have g0 : g 0 = D := by simpa [g] using fa
    have cg : Continuous (fun t v => g t v) := by
      apply continuous_pi
      intro v
      exact hc.comp (continuous_pi fun i => by
        change Continuous (fun t : ℝ => A (v i) - (algebraMap ℝ (Module.End ℝ V) t) (v i))
        simp only [Module.algebraMap_end_apply]
        exact continuous_const.sub (continuous_id.smul continuous_const))
    let N := {t : ℝ | (fun v => g t v) ∈ W ∧ g t w ≠ 0}
    have hn : N ∈ 𝓝 (0:ℝ) := by
      apply (IsOpen.inter (ho.preimage cg)
        (isOpen_ne_fun ((continuous_apply w).comp cg) continuous_const)).mem_nhds
      change (fun v => g 0 v) ∈ W ∧ g 0 w ≠ 0
      rw [g0,hD]
      exact ⟨(hwq _ nd).2 hu, one_ne_zero⟩
    obtain ⟨t,⟨ht,htw⟩,hts⟩ := Set.not_subset.mp
      (show ¬ N ⊆ spectrum ℝ A from fun sub =>
        infinite_of_mem_nhds 0 hn ((Module.End.finite_spectrum A).subset sub))
    have unit : IsUnit (A - algebraMap ℝ (Module.End ℝ V) t) := by
      simpa only [neg_sub] using (spectrum.notMem_iff.mp hts).neg
    rw [← inv f _ unit]
    exact (hwq (g t) (fun h => htw (by rw [h]; rfl))).1 ht
  refine ⟨big, (contractible_iff_id_nullhomotopic S).2 ⟨q D, ⟨?_⟩⟩⟩
  let H : unitInterval × S → S := fun p => if p.1 = 1 then q D else p.2
  have con : Continuous H := by
    apply continuous_def.mpr
    intro U hu
    by_cases h : q D ∈ U
    · rw [big U hu h,Set.preimage_univ]
      exact isOpen_univ
    · have eq : H ⁻¹' U = {p : unitInterval × S | p.1 ≠ 1} ∩ Prod.snd ⁻¹' U := by
        ext p
        by_cases e : p.1 = 1 <;> simp [H,e,h]
      rw [eq]
      exact (isOpen_ne_fun continuous_fst continuous_const).inter (hu.preimage continuous_snd)
  exact { toFun := H
          continuous_toFun := con
          map_zero_left := fun x => by simp [H]
          map_one_left := fun x => by simp [H] }

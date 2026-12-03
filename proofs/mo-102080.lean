import OMAStatements.S_mo_102080
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB _ _ _ hAff
  let μ : Measure G := Measure.haar
  let F : C(B × G, H) := ⟨fun p => ((p.2⁻¹ • p.1 : B) : H), by fun_prop⟩
  let Φ : C(B, C(G, H)) := F.curry
  let T : C(G, H) →L[ℝ] Lp H 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hΦ : ∀ x h, Φ x h = ((h⁻¹ • x : B) : H) := fun _ _ => rfl
  refine ⟨fun x => T (Φ x), T.continuous.comp Φ.continuous, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ hxy
    have h2 := congrArg (fun u : C(G, H) => u 1) h1
    simp only [hΦ, inv_one, one_smul] at h2
    exact Subtype.ext h2
  · intro x y z a b ha hb hab hz
    change T (Φ z) = a • T (Φ x) + b • T (Φ y)
    rw [← map_smul T a (Φ x), ← map_smul T b (Φ y), ← map_add T]
    congr 1
    ext h
    simp only [hΦ, ContinuousMap.add_apply, ContinuousMap.smul_apply]
    exact hAff h⁻¹ x y z a b ha hb hab hz
  · intro g x y
    change dist (T (Φ (g • x))) (T (Φ (g • y))) = dist (T (Φ x)) (T (Φ y))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub T, ← map_sub T]
    let L : C(G, G) := ⟨fun h => g⁻¹ * h, by fun_prop⟩
    have hmp : MeasurePreserving (fun h : G => g⁻¹ * h) μ μ := measurePreserving_mul_left μ g⁻¹
    have hcomp : Φ (g • x) - Φ (g • y) = (Φ x - Φ y).comp L := by
      ext h
      simp only [hΦ, ContinuousMap.sub_apply, ContinuousMap.comp_apply, L, ContinuousMap.coe_mk]
      rw [mul_inv_rev, inv_inv, mul_smul, mul_smul]
    rw [hcomp]
    have key : ∀ u : C(G, H), T (u.comp L) = Lp.compMeasurePreserving _ hmp (T u) := by
      intro u
      apply Lp.ext
      have e1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (u.comp L)
      have e2 := Lp.coeFn_compMeasurePreserving (T u) hmp
      have e3 := hmp.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ u)
      exact e1.trans (e2.trans e3).symm
    rw [key, Lp.norm_compMeasurePreserving]

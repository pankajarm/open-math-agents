import OMAStatements.S_mo_62998

open scoped Manifold ContDiff
open OMA.S_mo_62998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro hmain
  let E0 := Fin 0 → ℝ
  let G0 := Multiplicative (Fin 0 → ℝ)
  let _ : ChartedSpace E0 G0 := chartedSpaceSelf E0
  have _ : LieGroup 𝓘(ℝ, E0) ∞ G0 :=
    { compatible := (inferInstance : IsManifold 𝓘(ℝ, E0) ∞ E0).compatible
      contMDiff_mul := by
        have hconst : (fun q : G0 × G0 => q.1 * q.2) = fun _ => 1 := by
          ext q i; exact Fin.elim0 i
        rw [hconst]
        exact contMDiff_const
      contMDiff_inv := by
        have hconst : (fun q : G0 => q⁻¹) = fun _ => 1 := by
          ext q i; exact Fin.elim0 i
        rw [hconst]
        exact contMDiff_const }
  have _ : CompactSpace G0 := inferInstanceAs (CompactSpace (Fin 0 → ℝ))
  have _ : ConnectedSpace G0 := inferInstanceAs (ConnectedSpace (Fin 0 → ℝ))
  have _ : SimplyConnectedSpace G0 := inferInstanceAs (SimplyConnectedSpace (Fin 0 → ℝ))
  let B : LieAlg E0 G0 →ₗ[ℝ] LieAlg E0 G0 →ₗ[ℝ] ℝ := 0
  have hB_sym : ∀ u v, B u v = B v u := fun _ _ => rfl
  have hB_pos : ∀ u : LieAlg E0 G0, u ≠ 0 → 0 < B u u := fun u hu => by
    exfalso
    exact hu (funext fun i => Fin.elim0 i)
  have hB_inv : ∀ u v w : LieAlg E0 G0, B ⁅u, v⁆ w + B v ⁅u, w⁆ = 0 := fun _ _ _ => by simp [B]
  obtain ⟨α, _, _, huniq⟩ := hmain E0 G0 B hB_sym hB_pos hB_inv
  have hzero_form : ∀ η : Form E0 G0 3, η = 0 := by
    intro η
    ext x v
    have hv : v 0 = 0 := funext fun i => Fin.elim0 i
    have hmap := (η x).map_coord_zero 0 hv
    simpa using hmap
  have hclosed0 : Closed (0 : Form E0 G0 3) := by
    refine ⟨?_, ?_⟩
    · intro p
      have h0 : inChart (0 : Form E0 G0 3) p = fun _ => 0 := by
        ext y v; rfl
      rw [h0]
      exact contDiffOn_const
    · intro p y _
      have h0 : inChart (0 : Form E0 G0 3) p = fun _ => 0 := by
        ext z v; rfl
      rw [h0]
      ext v
      exact (extDerivWithin (fun _ : E0 => (0 : E0 [⋀^Fin 3]→L[ℝ] ℝ)) (chartAt E0 p).target y).map_coord_zero 0
        (funext fun i => Fin.elim0 i)
  obtain ⟨r, hr, hr_uniq⟩ := huniq 0 hclosed0
  have hexact0 : ∀ s : ℝ, Exact ((0 : Form E0 G0 3) - s • α) := by
    intro s
    refine ⟨0, ?_, ?_⟩
    · intro p
      have h0 : inChart (0 : Form E0 G0 2) p = fun _ => 0 := by
        ext y v; rfl
      rw [h0]
      exact contDiffOn_const
    · intro p y _
      have h0 : inChart (0 : Form E0 G0 2) p = fun _ => 0 := by
        ext z v; rfl
      have hα0 : α = 0 := hzero_form α
      have h1 : inChart ((0 : Form E0 G0 3) - s • α) p y = 0 := by
        rw [hα0]
        ext v; simp [inChart]; rfl
      rw [h0, h1]
      ext v
      exact (extDerivWithin (fun _ : E0 => (0 : E0 [⋀^Fin 2]→L[ℝ] ℝ)) (chartAt E0 p).target y).map_coord_zero 0
        (funext fun i => Fin.elim0 i)
  have h0_eq : (0 : ℝ) = r := hr_uniq 0 (hexact0 0)
  have h1_eq : (1 : ℝ) = r := hr_uniq 1 (hexact0 1)
  exact zero_ne_one (h0_eq.trans h1_eq.symm)

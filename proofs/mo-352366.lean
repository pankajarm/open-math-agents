import OMAStatements.S_mo_352366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  let G : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => WithLp.toLp 2 (fun e => φ (tgt e) - φ (src e))
      map_add' := by
        intro x y
        ext e
        simp only [Pi.add_apply, PiLp.add_apply]
        ring
      map_smul' := by
        intro c x
        ext e
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let K := LinearMap.range G
  let w' : EuclideanSpace ℝ E := WithLp.toLp 2 w
  have hv : K.starProjection w' ∈ K := K.starProjection_apply_mem w'
  have hu := K.sub_starProjection_mem_orthogonal w'
  obtain ⟨φ, hφ⟩ := hv
  refine ⟨WithLp.ofLp (w' - K.starProjection w'), WithLp.ofLp (K.starProjection w'), ?_, ?_, ?_⟩
  · intro x
    have h0 := (Submodule.mem_orthogonal' K _).1 hu (G (fun y => if y = x then 1 else 0))
      (LinearMap.mem_range_self _ _)
    rw [PiLp.inner_apply] at h0
    unfold OMA.S_mo_352366.div
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial] at h0
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs <;> ring
  · exact ⟨φ, by rw [← hφ]; rfl⟩
  · ext e
    simp [w']


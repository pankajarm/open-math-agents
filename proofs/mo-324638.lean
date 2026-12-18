import OMAStatements.S_mo_324638

open OMA.S_mo_324638
open scoped Matrix.Norms.L2Operator

private lemma hasDerivAt_orbit_and_quotient {n : ℕ} (a s : FiberLie n) (g : GaugeCurve a) :
    HasDerivAt (orbitValue g s) (fiberBracket a s) 0 ∧
      HasDerivAt (quotientValue g s) 0 0 := by
  have hstar_a : star (a : FiberMatrix n) = -(a : FiberMatrix n) :=
    skewAdjoint.mem_iff.mp a.2
  have hstar_deriv : HasDerivAt (fun t => star (g.matrix t)) (-(a : FiberMatrix n)) 0 := by
    let starCLM : FiberMatrix n →L[ℝ] FiberMatrix n :=
      (LinearMap.mkContinuous
        { toFun := star
          map_add' := star_add
          map_smul' := fun r M => by simp [star_smul] }
        1
        fun M => by
          rw [one_mul]
          change ‖M.conjTranspose‖ ≤ ‖M‖
          rw [Matrix.l2_opNorm_conjTranspose])
    have h := starCLM.hasFDerivAt.comp_hasDerivAt 0 g.velocity
    change HasDerivAt (fun t => star (g.matrix t)) (star (a : FiberMatrix n)) 0 at h
    rw [hstar_a] at h
    exact h
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t => g.matrix t * (s : FiberMatrix n))
        ((a : FiberMatrix n) * (s : FiberMatrix n)) 0 :=
      g.velocity.mul_const (s : FiberMatrix n)
    have h2 : HasDerivAt (orbitValue g s)
        ((a : FiberMatrix n) * (s : FiberMatrix n) * star (g.matrix 0) +
          (g.matrix 0 * (s : FiberMatrix n)) * (-(a : FiberMatrix n))) 0 :=
      h1.mul hstar_deriv
    rw [g.atZero, star_one, mul_one, one_mul, mul_neg, ← sub_eq_add_neg] at h2
    exact h2
  · have hconst : quotientValue g s = fun _ => (s : FiberMatrix n) := by
      ext t i j
      have hu := g.isUnitary t
      have h1 : star (g.matrix t) * g.matrix t = 1 := hu.1
      have h2 : g.matrix t * star (g.matrix t) = 1 := hu.2
      have hval : quotientValue g s t = (s : FiberMatrix n) := by
        unfold quotientValue orbitValue
        calc
          star (g.matrix t) * (g.matrix t * (s : FiberMatrix n) * star (g.matrix t)) * g.matrix t
              = (star (g.matrix t) * g.matrix t) * (s : FiberMatrix n) *
                  (star (g.matrix t) * g.matrix t) := by simp only [Matrix.mul_assoc]
          _ = 1 * (s : FiberMatrix n) * 1 := by rw [h1]
          _ = (s : FiberMatrix n) := by simp
      rw [hval]
    rw [hconst]
    exact hasDerivAt_const 0 (s : FiberMatrix n)

private noncomputable def expGaugeCurve {n : ℕ} (a : FiberLie n) : GaugeCurve a where
  matrix t := NormedSpace.exp (t • (a : FiberMatrix n))
  isUnitary t := by
    haveI : NormedAlgebra ℚ (FiberMatrix n) := NormedAlgebra.restrictScalars ℚ ℝ (FiberMatrix n)
    have hstar_a : star (a : FiberMatrix n) = -(a : FiberMatrix n) :=
      skewAdjoint.mem_iff.mp a.2
    have hstar_exp : star (NormedSpace.exp (t • (a : FiberMatrix n))) =
        NormedSpace.exp (-(t • (a : FiberMatrix n))) := by
      let starCLM : FiberMatrix n →L[ℝ] FiberMatrix n :=
        (LinearMap.mkContinuous
          { toFun := star
            map_add' := star_add
            map_smul' := fun r M => by simp [star_smul] }
          1
          fun M => by
            rw [one_mul]
            change ‖M.conjTranspose‖ ≤ ‖M‖
            rw [Matrix.l2_opNorm_conjTranspose])
      have hsum : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (t • (a : FiberMatrix n)) ^ k)
          (NormedSpace.exp (t • (a : FiberMatrix n))) := by
        simpa [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • (a : FiberMatrix n)))
      have hsum' := hsum.map starCLM.toLinearMap starCLM.continuous
      change starCLM.toLinearMap (NormedSpace.exp (t • (a : FiberMatrix n))) = _
      rw [← hsum'.tsum_eq, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      congr 1
      funext k
      change star ((k.factorial : ℝ)⁻¹ • (t • (a : FiberMatrix n)) ^ k) = _
      simp [star_smul, star_pow, hstar_a, smul_neg]
    refine ⟨?_, ?_⟩
    · rw [hstar_exp, ← NormedSpace.exp_add_of_commute (Commute.neg_left rfl),
        neg_add_cancel, NormedSpace.exp_zero]
    · rw [hstar_exp, ← NormedSpace.exp_add_of_commute (Commute.neg_right rfl),
        add_neg_cancel, NormedSpace.exp_zero]
  atZero := by simp
  velocity := by
    have hexp := hasDerivAt_exp_smul_const (a : FiberMatrix n) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
    exact hexp

theorem OMA.solution : type_of% @OMA.S_mo_324638.main := by
  intro n _
  refine ⟨fun a s g => hasDerivAt_orbit_and_quotient a s g, ?_⟩
  intro T L _ _ _ _ C evaluate _ θ fundamental hsec B hker hB
  refine ⟨B.comp fundamental, ⟨?_, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    have hsub : θ (v - fundamental (θ v)) = 0 := by
      rw [map_sub, hsec, sub_self]
    have hB0 : B (v - fundamental (θ v)) = 0 := hker _ hsub
    rw [map_sub, sub_eq_zero] at hB0
    exact hB0
  · intro ξ s
    let g : GaugeCurve (evaluate ξ) := expGaugeCurve (evaluate ξ)
    have hd := hasDerivAt_orbit_and_quotient (evaluate ξ) s g
    have h1 := hB ξ s g
    rw [hd.1.deriv, hd.2.deriv, sub_zero] at h1
    exact h1
  · intro Φ ⟨hΦ, _⟩
    apply LinearMap.ext
    intro η
    have h1 := congr_arg (fun f => f (fundamental η)) hΦ
    dsimp only [LinearMap.comp_apply] at h1
    rw [hsec] at h1
    exact h1.symm

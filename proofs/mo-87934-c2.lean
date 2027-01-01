import OMAStatements.S_mo_87934_c2
import Mathlib

namespace CheegerLip
open OMA.S_mo_87934_c2 Manifold MeasureTheory Set Bundle
open scoped Manifold ContDiff ENNReal NNReal

section
variable {n : ℕ} {M N : Type}
    [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : N => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) N]

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) M] [IsManifold (𝓡 n) ∞ N] [IsRiemannianManifold (𝓡 n) N] 
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : N => TangentSpace (𝓡 n) x)] in
lemma path_le (f : M → N) (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f) (C : ℝ≥0)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), ‖mfderiv (𝓡 n) (𝓡 n) f x v‖ ≤ C * ‖v‖)
    (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1)) :
    pathELength (𝓡 n) (f ∘ γ) 0 1 ≤ C * pathELength (𝓡 n) γ 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
    ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) f (γ t) := (hf (γ t)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t h2 h1]
  have h3 := h (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))
  have h4 : ‖mfderiv (𝓡 n) (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))‖₊ ≤
      C * ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)‖₊ := h3
  have h5 := ENNReal.coe_le_coe.mpr h4
  rw [ENNReal.coe_mul] at h5
  exact h5

lemma lip_of (f : M → N) (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f) (C : ℝ≥0)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), ‖mfderiv (𝓡 n) (𝓡 n) f x v‖ ≤ C * ‖v‖) : LipschitzWith C f := by
  intro x y
  have hfin := edist_ne_top x y
  rw [IsRiemannianManifold.out (I := 𝓡 n) (f x) (f y)]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hC1 : (C : ℝ≥0∞) + 1 ≠ 0 := by simp
  have hC2 : (C : ℝ≥0∞) + 1 ≠ ⊤ := by simp
  have hr : riemannianEDist (𝓡 n) x y < edist x y + ε / (C + 1) := by
    rw [← IsRiemannianManifold.out (I := 𝓡 n) x y]
    refine ENNReal.lt_add_right hfin ?_
    exact (ENNReal.div_pos (by exact_mod_cast hε.ne') hC2).ne'
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr
  calc riemannianEDist (𝓡 n) (f x) (f y) ≤ pathELength (𝓡 n) (f ∘ γ) 0 1 :=
        riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one
    _ ≤ C * pathELength (𝓡 n) γ 0 1 := path_le f hf C h γ hγ
    _ ≤ C * (edist x y + ε / (C + 1)) := by gcongr
    _ = C * edist x y + C * (ε / (C + 1)) := mul_add _ _ _
    _ ≤ C * edist x y + (C + 1) * (ε / (C + 1)) := by gcongr; exact le_self_add
    _ = C * edist x y + ε := by rw [ENNReal.mul_div_cancel hC1 hC2]

lemma root_le {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : e < 1) (h : (1 - e) * a ^ 2 ≤ b ^ 2) :
    a ≤ (Real.toNNReal (1 / Real.sqrt (1 - e)) : ℝ) * b := by
  have h1 : 0 < 1 - e := by linarith
  have h2 := Real.sqrt_pos.mpr h1
  rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ h2]
  refine (pow_le_pow_iff_left₀ (by positivity) hb two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt h1.le]; linarith

lemma both (f : M ≃ₘ^1⟮𝓡 n, 𝓡 n⟯ N) (e : ℝ) (he0 : 0 ≤ e) (he : e < 1) (h : MetricClose n f e) :
    LipschitzWith (Real.toNNReal (1 / Real.sqrt (1 - e))) f ∧
      LipschitzWith (Real.toNNReal (1 / Real.sqrt (1 - e))) f.symm := by
  constructor
  · refine lip_of f f.contMDiff _ fun x v => root_le (norm_nonneg _) (norm_nonneg _) he ?_
    have := (abs_le.mp (h x v)).2
    nlinarith [sq_nonneg ‖v‖, mul_nonneg (mul_nonneg he0 he0) (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - e by linarith)]
  · refine lip_of f.symm f.symm.contMDiff _ fun y v => root_le (norm_nonneg _) (norm_nonneg _) he ?_
    have h1 := (abs_le.mp (h (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v))).1
    have h2 : mfderiv (𝓡 n) (𝓡 n) f (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v) = v := by
      have h3 := mfderiv_comp y (f.contMDiff.mdifferentiable one_ne_zero (f.symm y))
        (f.symm.contMDiff.mdifferentiable one_ne_zero y)
      have h4 : (f : M → N) ∘ f.symm = id := by funext z; simp
      rw [h4, mfderiv_id] at h3
      exact (DFunLike.congr_fun h3 v).symm
    have h5 : ‖mfderiv (𝓡 n) (𝓡 n) f (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v)‖ = ‖v‖ := by
      have h6 : ∀ (a b : N) (hab : a = b) (u : TangentSpace (𝓡 n) a) (w : TangentSpace (𝓡 n) b),
          (u : EuclideanSpace ℝ (Fin n)) = w → ‖u‖ = ‖w‖ := by
        rintro a b rfl u w h; exact congrArg _ h
      exact h6 _ _ (f.apply_symm_apply y) _ _ h2
    rw [h5] at h1
    linarith
end

lemma L_lim : Filter.Tendsto (fun e : ℝ => 1 / Real.sqrt (1 - e)) (nhds 0) (nhds 1) := by
  have : ContinuousAt (fun e : ℝ => 1 / Real.sqrt (1 - e)) 0 := by
    refine ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
  simpa using this.tendsto

end CheegerLip

open CheegerLip in
theorem OMA.solution : type_of% @OMA.S_mo_87934_c2.main := by
  intro n M _ _ _ _ _ _
  refine ⟨fun N _ _ _ _ _ _ f e h0 h1 h => both f e h0 h1 h, ?_⟩
  intro N _ _ _ _ _ _ f e h0 hlim hcl δ hδ
  have e1 : ∀ᶠ k in Filter.atTop, e k < 1 := hlim.eventually_lt_const one_pos
  have e2 : ∀ᶠ k in Filter.atTop, 1 / Real.sqrt (1 - e k) < 1 + δ :=
    (L_lim.comp hlim).eventually_lt_const (by linarith)
  filter_upwards [e1, e2] with k k1 k2 x y
  obtain ⟨a, b⟩ := both (f k) (e k) (h0 k) k1 (hcl k)
  have a' := a.dist_le_mul x y
  have b' := b.dist_le_mul (f k x) (f k y)
  simp only [Diffeomorph.symm_apply_apply] at b'
  rw [Real.coe_toNNReal _ (by positivity)] at a' b'
  have d1 : 0 ≤ dist x y := dist_nonneg
  have d2 : 0 ≤ dist (f k x) (f k y) := dist_nonneg
  have a2 : dist (f k x) (f k y) ≤ (1 + δ) * dist x y := a'.trans (by gcongr)
  have b2 : dist x y ≤ (1 + δ) * dist (f k x) (f k y) := b'.trans (by gcongr)
  rw [abs_le]
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hδ.le d1, mul_nonneg hδ.le d2, mul_nonneg hδ.le (mul_nonneg hδ.le d1)]
  · linarith

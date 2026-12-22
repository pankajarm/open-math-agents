import OMAStatements.S_mo_314701
import Mathlib
-- Credit: @pankajarm

/-
mo-314701: a closed Riemannian n-manifold (n >= 3) with diam <= pi, Ric >= 0, scal >= n(n-1)
and volume larger than the round unit sphere.
Witness: M = S^(n-1) x (R / T Z) with the product metric of S^(n-1)(r) and a circle of radius s,
realised with log-polar charts z = exp(theta) u on annuli of R^n, metric r^2 |z|^(-2) <.,.>,
r^2 = (n-2)/n, s^2 = 2/n, T = 2 pi s / r.  Levi-Civita connection, curvature, Ricci and scalar
curvature are computed in these charts; the distance is the Riemannian distance (diameter bound
via explicit great-circle-times-helix paths); the volume is the density (r/|z|)^n in the charts.
-/

-- ===== chunk P8 (numeric volume inequality) =====
namespace OMA.Mo314701Aux

open Real

/-- log-convexity of Gamma: `(x - 1/2) Γ(x)^2 ≤ Γ(x+1/2)^2` for `x > 1/2`. -/
lemma gamma_sq_le (x : ℝ) (hx : 1 / 2 < x) :
    (x - 1 / 2) * Gamma x ^ 2 ≤ Gamma (x + 1 / 2) ^ 2 := by
  have h1 : 0 < x - 1 / 2 := by linarith
  have h2 : 0 < x + 1 / 2 := by linarith
  have key := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma h1 h2 (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have e1 : (1 / 2 : ℝ) * (x - 1 / 2) + 1 / 2 * (x + 1 / 2) = x := by ring
  rw [e1] at key
  have hrec : Gamma (x + 1 / 2) = (x - 1 / 2) * Gamma (x - 1 / 2) := by
    have := Gamma_add_one (s := x - 1 / 2) (by linarith)
    rw [show x - 1 / 2 + 1 = x + 1 / 2 by ring] at this
    exact this
  have g1 : 0 < Gamma (x - 1 / 2) := Gamma_pos_of_pos h1
  have g2 : 0 < Gamma (x + 1 / 2) := Gamma_pos_of_pos h2
  have gx : 0 < Gamma x := Gamma_pos_of_pos (by linarith)
  have sq : Gamma x ^ 2 ≤ Gamma (x - 1 / 2) * Gamma (x + 1 / 2) := by
    have := pow_le_pow_left₀ gx.le key 2
    rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, mul_pow, sq_sqrt g1.le, sq_sqrt g2.le] at this
    exact this
  calc (x - 1 / 2) * Gamma x ^ 2 ≤ (x - 1 / 2) * (Gamma (x - 1 / 2) * Gamma (x + 1 / 2)) :=
        mul_le_mul_of_nonneg_left sq h1.le
    _ = Gamma (x + 1 / 2) ^ 2 := by rw [hrec]; ring

lemma pi_gt : (3.14 : ℝ) < π := pi_gt_d2

/-- numeric core for `n ≥ 4`. -/
lemma core_ge4 (n : ℕ) (hn : 4 ≤ n) :
    1 < 4 * π * (((n : ℝ) - 2) / n) ^ (n - 1) * (((n : ℝ) - 1) / n) := by
  have hpi := pi_gt
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with h | h | h | h | h
  · subst h; norm_num; nlinarith
  · subst h; norm_num; nlinarith
  · subst h; norm_num; nlinarith
  · subst h; norm_num; nlinarith
  · have hn' : (8 : ℝ) ≤ n := by exact_mod_cast h
    have hn2 : (0 : ℝ) < n - 2 := by linarith
    set m := n - 1 with hm
    have hmR : (m : ℝ) = n - 1 := by rw [hm]; push_cast [show 1 ≤ n by omega]; ring
    -- ((n-2)/n)^m * (1 + 2/(n-2))^m = 1
    have hprod : (((n : ℝ) - 2) / n) ^ m * (1 + 2 / ((n : ℝ) - 2)) ^ m = 1 := by
      rw [← mul_pow]
      have : ((n : ℝ) - 2) / n * (1 + 2 / ((n : ℝ) - 2)) = 1 := by
        field_simp; ring
      rw [this, one_pow]
    have hexp : (1 + 2 / ((n : ℝ) - 2)) ^ m ≤ exp (7 / 3) := by
      calc (1 + 2 / ((n : ℝ) - 2)) ^ m ≤ (exp (2 / ((n : ℝ) - 2))) ^ m := by
            apply pow_le_pow_left₀ (by positivity)
            have := add_one_le_exp (2 / ((n : ℝ) - 2)); linarith
        _ = exp (m * (2 / ((n : ℝ) - 2))) := by rw [← exp_nat_mul]
        _ ≤ exp (7 / 3) := by
            apply exp_le_exp.mpr
            rw [hmR, ← mul_div_assoc, div_le_iff₀ hn2]
            nlinarith
    have he7 : exp (7 / 3) < 10.9 := by
      have h3 : exp (7 / 3) ^ 3 = exp 1 ^ 7 := by
        rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
      have hb : exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
      by_contra hc
      push Not at hc
      have h4 : (10.9 : ℝ) ^ 3 ≤ exp (7 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
      rw [h3] at h4
      have h5 := lt_of_le_of_lt h4 hb
      norm_num at h5
    have hpos : 0 < (1 + 2 / ((n : ℝ) - 2)) ^ m := by positivity
    have hq : (((n : ℝ) - 2) / n) ^ m = 1 / (1 + 2 / ((n : ℝ) - 2)) ^ m := by
      exact eq_one_div_of_mul_eq_one_left hprod
    rw [hq]
    have hfrac : (7 : ℝ) / 8 ≤ ((n : ℝ) - 1) / n := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hX := hexp.trans he7.le
    rw [show 4 * π * (1 / (1 + 2 / ((n : ℝ) - 2)) ^ m) * (((n : ℝ) - 1) / n) =
      4 * π * (((n : ℝ) - 1) / n) / (1 + 2 / ((n : ℝ) - 2)) ^ m by ring]
    rw [lt_div_iff₀ hpos]
    nlinarith


/-- squared form of the volume inequality. -/
lemma gamma_core (n : ℕ) (hn : 3 ≤ n) :
    Gamma ((n : ℝ) / 2) ^ 2 < 4 * π * (((n : ℝ) - 2) / n) ^ (n - 1) * (2 / n) *
      Gamma (((n : ℝ) + 1) / 2) ^ 2 := by
  have hpi := pi_pos
  rcases (show n = 3 ∨ 4 ≤ n by omega) with h | h
  · subst h
    have h1 : Gamma ((3 : ℕ) / 2 : ℝ) = √π / 2 := by
      have := Gamma_add_one (s := 1 / 2) (by norm_num)
      rw [Gamma_one_half_eq] at this
      norm_num at this ⊢
      rw [this]; ring
    have h2' : Gamma ((((3 : ℕ) : ℝ) + 1) / 2) = 1 := by norm_num [Gamma_two]
    rw [h1, h2', div_pow, sq_sqrt hpi.le]
    norm_num
    nlinarith
  · have hx : (1 : ℝ) / 2 < (n : ℝ) / 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hg := gamma_sq_le ((n : ℝ) / 2) hx
    rw [show (n : ℝ) / 2 + 1 / 2 = ((n : ℝ) + 1) / 2 by ring] at hg
    have hc := core_ge4 n h
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast h
    have hG : 0 < Gamma ((n : ℝ) / 2) := Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Gamma ((n : ℝ) / 2) ^ 2 := by positivity
    have hP : 0 ≤ 4 * π * (((n : ℝ) - 2) / n) ^ (n - 1) * (2 / n) := by
      have : (0 : ℝ) ≤ ((n : ℝ) - 2) / n := div_nonneg (by linarith) (by linarith)
      positivity
    calc Gamma ((n : ℝ) / 2) ^ 2
        < (4 * π * (((n : ℝ) - 2) / n) ^ (n - 1) * (((n : ℝ) - 1) / n)) *
            Gamma ((n : ℝ) / 2) ^ 2 := by nlinarith
      _ = 4 * π * (((n : ℝ) - 2) / n) ^ (n - 1) * (2 / n) *
            (((n : ℝ) / 2 - 1 / 2) * Gamma ((n : ℝ) / 2) ^ 2) := by
            field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hP

/-- The volume inequality in the form produced by the volume computation. -/
lemma volume_ineq (n : ℕ) (hn : 3 ≤ n) :
    OMA.S_mo_314701.unitSphereVolume n < n * (√π ^ n / Gamma ((n : ℝ) / 2 + 1)) *
      (√(((n : ℝ) - 2) / n)) ^ (n - 1) * (2 * π * √(2 / n)) := by
  have hpi := pi_pos
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : 0 < Gamma ((n : ℝ) / 2) := Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Gamma (((n : ℝ) + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have hsp : 0 < √π := sqrt_pos.mpr hpi
  have hR : 0 < (√(((n : ℝ) - 2) / n)) ^ (n - 1) := by
    apply pow_pos; apply sqrt_pos.mpr; apply div_pos <;> linarith
  have hs : 0 < √(2 / (n : ℝ)) := sqrt_pos.mpr (by positivity)
  have hpow : π ^ (((n : ℝ) + 1) / 2) = √π ^ (n + 1) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hpi.le]; push_cast; ring_nf
  have hGa : Gamma ((n : ℝ) / 2 + 1) = (n / 2) * Gamma ((n : ℝ) / 2) :=
    Gamma_add_one (by positivity)
  unfold OMA.S_mo_314701.unitSphereVolume
  rw [hpow, hGa]
  have core := gamma_core n hn
  -- reduce to `√π G1 < 2 π R s G2`
  have hRsq : ((√(((n : ℝ) - 2) / n)) ^ (n - 1)) ^ 2 = (((n : ℝ) - 2) / n) ^ (n - 1) := by
    rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (div_nonneg (by linarith) (by linarith))]
  have hssq : (√(2 / (n : ℝ))) ^ 2 = 2 / n := sq_sqrt (by positivity)
  have key : √π * Gamma ((n : ℝ) / 2) < 2 * π * (√(((n : ℝ) - 2) / n)) ^ (n - 1) *
      √(2 / (n : ℝ)) * Gamma (((n : ℝ) + 1) / 2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, sq_sqrt hpi.le, mul_pow, mul_pow, mul_pow, mul_pow, hRsq, hssq]
    nlinarith
  rw [div_lt_iff₀ hG2, pow_succ]
  have hn0 : (0 : ℝ) < n := by linarith
  rw [show (n : ℝ) * (√π ^ n / (n / 2 * Gamma ((n : ℝ) / 2))) *
      (√(((n : ℝ) - 2) / n)) ^ (n - 1) * (2 * π * √(2 / n)) * Gamma (((n : ℝ) + 1) / 2) =
      2 * √π ^ n * (2 * π * (√(((n : ℝ) - 2) / n)) ^ (n - 1) *
      √(2 / (n : ℝ)) * Gamma (((n : ℝ) + 1) / 2)) / Gamma ((n : ℝ) / 2) by
    field_simp]
  rw [lt_div_iff₀ hG1]
  have hpn : 0 < √π ^ n := pow_pos hsp n
  nlinarith

end OMA.Mo314701Aux

-- ===== chunk P1-P3, P6 (manifold, charts, metric, connection) =====
namespace OMA.Mo314701Aux

open Metric Set Real
open scoped Manifold ContDiff

/-- Euclidean space of dimension `m + 1`. -/
abbrev EE (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-- The Hopf-type manifold `S^m × (ℝ / T ℤ)`. -/
def HM (m : ℕ) (T : ℝ) : Type := sphere (0 : EE m) 1 × AddCircle T

instance (m : ℕ) (T : ℝ) : TopologicalSpace (HM m T) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EE m) 1 × AddCircle T))

/-- base point of the sphere -/
noncomputable def sbase (m : ℕ) : sphere (0 : EE m) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- radial projection to the unit sphere (junk at `0`) -/
noncomputable def sproj (m : ℕ) (z : EE m) : sphere (0 : EE m) 1 :=
  if h : z = 0 then sbase m else ⟨‖z‖⁻¹ • z, by simp [norm_smul, h]⟩

lemma sproj_val {m : ℕ} {z : EE m} (h : z ≠ 0) : (sproj m z : EE m) = ‖z‖⁻¹ • z := by
  simp [sproj, h]

lemma continuousAt_sproj {m : ℕ} {z : EE m} (h : z ≠ 0) : ContinuousAt (sproj m) z := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have : (fun w => ((sproj m w : sphere (0 : EE m) 1) : EE m)) =ᶠ[nhds z] fun w => ‖w‖⁻¹ • w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
    exact sproj_val hw
  refine ContinuousAt.congr ?_ this.symm
  exact ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id

variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

variable (m T) in
/-- The chart with cut at `a`. -/
noncomputable def chartH (a : ℝ) :
    OpenPartialHomeomorph (HM m T) (EE m) where
  toFun p := exp (AddCircle.equivIco T a p.2 : ℝ) • (p.1 : EE m)
  invFun z := (sproj m z, ((log ‖z‖ : ℝ) : AddCircle T))
  source := {p | p.2 ≠ (a : AddCircle T)}
  target := {z | exp a < ‖z‖ ∧ ‖z‖ < exp (a + T)}
  map_source' := by
    intro p hp
    have h1 := (AddCircle.equivIco T a p.2).2
    have hne : ((AddCircle.equivIco T a p.2 : ℝ)) ≠ a := by
      intro h; apply hp; rw [← h]; simp
    have hn : ‖(p.1 : EE m)‖ = 1 := by simpa using p.1.2
    simp only [mem_ofPred_eq, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_exp]
    exact ⟨exp_lt_exp.mpr (lt_of_le_of_ne h1.1 (Ne.symm hne)), exp_lt_exp.mpr h1.2⟩
  map_target' := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    have hz0 : 0 < ‖z‖ := (exp_pos a).trans hz.1
    have hl : log ‖z‖ ∈ Ioo a (a + T) := by
      constructor
      · rw [lt_log_iff_exp_lt hz0]; exact hz.1
      · rw [log_lt_iff_lt_exp hz0]; exact hz.2
    intro h
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hl)
      (left_mem_Ico.mpr (by linarith [hT.out]))] at h
    exact hl.1.ne' h
  left_inv' := by
    intro p hp
    have hn : ‖(p.1 : EE m)‖ = 1 := by simpa using p.1.2
    have hnz : exp (AddCircle.equivIco T a p.2 : ℝ) • (p.1 : EE m) ≠ 0 := by
      intro h; have := congrArg norm h; simp [norm_smul, hn] at this
    have hnorm : ‖exp (AddCircle.equivIco T a p.2 : ℝ) • (p.1 : EE m)‖ =
        exp (AddCircle.equivIco T a p.2 : ℝ) := by
      simp [norm_smul, hn]
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp only
      rw [sproj_val hnz, hnorm, smul_smul, inv_mul_cancel₀ (exp_pos _).ne', one_smul]
    · simp only
      rw [hnorm, log_exp]
      simp
  right_inv' := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    have hz0 : 0 < ‖z‖ := (exp_pos a).trans hz.1
    have hl : log ‖z‖ ∈ Ico a (a + T) := by
      constructor
      · rw [le_log_iff_exp_le hz0]; exact hz.1.le
      · rw [log_lt_iff_lt_exp hz0]; exact hz.2
    simp only
    rw [AddCircle.equivIco_coe_of_mem hl, exp_log hz0,
      sproj_val (norm_pos_iff.mp hz0), smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
  open_source := isOpen_compl_singleton.preimage continuous_snd
  open_target := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const continuous_norm
    · exact isOpen_lt continuous_norm continuous_const
  continuousOn_toFun := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.fun_smul
    · apply continuous_exp.continuousAt.comp
      exact (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco T a hp)).comp
        continuous_snd.continuousAt
    · exact (continuous_subtype_val.comp continuous_fst).continuousAt
  continuousOn_invFun := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    have hz0 : 0 < ‖z‖ := (exp_pos a).trans hz.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk
    · exact continuousAt_sproj (norm_pos_iff.mp hz0)
    · exact (AddCircle.continuous_mk' T).continuousAt.comp
        ((continuousAt_log hz0.ne').comp continuous_norm.continuousAt)


/-- the lift `equivIco b ↑t - t` is locally constant away from the cut. -/
lemma eventually_equivIco_sub (b t0 : ℝ) (h : ((t0 : ℝ) : AddCircle T) ≠ (b : AddCircle T)) :
    ∀ᶠ t : ℝ in nhds t0, (AddCircle.equivIco T b (t : AddCircle T) : ℝ) - t =
      (AddCircle.equivIco T b (t0 : AddCircle T) : ℝ) - t0 := by
  have hc : ContinuousAt (fun t : ℝ => (AddCircle.equivIco T b (t : AddCircle T) : ℝ) - t) t0 :=
    ((continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco T b h)).comp
      (AddCircle.continuous_mk' T).continuousAt).sub continuousAt_id
  have hev := hc.eventually (Metric.ball_mem_nhds _ hT.out)
  filter_upwards [hev] with t ht
  simp only [Real.dist_eq] at ht
  have key : ∀ s : ℝ, ∃ k : ℤ, (AddCircle.equivIco T b (s : AddCircle T) : ℝ) - s = k • T := by
    intro s
    have : (((AddCircle.equivIco T b (s : AddCircle T) : ℝ) - s : ℝ) : AddCircle T) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := T)).mp this
    exact ⟨k, hk.symm⟩
  obtain ⟨k1, hk1⟩ := key t
  obtain ⟨k0, hk0⟩ := key t0
  rw [hk1, hk0] at ht ⊢
  rw [← sub_smul, zsmul_eq_mul, abs_mul, abs_of_pos hT.out] at ht
  have hlt : |((k1 - k0 : ℤ) : ℝ)| < 1 := by
    have := hT.out
    by_contra hc; push Not at hc; nlinarith
  have : k1 - k0 = 0 := by
    rw [← Int.cast_abs] at hlt
    have : |k1 - k0| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this
    omega
  rw [show k1 = k0 by omega]

lemma chartH_symm_apply (a : ℝ) (z : EE m) :
    (chartH m T a).symm z = (sproj m z, ((log ‖z‖ : ℝ) : AddCircle T)) := rfl

lemma chartH_apply (a : ℝ) (p : HM m T) :
    chartH m T a p = exp (AddCircle.equivIco T a p.2 : ℝ) • (p.1 : EE m) := rfl

lemma chartH_source (a : ℝ) : (chartH m T a).source = {p | p.2 ≠ (a : AddCircle T)} := rfl

lemma chartH_target (a : ℝ) :
    (chartH m T a).target = {z | exp a < ‖z‖ ∧ ‖z‖ < exp (a + T)} := rfl

/-- transition maps are locally scalings. -/
lemma chartH_trans_eventually (a b : ℝ) {z0 : EE m}
    (hz0 : z0 ∈ ((chartH m T a).symm.trans (chartH m T b)).source) :
    ∀ᶠ z in nhds z0, (chartH m T b) ((chartH m T a).symm z) =
      exp ((AddCircle.equivIco T b ((log ‖z0‖ : ℝ) : AddCircle T) : ℝ) - log ‖z0‖) • z := by
  rw [OpenPartialHomeomorph.trans_source] at hz0
  obtain ⟨h1, h2⟩ := hz0
  simp only [OpenPartialHomeomorph.symm_source, chartH_target, mem_ofPred_eq, mem_preimage,
    chartH_source, chartH_symm_apply] at h1 h2
  have hz00 : 0 < ‖z0‖ := (exp_pos a).trans h1.1
  have hlog : ContinuousAt (fun z : EE m => log ‖z‖) z0 :=
    (continuousAt_log hz00.ne').comp continuous_norm.continuousAt
  have hev := hlog.eventually (eventually_equivIco_sub b (log ‖z0‖) h2)
  have hne : ∀ᶠ z in nhds z0, z ≠ 0 := isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hz00)
  filter_upwards [hev, hne] with z hz hz'
  rw [chartH_apply, chartH_symm_apply]
  simp only
  rw [sproj_val hz', ← hz, smul_smul, exp_sub, exp_log (norm_pos_iff.mpr hz'), div_eq_mul_inv]


lemma coe_half_ne_zero : ((T / 2 : ℝ) : AddCircle T) ≠ ((0 : ℝ) : AddCircle T) := by
  have hT0 := hT.out
  rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨by linarith, by linarith⟩
    ⟨le_refl _, by linarith⟩]
  linarith

/-- choice of chart: cut at `0` unless the point is on the cut. -/
noncomputable def chartAtH (p : HM m T) : OpenPartialHomeomorph (HM m T) (EE m) :=
  if p.2 = ((0 : ℝ) : AddCircle T) then chartH m T (T / 2) else chartH m T 0

noncomputable instance instChartedSpaceHM : ChartedSpace (EE m) (HM m T) where
  atlas := {chartH m T 0, chartH m T (T / 2)}
  chartAt := chartAtH
  mem_chart_source p := by
    unfold chartAtH
    split_ifs with h
    · show p.2 ≠ _
      rw [h]; exact coe_half_ne_zero.symm
    · exact h
  chart_mem_atlas p := by
    unfold chartAtH
    split_ifs <;> simp

lemma contDiffOn_chartH_trans (a b : ℝ) :
    ContDiffOn ℝ ∞ ((chartH m T a).symm.trans (chartH m T b))
      ((chartH m T a).symm.trans (chartH m T b)).source := by
  intro z0 hz0
  apply ContDiffAt.contDiffWithinAt
  have := chartH_trans_eventually a b hz0
  apply ContDiffAt.congr_of_eventuallyEq _ this
  exact ContDiffAt.smul (𝕜 := ℝ) (f := fun _ : EE m => exp ((AddCircle.equivIco T b
    ((log ‖z0‖ : ℝ) : AddCircle T) : ℝ) - log ‖z0‖)) contDiffAt_const contDiffAt_id

instance instIsManifoldHM : IsManifold (𝓡 (m + 1)) ∞ (HM m T) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, Function.id_comp, Function.comp_id]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> exact contDiffOn_chartH_trans _ _


instance instT2HM : T2Space (HM m T) :=
  inferInstanceAs (T2Space (sphere (0 : EE m) 1 × AddCircle T))

instance instCompactHM : CompactSpace (HM m T) :=
  inferInstanceAs (CompactSpace (sphere (0 : EE m) 1 × AddCircle T))

lemma connectedSpace_sphere (m : ℕ) (hm : 1 ≤ m) : ConnectedSpace (sphere (0 : EE m) 1) := by
  have : IsConnected (sphere (0 : EE m) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1)
  exact isConnected_iff_connectedSpace.mp this

omit hT in
lemma connectedSpace_HM (hm : 1 ≤ m) : ConnectedSpace (HM m T) := by
  have := connectedSpace_sphere m hm
  exact inferInstanceAs (ConnectedSpace (sphere (0 : EE m) 1 × AddCircle T))


lemma chartAt_eq (p : HM m T) : ∃ a : ℝ, chartAt (EE m) p = chartH m T a := by
  show ∃ a, chartAtH p = _
  unfold chartAtH
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

lemma chartAt_ne_zero (p q : HM m T) (h : q ∈ (chartAt (EE m) p).source) :
    chartAt (EE m) p q ≠ 0 := by
  obtain ⟨a, ha⟩ := chartAt_eq p
  rw [ha] at h ⊢
  have := (chartH m T a).map_source h
  rw [chartH_target] at this
  exact norm_pos_iff.mp ((exp_pos a).trans this.1)

/-- derivative of a transition map: a scalar multiple of the identity. -/
lemma hasFDerivAt_chartH_trans (a b : ℝ) {z0 : EE m}
    (hz0 : z0 ∈ ((chartH m T a).symm.trans (chartH m T b)).source) :
    HasFDerivAt (chartH m T b ∘ (chartH m T a).symm)
      ((‖chartH m T b ((chartH m T a).symm z0)‖ / ‖z0‖) • ContinuousLinearMap.id ℝ (EE m)) z0 := by
  have hev := chartH_trans_eventually a b hz0
  have hz0' : z0 ≠ 0 := by
    rw [OpenPartialHomeomorph.trans_source] at hz0
    have := hz0.1
    simp only [OpenPartialHomeomorph.symm_source, chartH_target, mem_ofPred_eq] at this
    exact norm_pos_iff.mp ((exp_pos a).trans this.1)
  have hval := hev.self_of_nhds
  set c := exp ((AddCircle.equivIco T b ((log ‖z0‖ : ℝ) : AddCircle T) : ℝ) - log ‖z0‖) with hc
  have hcz : ‖chartH m T b ((chartH m T a).symm z0)‖ / ‖z0‖ = c := by
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_div_assoc,
      div_self (norm_ne_zero_iff.mpr hz0'), mul_one]
  rw [hcz]
  have : HasFDerivAt (fun z : EE m => c • z) (c • ContinuousLinearMap.id ℝ (EE m)) z0 :=
    (hasFDerivAt_id z0).const_smul c
  exact this.congr_of_eventuallyEq hev

lemma tangentCoordChange_eq (x y z : HM m T) (hx : z ∈ (chartAt (EE m) x).source)
    (hy : z ∈ (chartAt (EE m) y).source) :
    tangentCoordChange (𝓡 (m + 1)) x y z =
      (‖chartAt (EE m) y z‖ / ‖chartAt (EE m) x z‖) • ContinuousLinearMap.id ℝ (EE m) := by
  rw [tangentCoordChange_def]
  obtain ⟨a, ha⟩ := chartAt_eq x
  obtain ⟨b, hb⟩ := chartAt_eq y
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, range_id,
    fderivWithin_univ, modelWithCornersSelf_coe]
  rw [ha] at hx ⊢
  rw [hb] at hy ⊢
  have hz0 : chartH m T a z ∈ ((chartH m T a).symm.trans (chartH m T b)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chartH m T a).map_source hx, ?_⟩
    simp only [mem_preimage]
    rw [(chartH m T a).left_inv hx]; exact hy
  have := (hasFDerivAt_chartH_trans a b hz0).fderiv
  rw [(chartH m T a).left_inv hx] at this
  exact this


open Bundle

/-- the metric coefficient `ρ^2 / |z|^2` -/
noncomputable def coef (ρ : ℝ) (z : EE m) : ℝ := ρ ^ 2 / ‖z‖ ^ 2

/-- the metric at `p`, in the coordinates of `chartAt p`. -/
noncomputable def gH (ρ : ℝ) (p : HM m T) :
    TangentSpace (𝓡 (m + 1)) p →L[ℝ] TangentSpace (𝓡 (m + 1)) p →L[ℝ] ℝ :=
  (coef ρ (chartAt (EE m) p p) • innerSL ℝ : EE m →L[ℝ] EE m →L[ℝ] ℝ)

/-- the Euclidean inner product as a real bilinear map -/
noncomputable def innerR (m : ℕ) : EE m →L[ℝ] EE m →L[ℝ] ℝ := innerSL ℝ

lemma coef_contDiffAt (ρ : ℝ) {z : EE m} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (coef ρ) z := by
  unfold coef
  apply ContDiffAt.div contDiffAt_const
  · exact (contDiff_norm_sq ℝ).contDiffAt
  · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)

lemma coef_scale (ρ : ℝ) {z w : EE m} (hz : z ≠ 0) (hw : w ≠ 0) :
    coef ρ z * (‖z‖ / ‖w‖) ^ 2 = coef ρ w := by
  unfold coef
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp

lemma gH_inCoordinates (ρ : ℝ) (x0 y : HM m T) (hy : y ∈ (chartAt (EE m) x0).source)
    (v w : EE m) :
    ContinuousLinearMap.inCoordinates (EE m) (TangentSpace (𝓡 (m + 1))) (EE m →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 (m + 1)) b →L[ℝ] ℝ) x0 y x0 y (gH ρ y) v w =
      coef ρ (chartAt (EE m) x0 y) * inner ℝ v w := by
  simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, hy]
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  have hc := tangentCoordChange_eq x0 y y hy (mem_chart_source _ y)
  change (gH ρ y) (tangentCoordChange (𝓡 (m + 1)) x0 y y v)
    (tangentCoordChange (𝓡 (m + 1)) x0 y y w) = _
  rw [hc]
  simp only [gH]
  change coef ρ (chartAt (EE m) y y) * inner ℝ (_ : EE m) (_ : EE m) = _
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [← coef_scale ρ (chartAt_ne_zero y y (mem_chart_source _ y)) (chartAt_ne_zero x0 y hy)]
  ring

lemma gH_contMDiffAt (ρ : ℝ) (x0 : HM m T) :
    ContMDiffAt (𝓡 (m + 1)) ((𝓡 (m + 1)).prod 𝓘(ℝ, EE m →L[ℝ] EE m →L[ℝ] ℝ)) ∞
    (fun b : HM m T ↦ TotalSpace.mk' (EE m →L[ℝ] EE m →L[ℝ] ℝ)
      (E := fun b : HM m T => TangentSpace (𝓡 (m + 1)) b →L[ℝ] TangentSpace (𝓡 (m + 1)) b →L[ℝ] ℝ)
      b (gH ρ b)) x0 := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hev : ∀ᶠ y in nhds x0, y ∈ (chartAt (EE m) x0).source :=
    (chartAt (EE m) x0).open_source.mem_nhds (mem_chart_source _ x0)
  have hsm : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ, EE m →L[ℝ] EE m →L[ℝ] ℝ) ∞
      (fun y => (innerR m).comp (coef ρ (chartAt (EE m) x0 y) • ContinuousLinearMap.id ℝ (EE m)))
      x0 := by
    have h0 := (coef_contDiffAt ρ (chartAt_ne_zero x0 x0 (mem_chart_source _ x0)))
    have h1 : ContDiffAt ℝ ∞ (fun z => (innerR m).comp (coef ρ z • ContinuousLinearMap.id ℝ (EE m)))
        (chartAt (EE m) x0 x0) :=
      contDiffAt_const.clm_comp (h0.smul contDiffAt_const)
    have h2 : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ, EE m) ∞ (chartAt (EE m) x0) x0 := by
      have := contMDiffAt_extChartAt (I := 𝓡 (m + 1)) (n := ∞) (x := x0)
      simpa [extChartAt] using this
    exact h1.contMDiffAt.comp x0 h2
  apply hsm.congr_of_eventuallyEq
  filter_upwards [hev] with y hy
  ext v w
  rw [gH_inCoordinates ρ x0 y hy v w]
  simp only [innerR]
  simp
  exact Or.inl rfl

lemma coef_pos (ρ : ℝ) (hρ : 0 < ρ) {z : EE m} (hz : z ≠ 0) : 0 < coef ρ z := by
  unfold coef
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz
  positivity

/-- view a tangent vector as a vector of the model space -/
def tv {p : HM m T} (v : TangentSpace (𝓡 (m + 1)) p) : EE m := v

lemma gH_apply (ρ : ℝ) (p : HM m T) (v w : TangentSpace (𝓡 (m + 1)) p) :
    gH ρ p v w = coef ρ (chartAt (EE m) p p) * inner ℝ (tv v) (tv w) := by
  simp only [gH]
  rfl

variable (m T) in
/-- The smooth Riemannian metric `ρ^2 |z|^{-2} <.,.>` on `HM m T`. -/
noncomputable def metricH (ρ : ℝ) (hρ : 0 < ρ) :
    ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (EE m)
      (fun p : HM m T => TangentSpace (𝓡 (m + 1)) p) where
  inner p := gH ρ p
  symm p v w := by rw [gH_apply, gH_apply, real_inner_comm]
  pos p v hv := by
    rw [gH_apply]
    have h1 := coef_pos ρ hρ (chartAt_ne_zero p p (mem_chart_source _ p))
    have h2 : 0 < inner ℝ (tv v) (tv v) := real_inner_self_pos.mpr hv
    positivity
  isVonNBounded p := by
    have hc := coef_pos ρ hρ (chartAt_ne_zero p p (mem_chart_source _ p))
    set c := coef ρ (chartAt (EE m) p p)
    have hsub : {v : EE m | c * inner ℝ v v < 1} ⊆
        Metric.ball (0 : EE m) (1 / √c) := by
      intro v hv
      simp only [mem_ofPred_eq, real_inner_self_eq_norm_sq] at hv
      simp only [Metric.mem_ball, dist_zero_right]
      rw [lt_div_iff₀ (sqrt_pos.mpr hc)]
      have : (‖v‖ * √c) ^ 2 < 1 := by
        rw [mul_pow, sq_sqrt hc.le]; linarith
      nlinarith [norm_nonneg v, sqrt_nonneg c]
    have hset : {v : TangentSpace (𝓡 (m + 1)) p | gH ρ p v v < 1} =
        {v : EE m | c * inner ℝ v v < 1} := by
      ext v; simp only [mem_ofPred_eq, gH_apply]; rfl
    rw [hset]
    exact (NormedSpace.isVonNBounded_ball ℝ (EE m) _).subset hsub
  contMDiff := fun x0 => gH_contMDiffAt ρ x0


/-! ## P6: the Levi-Civita connection -/

/-- The Christoffel bilinear map of `ρ^2 |z|^{-2} δ` (independent of `ρ`). -/
noncomputable def gamL (z : EE m) : EE m →ₗ[ℝ] EE m →ₗ[ℝ] EE m :=
  LinearMap.mk₂ ℝ (fun X Y => (-(‖z‖ ^ 2)⁻¹) • (inner ℝ z X • Y + inner ℝ z Y • X - inner ℝ X Y • z))
    (by intros; simp only [inner_add_left, inner_add_right, add_smul, smul_add]; module)
    (by intros; simp only [inner_smul_left, inner_smul_right, smul_smul, smul_add, smul_sub,
      RCLike.conj_to_real]; module)
    (by intros; simp only [inner_add_left, inner_add_right, add_smul, smul_add]; module)
    (by intros; simp only [inner_smul_left, inner_smul_right, smul_smul, smul_add, smul_sub,
      RCLike.conj_to_real]; module)

/-- Christoffel map as a continuous bilinear map. -/
noncomputable def Gam (z : EE m) : EE m →L[ℝ] EE m →L[ℝ] EE m :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (EE m →ₗ[ℝ] EE m) ≃ₗ[ℝ] (EE m →L[ℝ] EE m)).toLinearMap ∘ₗ
      gamL z)

lemma Gam_apply (z X Y : EE m) :
    Gam z X Y = (-(‖z‖ ^ 2)⁻¹) • (inner ℝ z X • Y + inner ℝ z Y • X - inner ℝ X Y • z) := rfl

lemma Gam_symm (z X Y : EE m) : Gam z X Y = Gam z Y X := by
  rw [Gam_apply, Gam_apply, real_inner_comm X Y]; congr 1; abel

/-- local representative of a vector field in the chart at `p`. -/
noncomputable def lrep (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T) :
    EE m → EE m :=
  fun z => VectorField.mpullbackWithin 𝓘(ℝ, EE m) (𝓡 (m + 1)) (extChartAt (𝓡 (m + 1)) p).symm σ
    (range (𝓡 (m + 1))) z

/-- the chart point of `p` -/
noncomputable def zp (p : HM m T) : EE m := extChartAt (𝓡 (m + 1)) p p

lemma tv_congr (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) {a b : HM m T} (h : a = b) :
    tv (σ a) = tv (σ b) := by subst h; rfl

lemma symm_zp (p : HM m T) : (extChartAt (𝓡 (m + 1)) p).symm (zp p) = p :=
  (extChartAt (𝓡 (m + 1)) p).left_inv (mem_extChartAt_source p)

lemma lrep_self (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T) :
    lrep σ p (zp p) = tv (σ p) := by
  have h := mfderivWithin_extChartAt_symm_inverse_apply (I := 𝓡 (m + 1)) (x := p)
    (σ ((extChartAt (𝓡 (m + 1)) p).symm (zp p)))
  exact h.trans (tv_congr σ (symm_zp p))

/-- the connection, as a raw operator. -/
noncomputable def covFun (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T) :
    TangentSpace (𝓡 (m + 1)) p →L[ℝ] TangentSpace (𝓡 (m + 1)) p :=
  fderiv ℝ (lrep σ p) (zp p) + (Gam (zp p)).flip (σ p)

lemma covFun_apply (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T)
    (v : TangentSpace (𝓡 (m + 1)) p) :
    covFun σ p v = fderiv ℝ (lrep σ p) (zp p) v + Gam (zp p) v (σ p) := rfl

lemma mlieBracket_eq (X Y : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T) :
    tv (VectorField.mlieBracket (𝓡 (m + 1)) X Y p) =
      fderiv ℝ (lrep Y p) (zp p) (tv (X p)) - fderiv ℝ (lrep X p) (zp p) (tv (Y p)) := by
  rw [VectorField.mlieBracket, VectorField.mlieBracketWithin_def]
  simp only [VectorField.mpullback, preimage_univ, univ_inter]
  have h1 := lrep_self X p
  have h2 := lrep_self Y p
  have hid := mfderiv_extChartAt_self (I := 𝓡 (m + 1)) (x := p)
  show (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, EE m) (extChartAt (𝓡 (m + 1)) p) p).inverse _ = _
  rw [hid]
  erw [ContinuousLinearMap.inverse_id]
  show VectorField.lieBracketWithin ℝ (lrep X p) (lrep Y p) (range (𝓡 (m + 1))) (zp p) = _
  simp only [modelWithCornersSelf_coe, range_id, VectorField.lieBracketWithin_univ]
  rw [VectorField.lieBracket, h1, h2]

open scoped Bundle in
lemma lrep_differentiableAt {σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p} {p : HM m T}
    (hσ : MDifferentiableAt (𝓡 (m + 1)) ((𝓡 (m + 1)).prod 𝓘(ℝ, EE m))
      (fun x => (σ x : TangentBundle (𝓡 (m + 1)) (HM m T))) p) :
    DifferentiableAt ℝ (lrep σ p) (zp p) := by
  have h := (hσ.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  simp only [preimage_univ, univ_inter] at h
  have hr : range (𝓡 (m + 1)) = univ := by simp
  unfold lrep zp
  rw [hr]
  rw [hr] at h
  exact differentiableWithinAt_univ.mp h

lemma lrep_add (σ σ' : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T) :
    lrep (σ + σ') p = lrep σ p + lrep σ' p := by
  funext z
  simp only [lrep, VectorField.mpullbackWithin_apply, Pi.add_apply, map_add]
  rfl

lemma lrep_smul (g : HM m T → ℝ) (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T) :
    lrep (g • σ) p = fun z => g ((extChartAt (𝓡 (m + 1)) p).symm z) • lrep σ p z := by
  funext z
  simp only [lrep, VectorField.mpullbackWithin_apply, Pi.smul_apply', map_smul]
  rfl

lemma mfderiv_eq_chart {g : HM m T → ℝ} {p : HM m T} (hg : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p) :
    DifferentiableAt ℝ (g ∘ (extChartAt (𝓡 (m + 1)) p).symm) (zp p) ∧
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p = fderiv ℝ (g ∘ (extChartAt (𝓡 (m + 1)) p).symm) (zp p) := by
  have h := hg.differentiableWithinAt_writtenInExtChartAt
  simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ,
    writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at h
  refine ⟨h, ?_⟩
  rw [mfderiv]
  simp only [hg, ↓reduceIte]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, writtenInExtChartAt,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  rfl

variable (m T) in
/-- The Levi-Civita connection of `ρ^2|z|^{-2}δ` on `HM m T`. -/
noncomputable def covH :
    CovariantDerivative (𝓡 (m + 1)) (EE m) (TangentSpace (𝓡 (m + 1)) : HM m T → Type _) where
  toFun := covFun
  isCovariantDerivativeOnUniv :=
    { add := by
        intro σ σ' x hσ hσ' _
        ext v
        have h1 := lrep_differentiableAt hσ
        have h2 := lrep_differentiableAt hσ'
        simp only [covFun_apply, ContinuousLinearMap.add_apply]
        rw [lrep_add, fderiv_add h1 h2]
        erw [ContinuousLinearMap.add_apply, Pi.add_apply, map_add]
        abel
      leibniz := by
        intro σ g x hσ hg _
        ext v
        have h1 := lrep_differentiableAt hσ
        obtain ⟨h2, h3⟩ := mfderiv_eq_chart hg
        simp only [covFun_apply, ContinuousLinearMap.add_apply]
        rw [lrep_smul]
        have hfs := fderiv_fun_smul h2 h1
        simp only [Function.comp_apply] at hfs
        erw [hfs]
        have e1 : g ((extChartAt (𝓡 (m + 1)) x).symm (zp x)) = g x := by
          rw [symm_zp]
        have e2 := lrep_self σ x
        rw [e1, e2]
        erw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, Pi.smul_apply', map_smul]
        erw [ContinuousLinearMap.smul_apply, covFun_apply, ContinuousLinearMap.smulRight_apply]
        rw [← h3]
        unfold tv
        erw [smul_add]
        rw [add_assoc, add_assoc]
        congr 1
        exact add_comm (G := EE m) _ _ }

lemma covH_apply (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (p : HM m T)
    (v : TangentSpace (𝓡 (m + 1)) p) :
    covH m T σ p v = fderiv ℝ (lrep σ p) (zp p) (tv v) + Gam (zp p) (tv v) (tv (σ p)) := rfl

lemma torsion_aux (X Y : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (x : HM m T) :
    covH m T Y x (X x) - covH m T X x (Y x) - VectorField.mlieBracket (𝓡 (m + 1)) X Y x = 0 := by
  have h := mlieBracket_eq X Y x
  change tv (covH m T Y x (X x)) - tv (covH m T X x (Y x)) -
    tv (VectorField.mlieBracket (𝓡 (m + 1)) X Y x) = 0
  rw [h, covH_apply, covH_apply, Gam_symm (zp x) (tv (X x)) (tv (Y x))]
  unfold tv
  abel

lemma covH_torsion : (covH m T).torsion = 0 := by
  funext x
  ext X₀ Y₀
  rw [CovariantDerivative.torsion_apply_eq_extend, torsion_aux]
  rfl

end OMA.Mo314701Aux

-- ===== chunk from X392B2.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle
open scoped Manifold ContDiff Bundle
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

lemma extChartAt_eq' (x : HM m T) :
    (extChartAt (𝓡 (m + 1)) x : HM m T → EE m) = chartAt (EE m) x := by
  simp [extChartAt]

lemma mfderiv_extChart_eq (x y : HM m T) (hy : y ∈ (chartAt (EE m) x).source) :
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, EE m) (extChartAt (𝓡 (m + 1)) x) y =
      (‖chartAt (EE m) x y‖ / ‖chartAt (EE m) y y‖) • ContinuousLinearMap.id ℝ (EE m) := by
  rw [extChartAt_eq']
  rw [mfderiv_chartAt_eq_tangentCoordChange hy]
  exact tangentCoordChange_eq y x y (mem_chart_source _ y) hy

lemma lrep_chart (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (x y : HM m T)
    (hy : y ∈ (chartAt (EE m) x).source) :
    lrep σ x (chartAt (EE m) x y) = (‖chartAt (EE m) x y‖ / ‖chartAt (EE m) y y‖) • tv (σ y) := by
  have hys : y ∈ (extChartAt (𝓡 (m + 1)) x).source := by rwa [extChartAt_source]
  have hz : extChartAt (𝓡 (m + 1)) x y ∈ (extChartAt (𝓡 (m + 1)) x).target :=
    (extChartAt _ x).map_source hys
  have hsy : (extChartAt (𝓡 (m + 1)) x).symm (extChartAt (𝓡 (m + 1)) x y) = y :=
    (extChartAt _ x).left_inv hys
  have hinv : (mfderivWithin 𝓘(ℝ, EE m) (𝓡 (m + 1)) (extChartAt (𝓡 (m + 1)) x).symm
      (range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) x y)).inverse =
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, EE m) (extChartAt (𝓡 (m + 1)) x) y := by
    apply ContinuousLinearMap.inverse_eq
    · exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hys
    · exact mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hys
  have e : chartAt (EE m) x y = extChartAt (𝓡 (m + 1)) x y := by rw [extChartAt_eq']
  unfold lrep
  rw [e, VectorField.mpullbackWithin_apply, hinv, hsy, mfderiv_extChart_eq x y hy]
  rfl

lemma hasFDerivAt_coef (ρ : ℝ) {z0 : EE m} (hz : z0 ≠ 0) :
    HasFDerivAt (coef ρ)
      ((ρ ^ 2 * (-((‖z0‖ ^ 2) ^ 2)⁻¹) * 2) • innerSL ℝ z0) z0 := by
  have hne : ‖z0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h1 := ((hasFDerivAt_inv hne).comp z0 (hasStrictFDerivAt_norm_sq z0).hasFDerivAt).const_mul (ρ ^ 2)
  have hf : coef ρ = fun z : EE m => ρ ^ 2 * ((fun x : ℝ => x⁻¹) ∘ fun x : EE m => ‖x‖ ^ 2) z := by
    funext z; simp [coef, div_eq_mul_inv]
  rw [hf]
  refine h1.congr_fderiv ?_
  ext v
  simp
  ring

lemma fderiv_coef_apply (ρ : ℝ) {z0 : EE m} (hz : z0 ≠ 0) (v : EE m) :
    fderiv ℝ (coef ρ) z0 v = -2 * inner ℝ z0 v / ‖z0‖ ^ 2 * coef ρ z0 := by
  rw [(hasFDerivAt_coef ρ hz).fderiv]
  have hne : ‖z0‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp [coef]
  field_simp

lemma Gam_inner (z v a b : EE m) :
    inner ℝ (Gam z v a) b + inner ℝ a (Gam z v b) = -2 * inner ℝ z v * inner ℝ a b / ‖z‖ ^ 2 := by
  rw [Gam_apply, Gam_apply]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, RCLike.conj_to_real]
  rw [real_inner_comm a v, real_inner_comm a z, real_inner_comm b a]
  ring

end OMA.Mo314701Aux

-- ===== chunk from X392B3.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle
open scoped Manifold ContDiff Bundle
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

/-- the radius parameter -/
noncomputable def ρm (m : ℕ) : ℝ := if 2 ≤ m then Real.sqrt (((m : ℝ) - 1) / ((m : ℝ) + 1)) else 1

lemma ρm_pos (m : ℕ) : 0 < ρm m := by
  unfold ρm; split_ifs with h
  · apply Real.sqrt_pos.mpr
    have : (2:ℝ) ≤ m := by exact_mod_cast h
    apply div_pos <;> linarith
  · exact one_pos

noncomputable instance instRBH :
    RiemannianBundle (fun p : HM m T => TangentSpace (𝓡 (m + 1)) p) :=
  ⟨(metricH m T (ρm m) (ρm_pos m)).toRiemannianMetric⟩

instance instCMRBH : IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (EE m)
    (fun p : HM m T => TangentSpace (𝓡 (m + 1)) p) :=
  ⟨fun p => gH (ρm m) p, fun x0 => gH_contMDiffAt _ x0, fun _ _ _ => rfl⟩

lemma inner_HM (p : HM m T) (v w : TangentSpace (𝓡 (m + 1)) p) :
    @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ v w =
      coef (ρm m) (chartAt (EE m) p p) * inner ℝ (tv v) (tv w) := gH_apply _ _ _ _

lemma inner_chart (σ τ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (x y : HM m T)
    (hy : y ∈ (chartAt (EE m) x).source) :
    @inner ℝ (TangentSpace (𝓡 (m + 1)) y) _ (σ y) (τ y) =
      coef (ρm m) (chartAt (EE m) x y) *
        inner ℝ (lrep σ x (chartAt (EE m) x y)) (lrep τ x (chartAt (EE m) x y)) := by
  rw [inner_HM, lrep_chart σ x y hy, lrep_chart τ x y hy, inner_smul_left, inner_smul_right,
    ← coef_scale (ρm m) (chartAt_ne_zero x y hy) (chartAt_ne_zero y y (mem_chart_source _ y))]
  simp only [RCLike.conj_to_real]
  ring

lemma zp_ne_zero (x : HM m T) : zp x ≠ 0 := by
  have := chartAt_ne_zero x x (mem_chart_source _ x)
  unfold zp; rwa [extChartAt_eq']

lemma compat_alg (c : ℝ) (z X a b A B : EE m) :
    c * (inner ℝ a B + inner ℝ A b) + inner ℝ a b * (-2 * inner ℝ z X / ‖z‖ ^ 2 * c) =
      c * inner ℝ (A + Gam z X a) b + c * inner ℝ a (B + Gam z X b) := by
  have hg := Gam_inner z X a b
  rw [inner_add_left, inner_add_right]
  have : inner ℝ (Gam z X a) b = -2 * inner ℝ z X * inner ℝ a b / ‖z‖ ^ 2 -
      inner ℝ a (Gam z X b) := by linarith
  rw [this]
  ring

lemma covH_metric : (covH m T).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ hX hσ hτ
  have hf := hσ.inner_bundle hτ
  obtain ⟨hd, heq⟩ := mfderiv_eq_chart hf
  change mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ)
    (fun b => @inner ℝ (TangentSpace (𝓡 (m + 1)) b) _ (σ b) (τ b)) x (X x) = _
  rw [heq]
  set F : EE m → ℝ := fun z => coef (ρm m) z * inner ℝ (lrep σ x z) (lrep τ x z) with hFdef
  have hev : ((fun b => @inner ℝ (TangentSpace (𝓡 (m + 1)) b) _ (σ b) (τ b)) ∘
      (extChartAt (𝓡 (m + 1)) x).symm) =ᶠ[nhds (zp x)] F := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 (m + 1)) x] with z hz
    have hy : (extChartAt (𝓡 (m + 1)) x).symm z ∈ (chartAt (EE m) x).source := by
      rw [← extChartAt_source (I := 𝓡 (m + 1))]; exact (extChartAt _ x).map_target hz
    have hcz : chartAt (EE m) x ((extChartAt (𝓡 (m + 1)) x).symm z) = z := by
      rw [← extChartAt_eq']; exact (extChartAt _ x).right_inv hz
    simp only [Function.comp_apply, hFdef]
    rw [inner_chart σ τ x _ hy, hcz]
  rw [hev.fderiv_eq]
  have h1 := lrep_differentiableAt hσ
  have h2 := lrep_differentiableAt hτ
  have hF := (hasFDerivAt_coef (ρm m) (zp_ne_zero x)).mul (h1.hasFDerivAt.inner ℝ h2.hasFDerivAt)
  change fderiv ℝ F (zp x) (tv (X x)) = _
  rw [show F = coef (ρm m) * (fun t => inner ℝ (lrep σ x t) (lrep τ x t)) from rfl, hF.fderiv]
  show _ = @inner ℝ (TangentSpace (𝓡 (m + 1)) x) _ (covH m T σ x (X x)) (τ x) +
    @inner ℝ (TangentSpace (𝓡 (m + 1)) x) _ (σ x) (covH m T τ x (X x))
  rw [inner_HM, inner_HM, covH_apply, covH_apply]
  have hc := fderiv_coef_apply (ρm m) (zp_ne_zero x) (tv (X x))
  rw [(hasFDerivAt_coef (ρm m) (zp_ne_zero x)).fderiv] at hc
  have hg := Gam_inner (zp x) (tv (X x)) (tv (σ x)) (tv (τ x))
  have hzz : chartAt (EE m) x x = zp x := by unfold zp; rw [extChartAt_eq']
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    lrep_self, hzz] at hc ⊢
  rw [hc]
  exact compat_alg _ _ _ _ _ _ _

end OMA.Mo314701Aux

-- ===== chunk from X392B4.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

lemma extChartAt_symm_eq' (x : HM m T) :
    ((extChartAt (𝓡 (m + 1)) x).symm : EE m → HM m T) = (chartAt (EE m) x).symm := by
  simp [extChartAt]

lemma zp_eq (x : HM m T) : zp x = chartAt (EE m) x x := by
  unfold zp; rw [extChartAt_eq']

/-- the scale factor between two charts at `y` -/
noncomputable def lam (x y : HM m T) : ℝ := ‖chartAt (EE m) x y‖ / ‖chartAt (EE m) y y‖

lemma lam_pos (x y : HM m T) (hy : y ∈ (chartAt (EE m) x).source) : 0 < lam x y := by
  unfold lam
  have h1 := norm_pos_iff.mpr (chartAt_ne_zero x y hy)
  have h2 := norm_pos_iff.mpr (chartAt_ne_zero y y (mem_chart_source _ y))
  positivity

lemma chart_trans_eventually (x y : HM m T) (hy : y ∈ (chartAt (EE m) x).source) :
    ∀ᶠ w in 𝓝 (chartAt (EE m) y y), chartAt (EE m) x ((chartAt (EE m) y).symm w) =
      lam x y • w := by
  obtain ⟨a, ha⟩ := chartAt_eq x
  obtain ⟨b, hb⟩ := chartAt_eq y
  have hy0 : y ∈ (chartAt (EE m) y).source := mem_chart_source _ y
  have hz0 : chartAt (EE m) y y ∈ ((chartAt (EE m) y).symm.trans (chartAt (EE m) x)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chartAt (EE m) y).map_source hy0, ?_⟩
    simp only [mem_preimage]; rw [(chartAt (EE m) y).left_inv hy0]; exact hy
  rw [ha, hb] at hz0
  have key : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 (chartH m T b y),
      chartH m T a ((chartH m T b).symm z) = c • z := ⟨_, exp_pos _, chartH_trans_eventually b a hz0⟩
  obtain ⟨c, hcpos, hev⟩ := key
  have hval := hev.self_of_nhds
  have hy0' : y ∈ (chartH m T b).source := hb ▸ hy0
  rw [(chartH m T b).left_inv hy0'] at hval
  have hne : ‖chartH m T b y‖ ≠ 0 := by
    have := chartAt_ne_zero y y hy0; rw [hb] at this; exact norm_ne_zero_iff.mpr this
  have hc : c = lam x y := by
    unfold lam; rw [ha, hb, hval, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    field_simp
  rw [ha, hb]
  filter_upwards [hev] with w hw
  rw [hw, hc]

lemma lam_smul (x y : HM m T) (hy : y ∈ (chartAt (EE m) x).source) :
    lam x y • chartAt (EE m) y y = chartAt (EE m) x y := by
  have := (chart_trans_eventually x y hy).self_of_nhds
  rw [(chartAt (EE m) y).left_inv (mem_chart_source _ y)] at this
  exact this.symm

lemma lrep_scale (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (x y : HM m T)
    (hy : y ∈ (chartAt (EE m) x).source) :
    lrep σ y =ᶠ[𝓝 (zp y)] fun w => (lam x y)⁻¹ • lrep σ x (lam x y • w) := by
  rw [zp_eq]
  have hopen : IsOpen ((chartAt (EE m) y).target ∩
      (chartAt (EE m) y).symm ⁻¹' (chartAt (EE m) x).source) :=
    (chartAt (EE m) y).isOpen_inter_preimage_symm (chartAt (EE m) x).open_source
  have hmem : chartAt (EE m) y y ∈ (chartAt (EE m) y).target ∩
      (chartAt (EE m) y).symm ⁻¹' (chartAt (EE m) x).source := by
    refine ⟨(chartAt (EE m) y).map_source (mem_chart_source _ y), ?_⟩
    simp only [mem_preimage]; rw [(chartAt (EE m) y).left_inv (mem_chart_source _ y)]; exact hy
  filter_upwards [chart_trans_eventually x y hy, hopen.mem_nhds hmem] with w hw hw'
  obtain ⟨hw1, hw2⟩ := hw'
  simp only [mem_preimage] at hw2
  set y' := (chartAt (EE m) y).symm w with hy'
  have e1 : chartAt (EE m) y y' = w := (chartAt (EE m) y).right_inv hw1
  have hy'y : y' ∈ (chartAt (EE m) y).source := (chartAt (EE m) y).map_target hw1
  have A := lrep_chart σ y y' hy'y
  rw [e1] at A
  have B := lrep_chart σ x y' hw2
  rw [hw] at B
  rw [A, B, smul_smul]
  congr 1
  have hl := lam_pos x y hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  field_simp

lemma Gam_smul (c : ℝ) (hc : c ≠ 0) (z X Y : EE m) : Gam (c • z) X Y = c⁻¹ • Gam z X Y := by
  rw [Gam_apply, Gam_apply, norm_smul, Real.norm_eq_abs]
  simp only [inner_smul_left, RCLike.conj_to_real, smul_smul, smul_add, smul_sub]
  have : |c| ^ 2 = c ^ 2 := sq_abs c
  rw [mul_pow, this]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · congr 1
    · congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    · congr 1; field_simp

lemma covH_chart (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (x y : HM m T)
    (hy : y ∈ (chartAt (EE m) x).source) (v : TangentSpace (𝓡 (m + 1)) y)
    (hd : DifferentiableAt ℝ (lrep σ x) (chartAt (EE m) x y)) :
    tv (covH m T σ y v) = fderiv ℝ (lrep σ x) (chartAt (EE m) x y) (tv v) +
      Gam (chartAt (EE m) x y) (tv v) (lrep σ x (chartAt (EE m) x y)) := by
  rw [covH_apply, (lrep_scale σ x y hy).fderiv_eq]
  have hl := lam_pos x y hy
  have hls : lam x y • zp y = chartAt (EE m) x y := by rw [zp_eq, lam_smul x y hy]
  have hd' : DifferentiableAt ℝ (lrep σ x) (lam x y • zp y) := by rw [hls]; exact hd
  have h := (hd'.hasFDerivAt.comp (zp y) ((hasFDerivAt_id (zp y)).const_smul (lam x y))).const_smul
    (lam x y)⁻¹
  have hf : fderiv ℝ (fun w => (lam x y)⁻¹ • lrep σ x (lam x y • w)) (zp y) =
      fderiv ℝ (lrep σ x) (chartAt (EE m) x y) := by
    rw [show (fun w => (lam x y)⁻¹ • lrep σ x (lam x y • w)) =
      (lam x y)⁻¹ • (lrep σ x ∘ HSMul.hSMul (lam x y)) from rfl, h.fderiv, hls]
    ext1 u
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [hf]
  have hσ := lrep_chart σ x y hy
  have hσ' : tv (σ y) = (lam x y)⁻¹ • lrep σ x (chartAt (EE m) x y) := by
    rw [hσ, ← lam, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have hzp : zp y = (lam x y)⁻¹ • chartAt (EE m) x y := by
    rw [← hls, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [hzp, hσ', Gam_smul _ (inv_ne_zero hl.ne'), map_smul, inv_inv, smul_smul,
    mul_inv_cancel₀ hl.ne', one_smul]
  rfl

lemma lrep_cov (Z Y : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p) (x y : HM m T)
    (hy : y ∈ (chartAt (EE m) x).source)
    (hd : DifferentiableAt ℝ (lrep Z x) (chartAt (EE m) x y)) :
    lrep (fun p => covH m T Z p (Y p)) x (chartAt (EE m) x y) =
      fderiv ℝ (lrep Z x) (chartAt (EE m) x y) (lrep Y x (chartAt (EE m) x y)) +
        Gam (chartAt (EE m) x y) (lrep Y x (chartAt (EE m) x y)) (lrep Z x (chartAt (EE m) x y)) := by
  rw [lrep_chart _ x y hy, lrep_chart Y x y hy, ← lam]
  have h := covH_chart Z x y hy (Y y) hd
  rw [show tv ((fun p => covH m T Z p (Y p)) y) = tv (covH m T Z y (Y y)) from rfl, h,
    map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_add]

lemma lrep_contDiffAt (σ : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hσ : OMA.S_mo_314701.IsSmoothVectorField (m + 1) σ) (x : HM m T) :
    ContDiffAt ℝ 2 (lrep σ x) (zp x) := by
  have h := VectorField.contMDiffWithinAt_mpullbackWithin_extChartAt_symm (n := ∞) (m := 2) (s := univ)
    (((hσ x).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffWithinAt) uniqueMDiffOn_univ (mem_univ x)
    (WithTop.coe_le_coe.mpr le_top)
  rw [contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt] at h
  have hn : (extChartAt (𝓡 (m + 1)) x).target ∩ (extChartAt (𝓡 (m + 1)) x).symm ⁻¹' univ ∈
      𝓝 (extChartAt (𝓡 (m + 1)) x x) := by
    rw [preimage_univ, inter_univ]; exact extChartAt_target_mem_nhds x
  exact h.contDiffAt hn

end OMA.Mo314701Aux

-- ===== chunk from X392B6.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

/-- derivative of the Christoffel map in direction `W` -/
noncomputable def dGam (z W A B : EE m) : EE m :=
  -(‖z‖ ^ 2)⁻¹ • (inner ℝ W A • B + inner ℝ W B • A - inner ℝ A B • W) +
    (2 * inner ℝ z W / (‖z‖ ^ 2) ^ 2) • (inner ℝ z A • B + inner ℝ z B • A - inner ℝ A B • z)

lemma fderiv_Gam_comp (A B : EE m → EE m) (z0 : EE m) (hz : z0 ≠ 0)
    (hA : DifferentiableAt ℝ A z0) (hB : DifferentiableAt ℝ B z0) (v : EE m) :
    HasFDerivAt (fun z => Gam z (A z) (B z))
      (fderiv ℝ (fun z => Gam z (A z) (B z)) z0) z0 ∧
    fderiv ℝ (fun z => Gam z (A z) (B z)) z0 v =
      Gam z0 (fderiv ℝ A z0 v) (B z0) + Gam z0 (A z0) (fderiv ℝ B z0 v) + dGam z0 v (A z0) (B z0) := by
  have hne : ‖z0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hs := ((hasFDerivAt_inv hne).comp z0 (hasStrictFDerivAt_norm_sq z0).hasFDerivAt).neg
  have hA' := hA.hasFDerivAt
  have hB' := hB.hasFDerivAt
  have hzA := (hasFDerivAt_id z0).inner ℝ hA'
  have hzB := (hasFDerivAt_id z0).inner ℝ hB'
  have hAB := hA'.inner ℝ hB'
  have hall := hs.smul (((hzA.smul hB').add (hzB.smul hA')).sub (hAB.smul (hasFDerivAt_id z0)))
  have hfun : (fun z => Gam z (A z) (B z)) =
      (-(fun x : ℝ => x⁻¹) ∘ fun x : EE m => ‖x‖ ^ 2) • ((fun t => inner ℝ (id t) (A t)) • B +
        (fun t => inner ℝ (id t) (B t)) • A - (fun t => inner ℝ (A t) (B t)) • id) := by
    funext z; rw [Gam_apply]; rfl
  rw [hfun]
  refine ⟨hall.differentiableAt.hasFDerivAt, ?_⟩
  rw [hall.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, dGam, Gam_apply, Pi.neg_apply,
    Pi.smul_apply', Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  simp only [smul_add, smul_sub, add_smul, sub_smul, smul_smul, smul_eq_mul, real_inner_comm z0 v]
  module

/-- the curvature tensor in the chart -/
noncomputable def Rt (z X Y Z : EE m) : EE m :=
  dGam z X Y Z - dGam z Y X Z + Gam z X (Gam z Y Z) - Gam z Y (Gam z X Z)

lemma fderiv_GS (LZ LS : EE m → EE m) (z0 : EE m) (hz : z0 ≠ 0) (cZ : ContDiffAt ℝ 2 LZ z0)
    (dS : DifferentiableAt ℝ LS z0) (v : EE m) :
    fderiv ℝ (fun z => fderiv ℝ LZ z (LS z) + Gam z (LS z) (LZ z)) z0 v =
      fderiv ℝ (fderiv ℝ LZ) z0 v (LS z0) + fderiv ℝ LZ z0 (fderiv ℝ LS z0 v) +
        (Gam z0 (fderiv ℝ LS z0 v) (LZ z0) + Gam z0 (LS z0) (fderiv ℝ LZ z0 v) +
          dGam z0 v (LS z0) (LZ z0)) := by
  have dZ : DifferentiableAt ℝ LZ z0 := cZ.differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (fderiv ℝ LZ) z0 :=
    (cZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 := d2.hasFDerivAt.clm_apply dS.hasFDerivAt
  obtain ⟨h2, h2v⟩ := fderiv_Gam_comp LS LZ z0 hz dS dZ v
  rw [show (fun z => fderiv ℝ LZ z (LS z) + Gam z (LS z) (LZ z)) =
    (fun z => fderiv ℝ LZ z (LS z)) + (fun z => Gam z (LS z) (LZ z)) from rfl,
    (h1.add h2).fderiv]
  rw [ContinuousLinearMap.add_apply, h2v]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

lemma curv_chart (X Y Z : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hX : OMA.S_mo_314701.IsSmoothVectorField (m + 1) X)
    (hY : OMA.S_mo_314701.IsSmoothVectorField (m + 1) Y)
    (hZ : OMA.S_mo_314701.IsSmoothVectorField (m + 1) Z) (x : HM m T) :
    tv (OMA.S_mo_314701.riemannCurvature (m + 1) (covH m T) X Y Z x) =
      Rt (zp x) (tv (X x)) (tv (Y x)) (tv (Z x)) := by
  have hz0 := zp_ne_zero x
  have cZ := lrep_contDiffAt Z hZ x
  have dX := (lrep_contDiffAt X hX x).differentiableAt (by simp)
  have dY := (lrep_contDiffAt Y hY x).differentiableAt (by simp)
  have dZev : ∀ᶠ z in 𝓝 (zp x), DifferentiableAt ℝ (lrep Z x) z :=
    (cZ.eventually (by simp)).mono fun z h => h.differentiableAt (by simp)
  have hW : ∀ S : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p,
      lrep (fun p => covH m T Z p (S p)) x =ᶠ[𝓝 (zp x)]
        fun z => fderiv ℝ (lrep Z x) z (lrep S x z) + Gam z (lrep S x z) (lrep Z x z) := by
    intro S
    filter_upwards [dZev, extChartAt_target_mem_nhds (I := 𝓡 (m + 1)) x] with z hd hz
    have hy : (extChartAt (𝓡 (m + 1)) x).symm z ∈ (chartAt (EE m) x).source := by
      rw [← extChartAt_source (I := 𝓡 (m + 1))]; exact (extChartAt _ x).map_target hz
    have hcz : chartAt (EE m) x ((extChartAt (𝓡 (m + 1)) x).symm z) = z := by
      rw [← extChartAt_eq']; exact (extChartAt _ x).right_inv hz
    have := lrep_cov Z S x _ hy (by rw [hcz]; exact hd)
    rwa [hcz] at this
  have hsym := cZ.isSymmSndFDerivAt (by simp)
  have hL := mlieBracket_eq X Y x
  unfold OMA.S_mo_314701.riemannCurvature
  change tv (covH m T (fun y => covH m T Z y (Y y)) x (X x)) -
    tv (covH m T (fun y => covH m T Z y (X y)) x (Y x)) -
    tv (covH m T Z x (VectorField.mlieBracket (𝓡 (m + 1)) X Y x)) = _
  have e1 : tv ((fun y => covH m T Z y (Y y)) x) =
      fderiv ℝ (lrep Z x) (zp x) (tv (Y x)) + Gam (zp x) (tv (Y x)) (tv (Z x)) := covH_apply _ _ _
  have e2 : tv ((fun y => covH m T Z y (X y)) x) =
      fderiv ℝ (lrep Z x) (zp x) (tv (X x)) + Gam (zp x) (tv (X x)) (tv (Z x)) := covH_apply _ _ _
  have h1 : tv (covH m T (fun y => covH m T Z y (Y y)) x (X x)) =
      fderiv ℝ (lrep (fun y => covH m T Z y (Y y)) x) (zp x) (tv (X x)) +
        Gam (zp x) (tv (X x)) (tv ((fun y => covH m T Z y (Y y)) x)) := covH_apply _ _ _
  rw [(hW Y).fderiv_eq, fderiv_GS _ _ _ hz0 cZ dY, e1, lrep_self, lrep_self] at h1
  have h2 : tv (covH m T (fun y => covH m T Z y (X y)) x (Y x)) =
      fderiv ℝ (lrep (fun y => covH m T Z y (X y)) x) (zp x) (tv (Y x)) +
        Gam (zp x) (tv (Y x)) (tv ((fun y => covH m T Z y (X y)) x)) := covH_apply _ _ _
  rw [(hW X).fderiv_eq, fderiv_GS _ _ _ hz0 cZ dX, e2, lrep_self, lrep_self] at h2
  have h3 : tv (covH m T Z x (VectorField.mlieBracket (𝓡 (m + 1)) X Y x)) =
      fderiv ℝ (lrep Z x) (zp x) (tv (VectorField.mlieBracket (𝓡 (m + 1)) X Y x)) +
        Gam (zp x) (tv (VectorField.mlieBracket (𝓡 (m + 1)) X Y x)) (tv (Z x)) := covH_apply _ _ _
  rw [hL] at h3
  rw [h1, h2, h3]
  rw [hsym (tv (Y x)) (tv (X x))]
  unfold Rt
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  abel

end OMA.Mo314701Aux

-- ===== chunk from X392B7.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

lemma Rt_inner (z u v : EE m) (hz : z ≠ 0) :
    inner ℝ (Rt z u v v) u =
      (1 / ‖z‖ ^ 2) * ((inner ℝ v v - inner ℝ z v ^ 2 / ‖z‖ ^ 2) *
          (inner ℝ u u - inner ℝ z u ^ 2 / ‖z‖ ^ 2) -
        (inner ℝ u v - inner ℝ z u * inner ℝ z v / ‖z‖ ^ 2) ^ 2) := by
  have hs : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  unfold Rt dGam
  simp only [Gam_apply, inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
    inner_sub_right, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm u z, real_inner_comm v z, real_inner_comm v u]
  field_simp
  ring

lemma parseval (c : ℝ) (hc : 0 < c) (e : Fin (m + 1) → EE m)
    (he : ∀ i j, c * inner ℝ (e i) (e j) = if i = j then 1 else 0) (a b : EE m) :
    ∑ i, inner ℝ a (e i) * inner ℝ (e i) b = inner ℝ a b / c := by
  set f : Fin (m + 1) → EE m := fun i => √c • e i with hf
  have hon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [hf, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [← mul_assoc, Real.mul_self_sqrt hc.le, he]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have key := (OrthonormalBasis.mk hon hsp.ge).sum_inner_mul_inner a b
  simp only [OrthonormalBasis.coe_mk, hf, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at key
  have hs : ∀ i, √c * inner ℝ a (e i) * (√c * inner ℝ (e i) b) =
      c * (inner ℝ a (e i) * inner ℝ (e i) b) := by
    intro i
    have := Real.mul_self_sqrt hc.le
    calc √c * inner ℝ a (e i) * (√c * inner ℝ (e i) b) =
        (√c * √c) * (inner ℝ a (e i) * inner ℝ (e i) b) := by ring
      _ = _ := by rw [this]
  simp only [hs, ← Finset.mul_sum] at key
  field_simp
  linarith

lemma ricci_term (c s E0 : ℝ) (hs : s ≠ 0) (z v u : EE m) (hsz : ‖z‖ ^ 2 = s)
    (hE0 : E0 = inner ℝ v v - inner ℝ z v ^ 2 / s) :
    c * ((1 / ‖z‖ ^ 2) * ((inner ℝ v v - inner ℝ z v ^ 2 / ‖z‖ ^ 2) *
          (inner ℝ u u - inner ℝ z u ^ 2 / ‖z‖ ^ 2) -
        (inner ℝ u v - inner ℝ z u * inner ℝ z v / ‖z‖ ^ 2) ^ 2)) =
      (c / s) * E0 * inner ℝ u u - (c / s) * (E0 / s) * (inner ℝ z u * inner ℝ u z) -
        (c / s) * (inner ℝ (v - (inner ℝ z v / s) • z) u * inner ℝ u (v - (inner ℝ z v / s) • z)) := by
  rw [hsz, hE0]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm u z, real_inner_comm v u]
  field_simp

lemma ricci_HM (x : HM m T) (E : Fin (m + 1) → Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hE : OMA.S_mo_314701.IsSmoothOrthonormalFrameAt (m + 1) x E)
    (V : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hV : OMA.S_mo_314701.IsSmoothVectorField (m + 1) V) :
    OMA.S_mo_314701.ricciQuadratic (m + 1) (covH m T) E V x =
      ((m : ℝ) - 1) * (inner ℝ (tv (V x)) (tv (V x)) -
        inner ℝ (zp x) (tv (V x)) ^ 2 / ‖zp x‖ ^ 2) / ‖zp x‖ ^ 2 := by
  unfold OMA.S_mo_314701.ricciQuadratic
  have hz := zp_ne_zero x
  have hs : ‖zp x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hc : 0 < coef (ρm m) (zp x) := coef_pos _ (ρm_pos m) hz
  have he : ∀ i j, coef (ρm m) (zp x) * inner ℝ (tv (E i x)) (tv (E j x)) =
      if i = j then 1 else 0 := by
    intro i j; have := hE.2 i j; rwa [inner_HM, ← zp_eq] at this
  have term : ∀ i, @inner ℝ (TangentSpace (𝓡 (m + 1)) x) _
      (OMA.S_mo_314701.riemannCurvature (m + 1) (covH m T) (E i) V V x) (E i x) =
      coef (ρm m) (zp x) * inner ℝ (Rt (zp x) (tv (E i x)) (tv (V x)) (tv (V x))) (tv (E i x)) := by
    intro i; rw [inner_HM, ← zp_eq, curv_chart _ _ _ (hE.1 i) hV hV x]
  rw [Finset.sum_congr rfl (fun i _ => term i)]
  simp only [Rt_inner _ _ _ hz]
  simp only [ricci_term (coef (ρm m) (zp x)) (‖zp x‖ ^ 2) _ hs (zp x) (tv (V x)) _ rfl rfl]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, parseval _ hc _ he, parseval _ hc _ he]
  have hii : ∀ i, inner ℝ (tv (E i x)) (tv (E i x)) = 1 / coef (ρm m) (zp x) := by
    intro i; have := he i i; simp only [if_true] at this; field_simp; linarith
  simp only [hii, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (tv (V x)) (zp x)]
  push_cast
  field_simp
  ring

lemma ricci_nonneg (hm : 1 ≤ m) (x : HM m T)
    (E : Fin (m + 1) → Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hE : OMA.S_mo_314701.IsSmoothOrthonormalFrameAt (m + 1) x E)
    (V : Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hV : OMA.S_mo_314701.IsSmoothVectorField (m + 1) V) :
    0 ≤ OMA.S_mo_314701.ricciQuadratic (m + 1) (covH m T) E V x := by
  rw [ricci_HM x E hE V hV]
  have hz := zp_ne_zero x
  have hs : 0 < ‖zp x‖ ^ 2 := by positivity
  have hm' : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have cs := real_inner_mul_inner_self_le (zp x) (tv (V x))
  rw [real_inner_self_eq_norm_sq] at cs
  have h0 : 0 ≤ inner ℝ (tv (V x)) (tv (V x)) - inner ℝ (zp x) (tv (V x)) ^ 2 / ‖zp x‖ ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ hs]; nlinarith
  positivity

lemma ρm_sq (hm : 2 ≤ m) : ρm m ^ 2 = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
  unfold ρm
  rw [if_pos hm, Real.sq_sqrt]
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply div_nonneg <;> linarith

lemma scal_HM (hm : 2 ≤ m) (x : HM m T)
    (E : Fin (m + 1) → Π p : HM m T, TangentSpace (𝓡 (m + 1)) p)
    (hE : OMA.S_mo_314701.IsSmoothOrthonormalFrameAt (m + 1) x E) :
    OMA.S_mo_314701.scalarCurvatureAt (m + 1) (covH m T) E x = ((m : ℝ) + 1) * m := by
  unfold OMA.S_mo_314701.scalarCurvatureAt
  simp only [ricci_HM x E hE _ (hE.1 _)]
  have hz := zp_ne_zero x
  have hs : ‖zp x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hc : 0 < coef (ρm m) (zp x) := coef_pos _ (ρm_pos m) hz
  have he : ∀ i j, coef (ρm m) (zp x) * inner ℝ (tv (E i x)) (tv (E j x)) =
      if i = j then 1 else 0 := by
    intro i j; have := hE.2 i j; rwa [inner_HM, ← zp_eq] at this
  have hii : ∀ i, inner ℝ (tv (E i x)) (tv (E i x)) = 1 / coef (ρm m) (zp x) := by
    intro i; have := he i i; simp only [if_true] at this; field_simp; linarith
  have hsum : ∀ i, ((m : ℝ) - 1) * (inner ℝ (tv (E i x)) (tv (E i x)) -
      inner ℝ (zp x) (tv (E i x)) ^ 2 / ‖zp x‖ ^ 2) / ‖zp x‖ ^ 2 =
      ((m : ℝ) - 1) / ‖zp x‖ ^ 2 * (1 / coef (ρm m) (zp x)) -
        ((m : ℝ) - 1) / (‖zp x‖ ^ 2) ^ 2 * (inner ℝ (zp x) (tv (E i x)) * inner ℝ (tv (E i x)) (zp x)) := by
    intro i
    rw [hii, real_inner_comm (tv (E i x)) (zp x)]
    field_simp
  simp only [hsum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, parseval _ hc _ he, real_inner_self_eq_norm_sq]
  unfold coef
  rw [ρm_sq hm]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : (m : ℝ) - 1 ≠ 0 := by linarith
  have : (m : ℝ) + 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma hasNonneg_HM (hm : 2 ≤ m) :
    OMA.S_mo_314701.HasNonnegRicciAndScalarAtLeast (m + 1) (HM m T)
      (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) := by
  refine ⟨covH m T, ⟨covH_metric, covH_torsion⟩, fun x E hE => ⟨fun V hV =>
    ricci_nonneg (by omega) x E hE V hV, ?_⟩⟩
  rw [scal_HM hm x E hE]
  push_cast
  ring_nf
  rfl

end OMA.Mo314701Aux

-- ===== chunk from X392B8.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

variable (T) in
/-- a curve in `HM m T` from a sphere curve and a lifted angle -/
def curveH (U : ℝ → EE m) (hU : ∀ s, U s ∈ sphere (0 : EE m) 1) (φ : ℝ → ℝ) : ℝ → HM m T :=
  fun s => (⟨U s, hU s⟩, ((φ s : ℝ) : AddCircle T))

omit hT in
lemma curveH_continuous (U : ℝ → EE m) (hU : ∀ s, U s ∈ sphere (0 : EE m) 1) (φ : ℝ → ℝ)
    (hUc : Continuous U) (hφ : Continuous φ) : Continuous (curveH T U hU φ) :=
  (hUc.subtype_mk hU).prodMk ((AddCircle.continuous_mk' T).comp hφ)

lemma curveH_chart (U : ℝ → EE m) (hU : ∀ s, U s ∈ sphere (0 : EE m) 1) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (t : ℝ) :
    ∃ c : ℝ, (fun s => chartAt (EE m) (curveH T U hU φ t) (curveH T U hU φ s)) =ᶠ[𝓝 t]
      fun s => exp (φ s + c) • U s := by
  obtain ⟨a, ha⟩ := chartAt_eq (curveH T U hU φ t)
  have hsrc := mem_chart_source (EE m) (curveH T U hU φ t)
  rw [ha, chartH_source] at hsrc
  have hev := eventually_equivIco_sub a (φ t) hsrc
  refine ⟨(AddCircle.equivIco T a (φ t : AddCircle T) : ℝ) - φ t, ?_⟩
  filter_upwards [hφ.continuousAt.eventually hev] with s hs
  rw [ha, chartH_apply]
  simp only [curveH]
  congr 2
  linarith

lemma curveH_hasMFDerivAt (U : ℝ → EE m) (hU : ∀ s, U s ∈ sphere (0 : EE m) 1) (φ : ℝ → ℝ)
    (hUc : ContDiff ℝ 1 U) (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    ∃ c : ℝ, chartAt (EE m) (curveH T U hU φ t) (curveH T U hU φ t) = exp (φ t + c) • U t ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (curveH T U hU φ) t
        (ContinuousLinearMap.toSpanSingleton ℝ
          (exp (φ t + c) • (deriv φ t • U t + deriv U t))) ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 (curveH T U hU φ) t := by
  obtain ⟨c, hc⟩ := curveH_chart (T := T) U hU φ (hφ.continuous) t
  refine ⟨c, hc.self_of_nhds, ?_, ?_⟩
  · refine ⟨(curveH_continuous U hU φ hUc.continuous hφ.continuous).continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id]
    rw [extChartAt_eq']
    apply HasFDerivAt.hasFDerivWithinAt
    have hφd : HasDerivAt φ (deriv φ t) t :=
      (hφ.differentiable (by norm_num) t).hasDerivAt
    have hUd : HasDerivAt U (deriv U t) t :=
      (hUc.differentiable (by norm_num) t).hasDerivAt
    have h1 : HasDerivAt (fun s => exp (φ s + c)) (exp (φ t + c) * deriv φ t) t := by
      have := ((hφd.add_const c).exp)
      simpa [mul_comm] using this
    have h2 := h1.smul hUd
    have h3 : HasDerivAt (fun s => exp (φ s + c) • U s)
        (exp (φ t + c) • (deriv φ t • U t + deriv U t)) t := by
      refine h2.congr_deriv ?_
      rw [smul_add, smul_smul, add_comm]
    exact (h3.hasFDerivAt).congr_of_eventuallyEq hc
  · rw [contMDiffAt_iff]
    refine ⟨(curveH_continuous U hU φ hUc.continuous hφ.continuous).continuousAt, ?_⟩
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id]
    rw [extChartAt_eq']
    apply ContDiffAt.contDiffWithinAt
    have : ContDiffAt ℝ 1 (fun s => exp (φ s + c) • U s) t :=
      (((hφ.add contDiff_const).exp).smul hUc).contDiffAt
    exact this.congr_of_eventuallyEq hc

lemma curveH_norm (U : ℝ → EE m) (hU : ∀ s, U s ∈ sphere (0 : EE m) 1) (φ : ℝ → ℝ)
    (hUc : ContDiff ℝ 1 U) (hφ : ContDiff ℝ 1 φ) (t : ℝ)
    (hperp : inner ℝ (U t) (deriv U t) = 0) :
    ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (curveH T U hU φ) t 1‖ =
      ρm m * Real.sqrt (deriv φ t ^ 2 + ‖deriv U t‖ ^ 2) := by
  obtain ⟨c, hcz, hd, -⟩ := curveH_hasMFDerivAt (T := T) U hU φ hUc hφ t
  rw [hd.mfderiv]
  have hU1 : ‖U t‖ = 1 := by simpa using hU t
  rw [norm_eq_sqrt_real_inner (F := TangentSpace (𝓡 (m + 1)) (curveH T U hU φ t)), inner_HM, hcz]
  have h1 : tv (p := curveH T U hU φ t) ((ContinuousLinearMap.toSpanSingleton ℝ
      (rexp (φ t + c) • (deriv φ t • U t + deriv U t)) : ℝ →L[ℝ] EE m) 1) =
      rexp (φ t + c) • (deriv φ t • U t + deriv U t) := by
    simp [tv]
  erw [h1]
  unfold coef
  rw [real_inner_self_eq_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    hU1]
  have hw : ‖deriv φ t • U t + deriv U t‖ ^ 2 = deriv φ t ^ 2 + ‖deriv U t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hU1, hperp,
      real_inner_comm (U t) (deriv U t), hperp]
    simp only [RCLike.conj_to_real]; ring
  have he := exp_pos (φ t + c)
  have hρ := ρm_pos m
  rw [show ρm m ^ 2 / (rexp (φ t + c) * 1) ^ 2 * (rexp (φ t + c) * ‖deriv φ t • U t + deriv U t‖) ^ 2
    = ρm m ^ 2 * ‖deriv φ t • U t + deriv U t‖ ^ 2 by field_simp, hw,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]

omit hT in
lemma exists_unit_perp (hm : 1 ≤ m) (u : EE m) : ∃ w : EE m, ‖w‖ = 1 ∧ inner ℝ u w = 0 := by
  have hfr : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have h2 : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({u} : Set (EE m))
    rw [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfr
  have hv0 : (v : EE m) ≠ 0 := by simpa using hv
  refine ⟨‖(v : EE m)‖⁻¹ • (v : EE m), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2, mul_zero]

omit hT in
lemma sphere_decomp (hm : 1 ≤ m) (u1 u2 : EE m) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) :
    ∃ α : ℝ, ∃ w : EE m, 0 ≤ α ∧ α ≤ π ∧ ‖w‖ = 1 ∧ inner ℝ u1 w = 0 ∧
      u2 = cos α • u1 + sin α • w := by
  set c := inner ℝ u1 u2 with hcdef
  have hc1 : |c| ≤ 1 := by
    have := abs_real_inner_le_norm u1 u2; rw [h1, h2] at this; simpa using this
  have hcos : cos (arccos c) = c := cos_arccos (by linarith [abs_le.mp hc1]) (abs_le.mp hc1).2
  have hsin : sin (arccos c) = √(1 - c ^ 2) := sin_arccos c
  have hnorm : ‖u2 - c • u1‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1, h2, real_inner_comm u1 u2]
    simp only [RCLike.conj_to_real]; ring
  by_cases hs : 1 - c ^ 2 = 0
  · obtain ⟨w, hw1, hw2⟩ := exists_unit_perp hm u1
    refine ⟨arccos c, w, arccos_nonneg _, arccos_le_pi _, hw1, hw2, ?_⟩
    rw [hcos, hsin, hs, Real.sqrt_zero, zero_smul, add_zero]
    have : ‖u2 - c • u1‖ = 0 := by
      have := hnorm; rw [hs] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
    rw [norm_eq_zero, sub_eq_zero] at this
    exact this
  · have hpos : 0 < 1 - c ^ 2 := lt_of_le_of_ne (by nlinarith [abs_le.mp hc1]) (Ne.symm hs)
    have hsq : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr hpos
    refine ⟨arccos c, (√(1 - c ^ 2))⁻¹ • (u2 - c • u1), arccos_nonneg _, arccos_le_pi _, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsq]
      have : ‖u2 - c • u1‖ = √(1 - c ^ 2) := by
        rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
      rw [this, inv_mul_cancel₀ hsq.ne']
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h1,
        ← hcdef]; ring
    · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ hsq.ne', one_smul]; abel

lemma edist_bound (hm : 1 ≤ m) (x y : HM m T) :
    Manifold.riemannianEDist (𝓡 (m + 1)) x y ≤ ENNReal.ofReal (ρm m * √((T / 2) ^ 2 + π ^ 2)) := by
  obtain ⟨⟨u1, hu1⟩, θ1⟩ := x
  obtain ⟨⟨u2, hu2⟩, θ2⟩ := y
  have hn1 : ‖u1‖ = 1 := by simpa using hu1
  have hn2 : ‖u2‖ = 1 := by simpa using hu2
  obtain ⟨α, w, hα0, hαπ, hw1, hwp, hu2eq⟩ := sphere_decomp hm u1 u2 hn1 hn2
  obtain ⟨t1, rfl⟩ := QuotientAddGroup.mk_surjective θ1
  set Δ : ℝ := (AddCircle.equivIco T (-(T / 2)) (θ2 - ((t1 : ℝ) : AddCircle T)) : ℝ) with hΔ
  have hΔmem := (AddCircle.equivIco T (-(T / 2)) (θ2 - ((t1 : ℝ) : AddCircle T))).2
  have hΔcoe : ((Δ : ℝ) : AddCircle T) = θ2 - ((t1 : ℝ) : AddCircle T) := AddCircle.coe_equivIco
  set U : ℝ → EE m := fun s => cos (s * α) • u1 + sin (s * α) • w with hUdef
  have hUn : ∀ s, ‖U s‖ = 1 := by
    intro s
    have : ‖U s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [hUdef, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hn1, hw1, hwp, real_inner_comm u1 w, RCLike.conj_to_real]
      nlinarith [sin_sq_add_cos_sq (s * α)]
    nlinarith [norm_nonneg (U s)]
  have hU : ∀ s, U s ∈ sphere (0 : EE m) 1 := fun s => by simpa using hUn s
  set φ : ℝ → ℝ := fun s => t1 + s * Δ with hφdef
  have hUc : ContDiff ℝ 1 U := by
    simp only [hUdef]; fun_prop
  have hφc : ContDiff ℝ 1 φ := by
    simp only [hφdef]; fun_prop
  have hUd : ∀ t, HasDerivAt U (α • (-sin (t * α) • u1 + cos (t * α) • w)) t := by
    intro t
    have h1 := ((hasDerivAt_mul_const α).cos).smul_const u1 (x := t)
    have h2 := ((hasDerivAt_mul_const α).sin).smul_const w (x := t)
    refine (h1.add h2).congr_deriv ?_
    simp only [smul_add, smul_smul, neg_smul, smul_neg]
    module
  have hφd : ∀ t, deriv φ t = Δ := by
    intro t
    have : HasDerivAt φ Δ t := by
      have h := ((hasDerivAt_id t).mul_const Δ).const_add t1
      simp only [id, one_mul] at h
      exact h
    exact this.deriv
  have hperp : ∀ t, inner ℝ (U t) (deriv U t) = 0 := by
    intro t
    rw [(hUd t).deriv]
    simp only [hUdef, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_neg_right, real_inner_self_eq_norm_sq, hn1, hw1, hwp, real_inner_comm u1 w,
      RCLike.conj_to_real]
    ring
  have hnd : ∀ t, ‖deriv U t‖ ^ 2 = α ^ 2 := by
    intro t
    rw [(hUd t).deriv, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_neg_right, inner_neg_left, real_inner_self_eq_norm_sq, hn1, hw1, hwp,
      real_inner_comm u1 w, RCLike.conj_to_real]
    nlinarith [sin_sq_add_cos_sq (t * α)]
  have hγ0 : curveH T U hU φ 0 = (⟨u1, hu1⟩, ((t1 : ℝ) : AddCircle T)) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [curveH, hUdef]
    · simp [curveH, hφdef]
  have hγ1 : curveH T U hU φ 1 = (⟨u2, hu2⟩, θ2) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [curveH, hUdef, hu2eq]
    · simp only [curveH, hφdef, one_mul, AddCircle.coe_add, hΔcoe]
      abel
  have hcm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 (curveH T U hU φ) := fun t => by
    obtain ⟨c, -, -, h⟩ := curveH_hasMFDerivAt (T := T) U hU φ hUc hφc t
    exact h
  have hΔb : Δ ^ 2 ≤ (T / 2) ^ 2 := by
    have := hT.out
    apply sq_le_sq'
    · linarith [hΔmem.1]
    · linarith [hΔmem.2]
  have hαb : α ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ hα0 hαπ 2
  calc _ ≤ Manifold.pathELength (𝓡 (m + 1)) (curveH T U hU φ) 0 1 :=
        Manifold.riemannianEDist_le_pathELength hcm.contMDiffOn hγ0 hγ1 zero_le_one
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (ρm m * √(Δ ^ 2 + α ^ 2)) := by
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
        congr 1
        funext t
        rw [← ofReal_norm_eq_enorm, curveH_norm (T := T) U hU φ hUc hφc t (hperp t), hφd, hnd]
    _ = ENNReal.ofReal (ρm m * √(Δ ^ 2 + α ^ 2)) := by simp
    _ ≤ ENNReal.ofReal (ρm m * √((T / 2) ^ 2 + π ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (ρm_pos m).le
        exact Real.sqrt_le_sqrt (by linarith)

end OMA.Mo314701Aux

-- ===== chunk from X392B9.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

instance instContRBH : IsContinuousRiemannianBundle (EE m)
    (fun p : HM m T => TangentSpace (𝓡 (m + 1)) p) :=
  ⟨⟨fun p => gH (ρm m) p, continuous_iff_continuousAt.mpr fun x => (gH_contMDiffAt _ x).continuousAt,
    fun _ _ _ => rfl⟩⟩

variable (m T) in
/-- the Riemannian metric space structure -/
noncomputable def metricHM (hm : 1 ≤ m) : MetricSpace (HM m T) :=
  letI : EMetricSpace (HM m T) := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HM m T)
  EMetricSpace.toMetricSpace (fun x y =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (edist_bound hm x y))

example (hm : 1 ≤ m) : (metricHM m T hm).toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace (HM m T)) := rfl

lemma isRiem_HM (hm : 1 ≤ m) :
    letI := metricHM m T hm
    IsRiemannianManifold (𝓡 (m + 1)) (HM m T) := by
  letI := metricHM m T hm
  exact ⟨fun x y => rfl⟩

lemma diam_HM (hm : 1 ≤ m) :
    letI := metricHM m T hm
    Metric.diam (univ : Set (HM m T)) ≤ ρm m * √((T / 2) ^ 2 + π ^ 2) := by
  letI := metricHM m T hm
  apply Metric.diam_le_of_forall_dist_le (by positivity [ρm_pos m])
  intro x _ y _
  rw [dist_edist]
  have h := edist_bound (T := T) hm x y
  have : edist x y = Manifold.riemannianEDist (𝓡 (m + 1)) x y := rfl
  rw [this]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity [ρm_pos m]) h

end OMA.Mo314701Aux

-- ===== chunk from X392B10.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

lemma atlas_eq (e : OpenPartialHomeomorph (HM m T) (EE m)) (he : e ∈ atlas (EE m) (HM m T)) :
    ∃ a : ℝ, e = chartH m T a := by
  rcases he with h | h
  · exact ⟨0, h⟩
  · exact ⟨T / 2, h⟩

lemma symm_mfderiv (e : OpenPartialHomeomorph (HM m T) (EE m)) (he : e ∈ atlas (EE m) (HM m T))
    (y : EE m) (hy : y ∈ e.target) :
    mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e.symm y =
      (‖chartAt (EE m) (e.symm y) (e.symm y)‖ / ‖y‖) • ContinuousLinearMap.id ℝ (EE m) := by
  have hmd := mdifferentiableAt_atlas_symm (I := 𝓡 (m + 1)) he hy
  obtain ⟨a, rfl⟩ := atlas_eq e he
  obtain ⟨b, hb⟩ := chartAt_eq ((chartH m T a).symm y)
  have hsrc := mem_chart_source (EE m) ((chartH m T a).symm y)
  rw [hb] at hsrc
  have hz0 : y ∈ ((chartH m T a).symm.trans (chartH m T b)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy, hsrc⟩
  have h := hasFDerivAt_chartH_trans a b hz0
  have hm : HasMFDerivAt (𝓡 (m + 1)) (𝓡 (m + 1)) (chartH m T a).symm y
      ((‖chartAt (EE m) ((chartH m T a).symm y) ((chartH m T a).symm y)‖ / ‖y‖) •
        ContinuousLinearMap.id ℝ (EE m)) := by
    refine ⟨hmd.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id]
    rw [extChartAt_eq', hb]
    exact h.hasFDerivWithinAt
  exact hm.mfderiv

lemma target_ne_zero (e : OpenPartialHomeomorph (HM m T) (EE m))
    (he : e ∈ atlas (EE m) (HM m T)) (y : EE m) (hy : y ∈ e.target) : y ≠ 0 := by
  obtain ⟨a, rfl⟩ := atlas_eq e he
  rw [chartH_target] at hy
  exact norm_pos_iff.mp ((exp_pos a).trans hy.1)

omit hT in
lemma single_aux (c l : ℝ) (i j : Fin (m + 1)) :
    c * inner ℝ ((l • ContinuousLinearMap.id ℝ (EE m)) (EuclideanSpace.single i 1))
      ((l • ContinuousLinearMap.id ℝ (EE m)) (EuclideanSpace.single j 1)) =
      c * l ^ 2 * (if i = j then 1 else 0) := by
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_id', id,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, EuclideanSpace.inner_single_left,
    PiLp.single_apply, map_one, one_mul]
  split_ifs <;> ring

lemma vol_density (e : OpenPartialHomeomorph (HM m T) (EE m)) (he : e ∈ atlas (EE m) (HM m T))
    (y : EE m) (hy : y ∈ e.target) :
    ENNReal.ofReal (Real.sqrt ((Matrix.of fun i j : Fin (m + 1) =>
        @inner ℝ (TangentSpace (𝓡 (m + 1)) (e.symm y)) _
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e.symm y (EuclideanSpace.single j 1))).det)) =
      ENNReal.ofReal ((ρm m / ‖y‖) ^ (m + 1)) := by
  have hy0 := target_ne_zero e he y hy
  have hp : e.symm y ∈ (chartAt (EE m) (e.symm y)).source := mem_chart_source _ _
  have hc0 := chartAt_ne_zero (e.symm y) (e.symm y) hp
  have hmat : (Matrix.of fun i j : Fin (m + 1) =>
        @inner ℝ (TangentSpace (𝓡 (m + 1)) (e.symm y)) _
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e.symm y (EuclideanSpace.single j 1))) =
      coef (ρm m) y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    ext i j
    rw [Matrix.of_apply, inner_HM, symm_mfderiv e he y hy]
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← coef_scale (ρm m) hc0 hy0]
    exact single_aux _ _ i j
  rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  congr 1
  have : coef (ρm m) y = (ρm m / ‖y‖) ^ 2 := by unfold coef; ring
  rw [this, ← pow_mul, show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, Real.sqrt_sq]
  have := ρm_pos m
  positivity

end OMA.Mo314701Aux

-- ===== chunk from X392B11.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

variable (m T) in
/-- the common inverse of all charts -/
noncomputable def Ssym (z : EE m) : HM m T := (sproj m z, ((log ‖z‖ : ℝ) : AddCircle T))

lemma chartH_symm_eq (a : ℝ) : ((chartH m T a).symm : EE m → HM m T) = Ssym m T := rfl

noncomputable instance instMeasHM : MeasurableSpace (HM m T) := borel _

instance instBorelHM : BorelSpace (HM m T) := ⟨rfl⟩

omit hT in
lemma Ssym_measurable : Measurable (Ssym m T) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro z hz
  have hz0 : z ≠ 0 := hz
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.prodMk (continuousAt_sproj hz0)
  exact (AddCircle.continuous_mk' T).continuousAt.comp
    ((continuousAt_log (norm_ne_zero_iff.mpr hz0)).comp continuous_norm.continuousAt)

omit hT in
lemma sproj_smul (c : ℝ) (hc : 0 < c) (z : EE m) : sproj m (c • z) = sproj m z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    apply Subtype.ext
    rw [sproj_val hcz, sproj_val hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp

omit hT in
lemma Ssym_scale (z : EE m) : Ssym m T (exp T • z) = Ssym m T z := by
  unfold Ssym
  rw [sproj_smul _ (exp_pos T)]
  by_cases hz : z = 0
  · subst hz; rw [smul_zero]
  · congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos T), log_mul (exp_pos T).ne'
      (norm_ne_zero_iff.mpr hz), log_exp, add_comm, AddCircle.coe_add_period]

/-- open annulus -/
def ann (a b : ℝ) : Set (EE m) := {z | exp a < ‖z‖ ∧ ‖z‖ < exp b}

omit hT in
lemma ann_measurable (a b : ℝ) : MeasurableSet (ann (m := m) a b) :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

variable (m) in
/-- the volume density in the charts -/
noncomputable def dens (z : EE m) : ENNReal := ENNReal.ofReal ((ρm m / ‖z‖) ^ (m + 1))

omit hT in
lemma dens_measurable : Measurable (dens m) := by
  unfold dens; fun_prop

variable (m T) in
/-- the Riemannian volume measure -/
noncomputable def muH : Measure (HM m T) :=
  Measure.map (Ssym m T) ((volume.restrict (ann 0 T)).withDensity (dens m))

omit hT in
lemma muH_apply (s : Set (HM m T)) (hs : MeasurableSet s) :
    muH m T s = ∫⁻ z in Ssym m T ⁻¹' s ∩ ann 0 T, dens m z := by
  unfold muH
  rw [Measure.map_apply Ssym_measurable hs, withDensity_apply _ (Ssym_measurable hs),
    Measure.restrict_restrict (Ssym_measurable hs)]

omit hT in
lemma scale_ann (Q : Set (EE m)) (hQ : MeasurableSet Q) (hQi : ∀ z, exp T • z ∈ Q ↔ z ∈ Q)
    (a b : ℝ) :
    ∫⁻ z in Q ∩ ann (a + T) (b + T), dens m z = ∫⁻ z in Q ∩ ann a b, dens m z := by
  have he := exp_pos T
  have himg : (fun z : EE m => exp T • z) '' (Q ∩ ann a b) = Q ∩ ann (a + T) (b + T) := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzQ, hz1, hz2⟩, rfl⟩
      refine ⟨(hQi z).mpr hzQ, ?_, ?_⟩
      · show exp (a + T) < ‖exp T • z‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, exp_add, mul_comm]
        exact mul_lt_mul_of_pos_left hz1 he
      · show ‖exp T • z‖ < exp (b + T)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, exp_add, mul_comm (exp b)]
        exact mul_lt_mul_of_pos_left hz2 he
    · rintro ⟨hwQ, hw1, hw2⟩
      refine ⟨(exp T)⁻¹ • w, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← hQi, smul_smul, mul_inv_cancel₀ he.ne', one_smul]; exact hwQ
      · show exp a < ‖(exp T)⁻¹ • w‖
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, inv_mul_eq_div, lt_div_iff₀ he,
          ← exp_add]
        exact hw1
      · show ‖(exp T)⁻¹ • w‖ < exp b
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, inv_mul_eq_div, div_lt_iff₀ he,
          ← exp_add]
        exact hw2
      · simp only [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := fun z : EE m => exp T • z) volume
    (hQ.inter (ann_measurable a b))
    (fun x _ => ((hasFDerivAt_id x).const_smul (exp T)).hasFDerivWithinAt)
    (fun x _ y _ hxy => smul_right_injective (EE m) he.ne' hxy)]
  apply setLIntegral_congr_fun (hQ.inter (ann_measurable a b))
  intro z hz
  have hz0 : 0 < ‖z‖ := (exp_pos a).trans hz.2.1
  have hdet : (exp T • ContinuousLinearMap.id ℝ (EE m)).det = exp T ^ (m + 1) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  unfold dens
  beta_reduce
  rw [hdet, abs_of_pos (pow_pos he _), ← ENNReal.ofReal_mul (pow_pos he _).le]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, ← mul_pow]
  congr 1
  field_simp

omit hT in
lemma split_ann (Q : Set (EE m)) (hQ : MeasurableSet Q) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ z in Q ∩ ann a c, dens m z =
      (∫⁻ z in Q ∩ ann a b, dens m z) + ∫⁻ z in Q ∩ ann b c, dens m z := by
  have hae : (Q ∩ ann a c : Set (EE m)) =ᵐ[volume] ((Q ∩ ann a b) ∪ (Q ∩ ann b c) : Set (EE m)) := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null _ (Measure.addHaar_sphere volume (0 : EE m) (exp b))
      rintro z ⟨⟨hzQ, hz1, hz2⟩, hz⟩
      simp only [mem_union, mem_inter_iff, not_or, not_and] at hz
      simp only [mem_sphere_zero_iff_norm]
      rcases lt_trichotomy ‖z‖ (exp b) with h | h | h
      · exact absurd ⟨hz1, h⟩ (hz.1 hzQ)
      · exact h
      · exact absurd ⟨h, hz2⟩ (hz.2 hzQ)
    · rw [diff_eq_empty.mpr]
      · exact measure_empty
      rintro z (⟨hzQ, hz1, hz2⟩ | ⟨hzQ, hz1, hz2⟩)
      · exact ⟨hzQ, hz1, hz2.trans_le (exp_le_exp.mpr hbc)⟩
      · exact ⟨hzQ, (exp_le_exp.mpr hab).trans_lt hz1, hz2⟩
  have hdisj : Disjoint (Q ∩ ann a b) (Q ∩ ann b c) := by
    rw [Set.disjoint_left]
    rintro z ⟨-, -, hz2⟩ ⟨-, hz1, -⟩
    exact absurd (hz2.trans hz1) (lt_irrefl _)
  rw [setLIntegral_congr hae]
  exact lintegral_union (μ := volume) (f := dens m) (hQ.inter (ann_measurable b c)) hdisj

lemma isRiemVol_HM : OMA.S_mo_314701.IsRiemannianVolume (m + 1) (HM m T) (muH m T) := by
  intro e he s hs hsub
  have himg : e '' s = Ssym m T ⁻¹' s ∩ e.target := by
    rw [e.image_eq_target_inter_inv_preimage hsub, inter_comm]
    obtain ⟨a, rfl⟩ := atlas_eq e he
    rfl
  have hmeas : MeasurableSet (e '' s) := by
    rw [himg]; exact (Ssym_measurable hs).inter e.open_target.measurableSet
  rw [muH_apply s hs, setLIntegral_congr_fun hmeas (fun y hy => vol_density e he y
    (by rw [himg] at hy; exact hy.2)), himg]
  change _ = ∫⁻ z in Ssym m T ⁻¹' s ∩ e.target, dens m z
  have hQ : MeasurableSet (Ssym m T ⁻¹' s) := Ssym_measurable hs
  have hQi : ∀ z, exp T • z ∈ Ssym m T ⁻¹' s ↔ z ∈ Ssym m T ⁻¹' s := by
    intro z; simp only [mem_preimage, Ssym_scale]
  rcases he with rfl | rfl
  · rw [chartH_target, show (0 : ℝ) + T = T by ring]
    rfl
  · have hT0 := hT.out
    rw [chartH_target]
    change _ = ∫⁻ z in Ssym m T ⁻¹' s ∩ ann (T / 2) (T / 2 + T), dens m z
    have hsc := scale_ann _ hQ hQi 0 (T / 2)
    rw [zero_add] at hsc
    rw [split_ann _ hQ (T / 2) T (T / 2 + T) (by linarith) (by linarith), hsc,
      split_ann _ hQ 0 (T / 2) T (by linarith) (by linarith), add_comm]

end OMA.Mo314701Aux

-- ===== chunk from X392B12.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
variable {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]

lemma radial_integral :
    ∫ y in Ioi (0 : ℝ), y ^ m • (Ioo 1 (exp T)).indicator (fun r => (ρm m / r) ^ (m + 1)) y =
      ρm m ^ (m + 1) * T := by
  have h1 : (fun y : ℝ => y ^ m • (Ioo 1 (exp T)).indicator (fun r => (ρm m / r) ^ (m + 1)) y) =
      (Ioo 1 (exp T)).indicator (fun y => ρm m ^ (m + 1) * y⁻¹) := by
    funext y
    by_cases hy : y ∈ Ioo 1 (exp T)
    · rw [indicator_of_mem hy, indicator_of_mem hy, smul_eq_mul]
      have : 0 < y := lt_trans one_pos hy.1
      rw [div_pow, pow_succ]
      field_simp
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
  rw [h1, setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo 1 (exp T) = Ioo 1 (exp T) from
      Set.inter_eq_right.mpr (fun y (hy : y ∈ Ioo 1 (exp T)) => (lt_trans one_pos hy.1 : (0:ℝ) < y)),
    integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by
      have := hT.out; exact (one_lt_exp_iff.mpr this).le),
    integral_inv_of_pos one_pos (exp_pos T), div_one, log_exp]

lemma muH_univ :
    muH m T univ = ENNReal.ofReal (((m : ℝ) + 1) *
      (√π ^ (m + 1) / Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) * (ρm m ^ (m + 1) * T)) := by
  set g : ℝ → ℝ := (Ioo 1 (exp T)).indicator (fun r => (ρm m / r) ^ (m + 1)) with hg
  have hρ := ρm_pos m
  have hgn : ∀ r, 0 ≤ g r := by
    intro r; simp only [hg]; apply indicator_nonneg; intro y hy
    have : 0 < y := lt_trans one_pos hy.1
    positivity
  have step1 : muH m T univ = ∫⁻ z : EE m, ENNReal.ofReal (g ‖z‖) := by
    rw [muH_apply univ MeasurableSet.univ, preimage_univ, univ_inter,
      ← lintegral_indicator (ann_measurable 0 T)]
    congr 1
    funext z
    by_cases hz : z ∈ ann (m := m) 0 T
    · have hz' : ‖z‖ ∈ Ioo 1 (exp T) := by
        have := hz; simp only [ann, mem_setOf_eq, exp_zero] at this; exact this
      rw [indicator_of_mem hz, hg, indicator_of_mem hz', dens]
    · have hz' : ‖z‖ ∉ Ioo 1 (exp T) := by
        intro h; apply hz; simp only [ann, mem_setOf_eq, exp_zero]; exact h
      rw [indicator_of_notMem hz, hg, indicator_of_notMem hz', ENNReal.ofReal_zero]
  have hint : Integrable (fun z : EE m => g ‖z‖) volume := by
    rw [integrable_fun_norm_addHaar volume]
    have h1 : (fun y : ℝ => y ^ (Module.finrank ℝ (EE m) - 1) • g y) =
        (Ioo 1 (exp T)).indicator (fun y => y ^ m • (ρm m / y) ^ (m + 1)) := by
      funext y
      rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
      by_cases hy : y ∈ Ioo 1 (exp T)
      · rw [indicator_of_mem hy, hg, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hg, indicator_of_notMem hy, smul_zero]
    rw [h1]
    apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.smul (continuousOn_pow m)
    apply ContinuousOn.pow
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro y hy; exact (lt_of_lt_of_le one_pos hy.1).ne'
  rw [step1, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun z => hgn _)),
    integral_fun_norm_addHaar volume g, finrank_euclideanSpace_fin, Nat.add_sub_cancel,
    radial_integral]
  congr 1
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity), nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

end OMA.Mo314701Aux

-- ===== chunk from T13.lean =====
namespace OMA.Mo314701Aux
open Metric Set Real Bundle Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology

lemma rho_T {m : ℕ} (hm : 2 ≤ m) :
    ρm m * (2 * π * √(2 / ((m : ℝ) - 1))) = 2 * π * √(2 / ((m : ℝ) + 1)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold ρm
  rw [if_pos hm]
  rw [show √(((m : ℝ) - 1) / ((m : ℝ) + 1)) * (2 * π * √(2 / ((m : ℝ) - 1))) =
    2 * π * (√(((m : ℝ) - 1) / ((m : ℝ) + 1)) * √(2 / ((m : ℝ) - 1))) by ring,
    ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
  congr 2
  have : (m : ℝ) - 1 ≠ 0 := by linarith
  have : (m : ℝ) + 1 ≠ 0 := by linarith
  field_simp

lemma diam_val {m : ℕ} (hm : 2 ≤ m) :
    ρm m * √((2 * π * √(2 / ((m : ℝ) - 1)) / 2) ^ 2 + π ^ 2) = π := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ := ρm_pos m
  have hsq := ρm_sq hm
  rw [show ρm m = √(ρm m ^ 2) from (Real.sqrt_sq hρ.le).symm, ← Real.sqrt_mul (sq_nonneg _)]
  rw [show (2 * π * √(2 / ((m : ℝ) - 1)) / 2) ^ 2 = π ^ 2 * (√(2 / ((m : ℝ) - 1))) ^ 2 by ring,
    Real.sq_sqrt (div_nonneg (by norm_num) (by linarith)), hsq]
  rw [show ((m : ℝ) - 1) / ((m : ℝ) + 1) * (π ^ 2 * (2 / ((m : ℝ) - 1)) + π ^ 2) = π ^ 2 by
    have : (m : ℝ) - 1 ≠ 0 := by linarith
    have : (m : ℝ) + 1 ≠ 0 := by linarith
    field_simp; ring]
  exact Real.sqrt_sq pi_pos.le

end OMA.Mo314701Aux

theorem OMA.solution : type_of% @OMA.S_mo_314701.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hT : Fact (0 < 2 * Real.pi * √(2 / ((m : ℝ) - 1))) :=
    ⟨by
      have : 0 < √(2 / ((m : ℝ) - 1)) := Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith))
      have := Real.pi_pos
      positivity⟩
  let _ := OMA.Mo314701Aux.metricHM m (2 * Real.pi * √(2 / ((m : ℝ) - 1))) (by omega)
  refine ⟨OMA.Mo314701Aux.HM m (2 * Real.pi * √(2 / ((m : ℝ) - 1))),
    OMA.Mo314701Aux.metricHM m _ (by omega), OMA.Mo314701Aux.instChartedSpaceHM,
    OMA.Mo314701Aux.instIsManifoldHM, OMA.Mo314701Aux.instCompactHM,
    OMA.Mo314701Aux.connectedSpace_HM (by omega), OMA.Mo314701Aux.instRBH,
    OMA.Mo314701Aux.instCMRBH, OMA.Mo314701Aux.isRiem_HM (by omega),
    OMA.Mo314701Aux.instMeasHM, OMA.Mo314701Aux.instBorelHM, OMA.Mo314701Aux.muH m _,
    OMA.Mo314701Aux.isRiemVol_HM, ?_, OMA.Mo314701Aux.hasNonneg_HM hm, ?_⟩
  · have h := OMA.Mo314701Aux.diam_HM (T := 2 * Real.pi * √(2 / ((m : ℝ) - 1))) (m := m) (by omega)
    rwa [OMA.Mo314701Aux.diam_val hm] at h
  · rw [OMA.Mo314701Aux.muH_univ, ENNReal.toReal_ofReal (by
      have := OMA.Mo314701Aux.ρm_pos m
      have := hT.out
      positivity)]
    have h := OMA.Mo314701Aux.volume_ineq (m + 1) (by omega)
    convert h using 1
    have hr : √((((m + 1 : ℕ) : ℝ) - 2) / ((m + 1 : ℕ) : ℝ)) = OMA.Mo314701Aux.ρm m := by
      unfold OMA.Mo314701Aux.ρm
      rw [if_pos hm]
      push_cast
      ring_nf
    rw [hr, Nat.add_sub_cancel]
    push_cast
    rw [← OMA.Mo314701Aux.rho_T hm]
    ring

import OMAStatements.S_mo_401716
import Mathlib

namespace W210P401716

open OMA.S_mo_401716 Filter Topology

noncomputable def ulim (a : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) a

lemma ulim_spec {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, |a n| ≤ C) :
    Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim a)) := by
  have hc : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds (Ultrafilter.map a (hyperfilter ℕ))
    (by
      rw [Ultrafilter.coe_map]
      exact Filter.tendsto_principal.2 (Eventually.of_forall fun n => abs_le.1 (h n)))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma ulim_eq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 L)) :
    ulim a = L := h.limUnder_eq

lemma ulim_add {a b : ℕ → ℝ} {C D : ℝ} (ha : ∀ n, |a n| ≤ C) (hb : ∀ n, |b n| ≤ D) :
    ulim (a + b) = ulim a + ulim b := ulim_eq ((ulim_spec ha).add (ulim_spec hb))

lemma ulim_smul {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) (c : ℝ) :
    ulim (c • a) = c * ulim a := ulim_eq ((ulim_spec ha).const_mul c)

lemma ulim_le {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, |a n| ≤ C) : |ulim a| ≤ C :=
  le_of_tendsto' (ulim_spec ha).abs ha

lemma ulim_zero {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) : ulim a = 0 :=
  ulim_eq (h.mono_left Nat.hyperfilter_le_atTop)

lemma ulim_const (c : ℝ) : ulim (fun _ => c) = c := ulim_eq tendsto_const_nhds

noncomputable def e (n : ℕ) : ell1 := lp.single 1 n (1 : ℝ)

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

lemma e_apply (n m : ℕ) : (e n) m = if m = n then 1 else 0 := by
  rw [e, lp.coeFn_single]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

lemma coord_le (x : ell1) (i : ℕ) : |x i| ≤ ‖x‖ := by
  have := lp.norm_apply_le_norm (p := 1) (by norm_num) x i
  simpa using this

lemma two_le (x : ell1) {i j : ℕ} (hij : i ≠ j) : |x i + x j| ≤ ‖x‖ := by
  have := lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) x {i, j}
  rw [Finset.sum_pair hij] at this
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at this
  exact (abs_add_le _ _).trans this

lemma col_le (T : ell1 →L[ℝ] ell1) (n m : ℕ) : |(T (e n)) m| ≤ ‖T‖ := by
  refine (coord_le _ _).trans ?_
  have := T.le_opNorm (e n)
  rwa [norm_e, mul_one] at this

noncomputable def F0 : (ell1 →L[ℝ] ell1) →ₗ[ℝ] (ℕ → ℝ) where
  toFun T := fun n => (T (e (n + 1))) 0
  map_add' S T := by funext n; simp
  map_smul' c T := by funext n; simp

noncomputable def D0 : (ell1 →L[ℝ] ell1) →ₗ[ℝ] (ℕ → ℝ) where
  toFun T := fun n => (T (e (n + 1))) (n + 1)
  map_add' S T := by funext n; simp
  map_smul' c T := by funext n; simp

lemma F0_le (T : ell1 →L[ℝ] ell1) (n : ℕ) : |F0 T n| ≤ ‖T‖ := col_le T _ _

lemma D0_le (T : ell1 →L[ℝ] ell1) (n : ℕ) : |D0 T n| ≤ ‖T‖ := col_le T _ _

lemma FD_le (T : ell1 →L[ℝ] ell1) (n : ℕ) : |(F0 + D0) T n| ≤ ‖T‖ := by
  refine (two_le _ (show (0 : ℕ) ≠ n + 1 by omega)).trans ?_
  have := T.le_opNorm (e (n + 1))
  rwa [norm_e, mul_one] at this

noncomputable def mkXi (F : (ell1 →L[ℝ] ell1) →ₗ[ℝ] (ℕ → ℝ))
    (hF : ∀ T n, |F T n| ≤ ‖T‖) : StrongDual ℝ (ell1 →L[ℝ] ell1) :=
  LinearMap.mkContinuous
    { toFun := fun T => ulim (F T)
      map_add' := fun S T => by rw [map_add]; exact ulim_add (hF S) (hF T)
      map_smul' := fun c T => by
        rw [map_smul]; exact ulim_smul (hF T) c }
    1 (fun T => by
      rw [one_mul]
      exact ulim_le (hF T))

lemma mkXi_apply (F : (ell1 →L[ℝ] ell1) →ₗ[ℝ] (ℕ → ℝ)) (hF : ∀ T n, |F T n| ≤ ‖T‖)
    (T : ell1 →L[ℝ] ell1) : mkXi F hF T = ulim (F T) := rfl

lemma mkXi_norm (F : (ell1 →L[ℝ] ell1) →ₗ[ℝ] (ℕ → ℝ)) (hF : ∀ T n, |F T n| ≤ ‖T‖) :
    ‖mkXi F hF‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def xi0 : StrongDual ℝ (ell1 →L[ℝ] ell1) := mkXi F0 F0_le
noncomputable def xi1 : StrongDual ℝ (ell1 →L[ℝ] ell1) := mkXi (F0 + D0) FD_le

lemma diag_tendsto_of_compact {K : Set ell1} (hK : IsCompact K) (z : ℕ → ell1)
    (hz : ∀ n, z n ∈ K) : Tendsto (fun n => (z n) (n + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, -, ht, hcov⟩ := hK.finite_cover_balls (half_pos hε)
  have hev : ∀ᶠ n in atTop, ∀ w ∈ t, |(w : ell1) (n + 1)| < ε / 2 := by
    rw [Filter.eventually_all_finite ht]
    intro w _
    have hs : Summable (fun i => (w : ell1) i) := (lp.memℓp w).summable_of_one
    have h1 := (hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
    have h2 := (Metric.tendsto_nhds.1 h1) (ε / 2) (half_pos hε)
    filter_upwards [h2] with n hn
    simpa [Real.dist_eq] using hn
  filter_upwards [hev] with n hn
  have hzn := hcov (hz n)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hzn
  obtain ⟨w, hw, hd⟩ := hzn
  have h3 : |(z n - w) (n + 1)| ≤ ‖z n - w‖ := coord_le _ _
  rw [lp.coeFn_sub, Pi.sub_apply] at h3
  rw [dist_eq_norm] at hd
  have h4 := hn w hw
  rw [Real.dist_eq, sub_zero]
  calc |(z n) (n + 1)| = |((z n) (n + 1) - w (n + 1)) + w (n + 1)| := by ring_nf
    _ ≤ |(z n) (n + 1) - w (n + 1)| + |w (n + 1)| := abs_add_le _ _
    _ < ε := by linarith

lemma D0_tendsto (T : ell1 →L[ℝ] ell1) (hT : IsCompactOperator T) :
    Tendsto (D0 T) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKn⟩ := hT
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hKn
  have hz : ∀ n, T ((r / 2) • e (n + 1)) ∈ K := by
    intro n
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_e, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h := (diag_tendsto_of_compact hK _ hz).const_mul (r / 2)⁻¹
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, D0, LinearMap.coe_mk,
    AddHom.coe_mk]
  field_simp

noncomputable def y : ell1 →L[ℝ] ell1 := (lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)).smulRight (e 0)

lemma tsum_e (n : ℕ) : ∑' i, (e n) i = 1 := by
  rw [e, lp.coeFn_single]
  simp

lemma y_apply (x : ell1) : y x = (∑' i, x i) • e 0 := rfl

lemma y_e (n : ℕ) : y (e n) = e 0 := by
  rw [y_apply, tsum_e, one_smul]

lemma y_compact : IsCompactOperator y := by
  refine ⟨(fun t : ℝ => t • e 0) '' Set.Icc (-1) 1,
    isCompact_Icc.image (by fun_prop), ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h := lp.norm_tsum_le x
  rw [Real.norm_eq_abs] at h
  exact ⟨∑' i, x i, abs_le.1 (by linarith), (y_apply x).symm⟩

lemma y_norm : ‖y‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [y_apply, norm_smul, norm_e, mul_one, one_mul]
    exact lp.norm_tsum_le x
  · have := y.le_opNorm (e 0)
    rwa [y_e, norm_e, mul_one] at this

lemma xi0_y : xi0 y = 1 := by
  rw [xi0, mkXi_apply]
  have : F0 y = fun _ => 1 := by
    funext n
    simp only [F0, LinearMap.coe_mk, AddHom.coe_mk, y_e, e_apply, if_true]
  rw [this, ulim_const]

lemma xi1_y : xi1 y = 1 := by
  rw [xi1, mkXi_apply]
  have : (F0 + D0) y = fun _ => 1 := by
    funext n
    simp only [F0, D0, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      y_e, e_apply, if_true]
    simp
  rw [this, ulim_const]

lemma norm_xi_eq (xi : StrongDual ℝ (ell1 →L[ℝ] ell1)) (h1 : ‖xi‖ ≤ 1) (hy : xi y = 1) :
    ‖xi‖ = 1 := by
  apply le_antisymm h1
  have := xi.le_opNorm y
  rw [hy, y_norm, mul_one] at this
  simpa using this

lemma xi1_eq_on_compact (T : ell1 →L[ℝ] ell1) (hT : IsCompactOperator T) :
    xi1 T = xi0 T := by
  rw [xi1, xi0, mkXi_apply, mkXi_apply, LinearMap.add_apply, ulim_add (F0_le T) (D0_le T),
    ulim_zero (D0_tendsto T hT), add_zero]

lemma xi0_id : xi0 (ContinuousLinearMap.id ℝ ell1) = 0 := by
  rw [xi0, mkXi_apply]
  have : F0 (ContinuousLinearMap.id ℝ ell1) = fun _ => 0 := by
    funext n
    simp only [F0, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.id_apply, e_apply]
    simp
  rw [this, ulim_const]

lemma xi1_id : xi1 (ContinuousLinearMap.id ℝ ell1) = 1 := by
  rw [xi1, mkXi_apply]
  have : (F0 + D0) (ContinuousLinearMap.id ℝ ell1) = fun _ => 1 := by
    funext n
    simp only [F0, D0, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      ContinuousLinearMap.id_apply, e_apply]
    simp
  rw [this, ulim_const]

lemma key {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (x0 x1 : StrongDual ℝ X) (y : X) (hy : y ∈ Y) (hyn : ‖y‖ = 1) (h0 : ‖x0‖ ≤ 1)
    (h1 : ‖x1‖ ≤ 1) (hx0y : x0 y = 1) (hx1y : x1 y = 1) (hagree : ∀ z ∈ Y, x1 z = x0 z)
    (hne : x0 ≠ x1) : ¬ IsWeakHahnBanachSmooth Y := by
  intro h
  let φ : StrongDual ℝ Y := x0.comp Y.subtypeL
  have hφy : φ ⟨y, hy⟩ = 1 := hx0y
  have hyn' : ‖(⟨y, hy⟩ : Y)‖ = 1 := hyn
  have hφn : ‖φ‖ = 1 := by
    apply le_antisymm
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h2 : ‖Y.subtypeL‖ ≤ 1 := Submodule.norm_subtypeL_le _
      nlinarith [norm_nonneg x0, norm_nonneg Y.subtypeL]
    · have := φ.le_opNorm ⟨y, hy⟩
      rw [hφy, hyn', mul_one] at this
      simpa using this
  have hn : ∀ xi : StrongDual ℝ X, ‖xi‖ ≤ 1 → xi y = 1 → ‖xi‖ = ‖φ‖ := by
    intro xi hle hxy
    rw [hφn]
    apply le_antisymm hle
    have := xi.le_opNorm y
    rw [hxy, hyn, mul_one] at this
    simpa using this
  obtain ⟨x, -, huniq⟩ := h φ ⟨⟨y, hy⟩, hyn', by rw [hφy, hφn]; simp⟩
  have e0 : x0 = x := huniq x0 ⟨fun _ => rfl, hn x0 h0 hx0y⟩
  have e1 : x1 = x := huniq x1 ⟨fun z => hagree z z.2, hn x1 h1 hx1y⟩
  exact hne (e0.trans e1.symm)

end W210P401716

open W210P401716 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401716.main) := by
  refine key OMA.S_mo_401716.compactOpsEll1 xi0 xi1 y y_compact y_norm (mkXi_norm _ _)
    (mkXi_norm _ _) xi0_y xi1_y (fun T hT => xi1_eq_on_compact T hT) ?_
  intro h
  have := congrArg (fun f => f (ContinuousLinearMap.id ℝ OMA.S_mo_401716.ell1)) h
  simp only [xi0_id, xi1_id] at this
  norm_num at this

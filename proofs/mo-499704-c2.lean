import OMAStatements.S_mo_499704_c2
import Mathlib

namespace SymSign
open MeasureTheory Set OMA.S_mo_499704_c2
open scoped ContDiff

section wedge
variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma swap (x y : V) : (ExteriorAlgebra.ι ℂ (M := V)) x * (ExteriorAlgebra.ι ℂ (M := V)) y = (-1 : ℂ) • ((ExteriorAlgebra.ι ℂ (M := V)) y * (ExteriorAlgebra.ι ℂ (M := V)) x) := by
  rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

lemma move (l : List V) (b : V) :
    (l.map (ExteriorAlgebra.ι ℂ (M := V))).prod * (ExteriorAlgebra.ι ℂ (M := V)) b = (-1 : ℂ) ^ l.length • ((ExteriorAlgebra.ι ℂ (M := V)) b * (l.map (ExteriorAlgebra.ι ℂ (M := V))).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, swap a b,
      smul_mul_assoc, smul_smul, List.length_cons, pow_succ, mul_assoc]

lemma shuffle {α : Type} (f g : α → V) (l : List α) :
    ((l.map f).map (ExteriorAlgebra.ι ℂ (M := V))).prod * ((l.map g).map (ExteriorAlgebra.ι ℂ (M := V))).prod
      = (-1 : ℂ) ^ (l.length * (l.length - 1) / 2) • (l.map fun k => (ExteriorAlgebra.ι ℂ (M := V)) (f k) * (ExteriorAlgebra.ι ℂ (M := V)) (g k)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : (l.length + 1) * (l.length + 1 - 1) / 2
        = l.length + l.length * (l.length - 1) / 2 := by
      rcases l.length with _ | n
      · rfl
      · rw [show (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + (n + 1) * 2 by
          simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_div_right _ _ two_pos, add_comm]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [he, mul_assoc, ← mul_assoc _ ((ExteriorAlgebra.ι ℂ (M := V)) (g a)), move, smul_mul_assoc, mul_assoc, ih]
    simp only [mul_smul_comm, smul_smul, List.length_map, pow_add, mul_assoc]

lemma pull {α : Type} (c : ℂ) (f : α → ExteriorAlgebra ℂ V) (l : List α) :
    (l.map fun k => c • f k).prod = c ^ l.length • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, smul_mul_smul_comm, pow_succ']

lemma pair (x y : V) : (ExteriorAlgebra.ι ℂ (M := V)) (x + Complex.I • y) * (ExteriorAlgebra.ι ℂ (M := V)) (x - Complex.I • y)
    = (-2 * Complex.I) • ((ExteriorAlgebra.ι ℂ (M := V)) x * (ExteriorAlgebra.ι ℂ (M := V)) y) := by
  have h := swap y x
  simp only [map_add, map_sub, map_smul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    ExteriorAlgebra.ι_sq_zero, h, smul_zero]
  module
end wedge

lemma wedge_eq (p : ℕ) :
    wedge ((List.finRange p).map dz ++ (List.finRange p).map dzbar) = orient p • vol p := by
  unfold wedge vol
  rw [List.map_append, List.prod_append, shuffle]
  simp only [dz, dzbar, pair]
  rw [pull, smul_smul, List.length_finRange]
  simp [orient, wedge]

/-! Cauchy-Pompeiu on `ℂ` -/

noncomputable def e (t : ℝ) : ℂ := Real.cos t + Real.sin t * Complex.I

lemma e_cont : Continuous e := by unfold e; fun_prop
lemma e_norm (t : ℝ) : ‖e t‖ = 1 := by
  unfold e; rw [Complex.ofReal_cos, Complex.ofReal_sin]; exact Complex.norm_cos_add_sin_mul_I t
lemma e_ne (t : ℝ) : e t ≠ 0 := by rw [← norm_ne_zero_iff, e_norm]; exact one_ne_zero

lemma e_der (t : ℝ) : HasDerivAt e (Complex.I * e t) t := by
  have h1 := (Real.hasDerivAt_cos t).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin t).ofReal_comp).mul_const Complex.I
  refine (h1.add h2).congr_deriv ?_
  unfold e; push_cast; linear_combination (-(Complex.sin t)) * Complex.I_sq

lemma algebra_e (L : ℂ →L[ℝ] ℂ) (t : ℝ) :
    L 1 + Complex.I * L Complex.I = e t * (L (e t) + Complex.I * L (Complex.I * e t)) := by
  have h1 : L (e t) = Real.cos t * L 1 + Real.sin t * L Complex.I := by
    have : e t = Real.cos t • (1 : ℂ) + Real.sin t • Complex.I := by simp [e]
    rw [this, map_add, map_smul, map_smul]; simp
  have h2 : L (Complex.I * e t) = -Real.sin t * L 1 + Real.cos t * L Complex.I := by
    have : Complex.I * e t = (-Real.sin t) • (1 : ℂ) + Real.cos t • Complex.I := by
      simp only [e, Complex.real_smul]; push_cast
      linear_combination (Complex.sin t) * Complex.I_sq
    rw [this, map_add, map_smul, map_smul]; simp
  have h3 : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [h1, h2]; unfold e
  generalize (Real.cos t : ℂ) = c at *
  generalize (Real.sin t : ℂ) = s at *
  linear_combination (-(L 1 + Complex.I * L Complex.I)) * h3
    + (s ^ 2 * L 1 - c * s * L Complex.I) * Complex.I_sq

lemma polar_int {F : ℝ × ℝ → ℂ} (hF : Continuous F) {R : ℝ} (h0 : ∀ r t, R ≤ r → 0 < r → F (r, t) = 0) :
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have h1 : IntegrableOn F (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, t⟩ ⟨⟨hr, ht⟩, hn⟩
  refine h0 r t ?_ hr
  by_contra hlt
  exact hn ⟨⟨le_of_lt hr, (not_le.mp hlt).le⟩, Ioo_subset_Icc_self ht⟩

lemma cp {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z : ℂ, z⁻¹ * ((fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I) / 2)
      = -Real.pi * g 0 := by
  obtain ⟨R, hR, hz⟩ := (hc.fderiv (𝕜 := ℝ)).exists_pos_le_norm
  obtain ⟨R', hR', hz'⟩ := hc.exists_pos_le_norm
  have hdc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hnorm : ∀ r t : ℝ, 0 < r → ‖(r : ℂ) * e t‖ = r := fun r t hr => by
    rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  let P1 : ℝ × ℝ → ℂ := fun p => fderiv ℝ g ((p.1 : ℂ) * e p.2) (e p.2)
  let P2 : ℝ × ℝ → ℂ := fun p => fderiv ℝ g ((p.1 : ℂ) * e p.2) (Complex.I * e p.2)
  have hec : Continuous fun p : ℝ × ℝ => e p.2 := e_cont.comp continuous_snd
  have hm : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * e p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul hec
  have c1 : Continuous P1 := (hdc.comp hm).clm_apply hec
  have c2 : Continuous P2 := (hdc.comp hm).clm_apply (continuous_const.mul hec)
  have i1 := polar_int c1 (R := R) fun r t h hr => by
    simp only [P1]; rw [hz _ (by rwa [hnorm r t hr])]; rfl
  have i2 := polar_int c2 (R := R) fun r t h hr => by
    simp only [P2]; rw [hz _ (by rwa [hnorm r t hr])]; rfl
  have hdiff := hg.differentiable (by simp)
  have j1 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, P1 p = -(2 * Real.pi) * g 0 := by
    have hr : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
        = (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.prod_restrict]; rfl
    have i1' := i1
    unfold IntegrableOn at i1'
    rw [hr] at i1' ⊢
    rw [integral_prod_symm _ i1']
    have : ∀ᵐ t ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
        ∫ r in Ioi (0 : ℝ), P1 (r, t) = - g 0 := by
      filter_upwards [i1'.prod_left_ae] with t ht
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
        (f := fun r : ℝ => g ((r : ℂ) * e t)) (f' := fun r => P1 (r, t)) (fun r _ => by
          have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * e t) (e t) r := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (e t)
          exact (hdiff _).hasFDerivAt.comp_hasDerivAt r h1) ht (by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (max R' 1)] with r hr
          have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
          exact (hz' _ (by rw [hnorm r t hr0]; exact (le_max_left _ _).trans hr)).symm)
      rw [h]; simp
    rw [integral_congr_ae this, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul]
    push_cast; ring
  have j2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, P2 p = 0 := by
    have i2' : IntegrableOn P2 (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := i2
    change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, P2 p ∂(volume.prod volume) = 0
    rw [setIntegral_prod _ i2']
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g ((r : ℂ) * e t)) ((r : ℂ) * P2 (r, t)) t := by
      intro t
      have h1 := (hdiff _).hasFDerivAt.comp_hasDerivAt t ((e_der t).const_mul (r : ℂ))
      refine h1.congr_deriv ?_
      have : (r : ℂ) * (Complex.I * e t) = r • (Complex.I * e t) := (Complex.real_smul).symm
      rw [this, map_smul, Complex.real_smul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
      (fun t _ => hd t)
      ((continuous_const.mul (c2.comp (by fun_prop : Continuous fun t : ℝ => (r, t)))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      integral_const_mul] at h
    have h2 : e Real.pi = e (-Real.pi) := by simp [e]
    rw [h2, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left hr0
  rw [← Complex.integral_comp_polarCoord_symm]
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [ht]
  have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • ((Complex.polarCoord.symm p)⁻¹ * ((fderiv ℝ g (Complex.polarCoord.symm p) 1
        + Complex.I * fderiv ℝ g (Complex.polarCoord.symm p) Complex.I) / 2))
      = (1 / 2 : ℂ) * (P1 p + Complex.I * P2 p) := by
    rintro ⟨r, t⟩ ⟨hr, -⟩
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hp : Complex.polarCoord.symm (r, t) = (r : ℂ) * e t := by
      rw [Complex.polarCoord_symm_apply]; rfl
    rw [hp, algebra_e _ t, Complex.real_smul]
    have := e_ne t
    simp only [P1, P2]
    field_simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr, integral_const_mul,
    integral_add i1 (i2.const_mul _), integral_const_mul, j1, j2]
  ring

/-! Induction on `p` -/

lemma dbar_smooth {p : ℕ} (k : Fin p) {φ : (Fin p → ℂ) → ℂ} (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dbar k φ) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := h.fderiv_right (by simp)
  unfold dbar
  exact ((h1.clm_apply contDiff_const).add
    (contDiff_const.mul (h1.clm_apply contDiff_const))).div_const _

lemma dbar_supp {p : ℕ} (k : Fin p) {φ : (Fin p → ℂ) → ℂ} (h : HasCompactSupport φ) :
    HasCompactSupport (dbar k φ) := by
  refine (h.fderiv (𝕜 := ℝ)).mono fun z hz => ?_
  contrapose! hz
  simp only [Function.mem_support, not_not] at hz ⊢
  simp [dbar, hz]

lemma fold_good {p : ℕ} {α : Type} (s : α → Fin p) (l : List α) {φ : (Fin p → ℂ) → ℂ}
    (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (l.foldr (fun k => dbar (s k)) φ) ∧
      HasCompactSupport (l.foldr (fun k => dbar (s k)) φ) := by
  induction l with
  | nil => exact ⟨h, hc⟩
  | cons a l ih => exact ⟨dbar_smooth _ ih.1, dbar_supp _ ih.2⟩

lemma cons_fderiv {n : ℕ} {g : (Fin (n + 1) → ℂ) → ℂ} (h : ContDiff ℝ ∞ g) (c : ℂ)
    (w v : Fin n → ℂ) :
    fderiv ℝ (fun w : Fin n → ℂ => g (Fin.cons c w)) w v = fderiv ℝ g (Fin.cons c w) (Fin.cons 0 v) := by
  have h1 : HasFDerivAt (fun w : Fin n → ℂ => (Fin.cons c w : Fin (n + 1) → ℂ))
      (ContinuousLinearMap.pi (Fin.cons (0 : (Fin n → ℂ) →L[ℝ] ℂ)
        fun i => ContinuousLinearMap.proj i)) w := by
    rw [hasFDerivAt_pi']
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hasFDerivAt_const c w
    · simpa using hasFDerivAt_apply j w
  have h2 := ((h.differentiable (by simp) (Fin.cons c w)).hasFDerivAt.comp w h1).fderiv
  change fderiv ℝ (g ∘ fun w : Fin n → ℂ => (Fin.cons c w : Fin (n + 1) → ℂ)) w v = _
  rw [h2]
  change fderiv ℝ g (Fin.cons c w) _ = _
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma cons_single {n : ℕ} (k : Fin n) (a : ℂ) :
    (Fin.cons 0 (Pi.single k a : Fin n → ℂ) : Fin (n + 1) → ℂ) = Pi.single k.succ a := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm]
  · simp [Pi.single_apply]

lemma fold_cons {n : ℕ} (l : List (Fin n)) {φ : (Fin (n + 1) → ℂ) → ℂ}
    (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (c : ℂ) (w : Fin n → ℂ) :
    l.foldr (fun k => dbar k.succ) φ (Fin.cons c w)
      = l.foldr dbar (fun w => φ (Fin.cons c w)) w := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    have h1 : l.foldr dbar (fun w => φ (Fin.cons c w))
        = fun w => l.foldr (fun k => dbar k.succ) φ (Fin.cons c w) := by
      ext w; exact (ih w).symm
    rw [h1]
    simp only [dbar]
    rw [cons_fderiv (fold_good _ l h hc).1, cons_fderiv (fold_good _ l h hc).1, cons_single, cons_single]

lemma inv_int (R : ℝ) : IntegrableOn (fun z : ℂ => z⁻¹) (Metric.ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
    (.of_forall fun z => ?_) measurable_inv.aestronglyMeasurable
  rw [norm_inv, one_mul, Real.rpow_neg_one]

lemma ker_int {p : ℕ} {g : (Fin p → ℂ) → ℂ} (h : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z : Fin p → ℂ => (∏ k, z k)⁻¹ * g z) := by
  obtain ⟨R, hR, hz⟩ := hc.exists_pos_le_norm
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous h
  have h1 : Integrable (fun z : Fin p → ℂ =>
      ∏ k, (Metric.ball (0 : ℂ) R).indicator (fun z => z⁻¹) (z k)) :=
    Integrable.fintype_prod (μ := fun _ => volume) fun _ =>
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (inv_int R)
  refine (h1.mul_bdd (c := C) h.aestronglyMeasurable (.of_forall hC)).congr (.of_forall fun z => ?_)
  by_cases hzR : R ≤ ‖z‖
  · simp [hz z hzR]
  · simp only
    congr 1
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ => indicator_of_mem ?_ _
    rw [mem_ball_zero_iff]
    exact (norm_le_pi_norm z k).trans_lt (not_le.mp hzR)

lemma all_int {p : ℕ} {φ : (Fin p → ℂ) → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun z : Fin p → ℂ => (∏ k, z k)⁻¹ * dbarAll p φ z) :=
  have hh := fold_good id (List.finRange p) h hc
  ker_int hh.1.continuous hh.2

lemma slice_fderiv {n : ℕ} {g : (Fin (n + 1) → ℂ) → ℂ} (h : ContDiff ℝ ∞ g) (w : Fin n → ℂ)
    (c v : ℂ) :
    fderiv ℝ (fun c : ℂ => g (Fin.cons c w)) c v = fderiv ℝ g (Fin.cons c w) (Pi.single 0 v) := by
  have h1 : HasFDerivAt (fun c : ℂ => (Fin.cons c w : Fin (n + 1) → ℂ))
      (ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.id ℝ ℂ) fun _ => 0)) c := by
    rw [hasFDerivAt_pi']
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hasFDerivAt_id c
    · simpa using hasFDerivAt_const (w j) c
  have h2 := ((h.differentiable (by simp) (Fin.cons c w)).hasFDerivAt.comp c h1).fderiv
  change fderiv ℝ (g ∘ fun c : ℂ => (Fin.cons c w : Fin (n + 1) → ℂ)) c v = _
  rw [h2]
  change fderiv ℝ g (Fin.cons c w) _ = _
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma cons_smooth₁ {n : ℕ} (w : Fin n → ℂ) :
    ContDiff ℝ ∞ (fun c : ℂ => (Fin.cons c w : Fin (n + 1) → ℂ)) := by
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_id
  · simpa using contDiff_const

lemma cons_smooth₂ {n : ℕ} (c : ℂ) :
    ContDiff ℝ ∞ (fun w : Fin n → ℂ => (Fin.cons c w : Fin (n + 1) → ℂ)) := by
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using contDiff_const
  · simpa using contDiff_apply ℝ ℂ j

lemma cons_supp₁ {n : ℕ} {g : (Fin (n + 1) → ℂ) → ℂ} (hc : HasCompactSupport g) (w : Fin n → ℂ) :
    HasCompactSupport (fun c : ℂ => g (Fin.cons c w)) :=
  hc.comp_isClosedEmbedding (Function.LeftInverse.isClosedEmbedding (f := fun z : Fin (n + 1) → ℂ => z 0)
    (fun _ => rfl) (continuous_apply 0) (cons_smooth₁ w).continuous)

lemma cons_supp₂ {n : ℕ} {g : (Fin (n + 1) → ℂ) → ℂ} (hc : HasCompactSupport g) (c : ℂ) :
    HasCompactSupport (fun w : Fin n → ℂ => g (Fin.cons c w)) :=
  hc.comp_isClosedEmbedding (Function.LeftInverse.isClosedEmbedding (f := fun (z : Fin (n + 1) → ℂ) (j : Fin n) => z j.succ)
    (fun _ => rfl) (by fun_prop) (cons_smooth₂ c).continuous)

lemma integral_all (p : ℕ) : ∀ φ : (Fin p → ℂ) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ z : Fin p → ℂ, (∏ k, z k)⁻¹ * dbarAll p φ z = (-Real.pi) ^ p * φ 0 := by
  induction p with
  | zero =>
    intro φ _ _
    rw [volume_pi, Measure.pi_of_empty _ 0, integral_dirac]
    simp [dbarAll]
  | succ n ih =>
    intro φ h hc
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (List.finRange n).foldr (fun k => dbar k.succ) φ := ⟨_, rfl⟩
    have hg := fold_good Fin.succ (List.finRange n) h hc
    rw [← hΨ] at hg
    have hall : dbarAll (n + 1) φ = dbar 0 Ψ := by
      unfold dbarAll
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map, hΨ]
    have hi := all_int h hc
    rw [hall] at hi ⊢
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm
    have hme := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm.measurableEmbedding
    have hsymm : ∀ q : ℂ × (Fin n → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm q = Fin.cons q.1 q.2 := by
      intro q
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
    have hi2 := (hmp.integrable_comp_emb hme).mpr hi
    rw [← hmp.integral_comp hme]
    simp only [Function.comp_def, hsymm] at hi2 ⊢
    rw [show (volume : Measure (ℂ × (Fin n → ℂ))) = volume.prod volume from rfl] at hi2 ⊢
    rw [integral_prod_symm _ hi2]
    have hin : ∀ w : Fin n → ℂ, ∫ c : ℂ, (∏ k, (Fin.cons c w : Fin (n + 1) → ℂ) k)⁻¹
        * dbar 0 Ψ (Fin.cons c w)
        = -Real.pi * ((∏ k, w k)⁻¹ * dbarAll n (fun w => φ (Fin.cons 0 w)) w) := by
      intro w
      have h1 := cp (hg.1.comp (cons_smooth₁ w)) (cons_supp₁ hg.2 w)
      have h2 : dbarAll n (fun w => φ (Fin.cons 0 w)) w = Ψ (Fin.cons 0 w) := by
        rw [hΨ, fold_cons _ h hc]; rfl
      rw [h2, mul_left_comm]
      change _ = _ * (_ * (Ψ ∘ fun c : ℂ => (Fin.cons c w : Fin (n + 1) → ℂ)) 0)
      rw [← h1, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun c => ?_)
      have e1 := slice_fderiv hg.1 w c
      simp only [Function.comp_def, e1, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv, dbar]
      ring
    simp only [hin]
    rw [integral_const_mul, ih (fun w => φ (Fin.cons 0 w)) (h.comp (cons_smooth₂ 0)) (cons_supp₂ hc 0)]
    have : (Fin.cons 0 (0 : Fin n → ℂ) : Fin (n + 1) → ℂ) = 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [this]; ring

lemma pairing_eq (p : ℕ) (φ : (Fin p → ℂ) → ℂ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    symbolPairing p φ = (-1) ^ (p * (p - 1) / 2) * (2 * Real.pi * Complex.I) ^ p * φ 0 := by
  unfold symbolPairing orient
  rw [integral_all p φ h hc, show (2 * Real.pi * Complex.I : ℂ) = (-2 * Complex.I) * (-Real.pi) by ring,
    mul_pow _ (-Real.pi : ℂ)]
  ring

lemma parity (p : ℕ) : Even (p * (p - 1) / 2) ↔ p % 4 = 0 ∨ p % 4 = 1 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ p = 4 * q + r :=
    ⟨p / 4, p % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [Nat.even_iff, Nat.mul_sub_one]
  have h : (4 * q + r) * (4 * q + r) = 16 * (q * q) + 8 * (q * r) + r * r := by ring
  rw [h]
  have h2 : q ≤ q * q := Nat.le_mul_self q
  generalize q * q = s at *
  interval_cases r <;> omega

lemma bump (p : ℕ) : ∃ φ : (Fin p → ℂ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 1 := by
  let b : ContDiffBump (0 : Fin p → ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun z => (b z : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, ?_⟩
  have : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  simp [this]

end SymSign

open SymSign in
theorem OMA.solution : type_of% @OMA.S_mo_499704_c2.main := by
  intro p
  refine ⟨wedge_eq p, fun φ h hc => ⟨all_int h hc, pairing_eq p φ h hc⟩, ?_⟩
  rw [← parity]
  constructor
  · intro H
    obtain ⟨φ, h, hc, h0⟩ := bump p
    have h1 := H φ h hc
    rw [pairing_eq p φ h hc, h0, mul_one, mul_one] at h1
    have h2 : (2 * Real.pi * Complex.I : ℂ) ^ p ≠ 0 := pow_ne_zero _ Complex.two_pi_I_ne_zero
    have h3 : (-1 : ℂ) ^ (p * (p - 1) / 2) = 1 := mul_right_cancel₀ h2 (by rw [h1, one_mul])
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at h3
    norm_num at h3
  · intro hev φ h hc
    rw [pairing_eq p φ h hc, hev.neg_one_pow, one_mul]

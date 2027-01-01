import OMAStatements.S_mo_201997_c2
import Mathlib

open MeasureTheory Metric Filter Topology
open OMA.S_mo_201997_c2

namespace NoGo

variable {d : ℕ}

noncomputable def v (d : ℕ) : ℝ := (volume (ball (0 : Space d) 1)).toReal

lemma v_pos : 0 < v d :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma exists_bump (hd : 0 < d) (p : Space d) (r : ℝ) (hr : 0 < r) : ∃ f : Test d,
    (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x, dist x p ≤ r → f x = 1) ∧
    (∀ x, 2 * r ≤ dist x p → f x = 0) ∧ tsupport f ⊆ closedBall p (2 * r) ∧
    HasCompactSupport f ∧ v d * r ^ d ≤ ∫ x, f x := by
  let b : ContDiffBump p := ⟨r, 2 * r, hr, by linarith⟩
  let f : Test d := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf : ∀ x, f x = b x := fun x => rfl
  have hf' : (f : Space d → ℝ) = b := funext hf
  have h1 : ∀ x, dist x p ≤ r → f x = 1 := fun x hx => by
    rw [hf]; exact b.one_of_mem_closedBall hx
  refine ⟨f, fun x => b.nonneg, fun x => b.le_one, h1, fun x hx => by
    rw [hf]; exact b.zero_of_le_dist hx, ?_, ?_, ?_⟩
  · rw [hf', b.tsupport_eq]
  · rw [hf']; exact b.hasCompactSupport
  · have h2 : ∫ x in ball p r, f x = v d * r ^ d := by
      rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => (1 : ℝ))
        (fun x hx => h1 x (mem_ball.1 hx).le)]
      haveI : Nontrivial (Space d) := by
        haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        infer_instance
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.addHaar_ball _ _ hr.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, v]
      ring
    rw [← h2]
    exact setIntegral_le_integral f.integrable (Eventually.of_forall fun x => b.nonneg)

/-- lower bound of the pairing for two bumps at distance between `δ` and `ρ` -/
lemma riesz_lower {f g : Test d} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {a δ ρ : ℝ} (ha : 0 ≤ a)
    (hδ : 0 < δ) (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → δ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ρ) :
    ρ ^ (-a) * ((∫ x, f x) * ∫ y, g y) ≤ rieszPair a f g := by
  have up : ∀ x y, f x * g y * ‖x - y‖ ^ (-a) ≤ f x * g y * δ ^ (-a) := by
    intro x y
    by_cases h0 : f x = 0
    · simp [h0]
    by_cases h1 : g y = 0
    · simp [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ (h x y h0 h1).1 (by linarith))
      (mul_nonneg (hf x) (hg y))
  have lo : ∀ x y, f x * g y * ρ ^ (-a) ≤ f x * g y * ‖x - y‖ ^ (-a) := by
    intro x y
    by_cases h0 : f x = 0
    · simp [h0]
    by_cases h1 : g y = 0
    · simp [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hδ.trans_le (h x y h0 h1).1)
      (h x y h0 h1).2 (by linarith)) (mul_nonneg (hf x) (hg y))
  have nn : ∀ x y, 0 ≤ f x * g y * ‖x - y‖ ^ (-a) := fun x y =>
    mul_nonneg (mul_nonneg (hf x) (hg y)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hm : Measurable (fun p : Space d × Space d => f p.1 * g p.2 * ‖p.1 - p.2‖ ^ (-a)) := by
    have h1 := f.continuous.measurable
    have h2 := g.continuous.measurable
    fun_prop
  have i1 : ∀ (k : ℝ) x, Integrable (fun y => f x * g y * k) := fun k x =>
    (g.integrable.const_mul (f x)).mul_const k
  have i2 : ∀ x, Integrable (fun y => f x * g y * ‖x - y‖ ^ (-a)) := fun x =>
    (i1 _ x).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (nn x y)]; exact up x y)
  have e1 : ∀ (k : ℝ) x, ∫ y, f x * g y * k = f x * ((∫ y, g y) * k) := by
    intro k x; rw [integral_mul_const, integral_const_mul]; ring
  have i3 : Integrable (fun x => ∫ y, f x * g y * ‖x - y‖ ^ (-a)) := by
    refine (f.integrable.mul_const ((∫ y, g y) * δ ^ (-a))).mono'
      (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (nn x)), ← e1]
    exact integral_mono (i2 x) (i1 _ x) (up x)
  have e2 : ρ ^ (-a) * ((∫ x, f x) * ∫ y, g y) = ∫ x, f x * ((∫ y, g y) * ρ ^ (-a)) := by
    rw [integral_mul_const]; ring
  rw [e2, rieszPair]
  refine integral_mono (f.integrable.mul_const _) i3 fun x => ?_
  simp only
  rw [← e1]
  exact integral_mono (i1 _ x) (i2 x) (lo x)

/-- integer coordinates of the grid points -/
def num {m : ℕ} (k : (Fin d → Fin m) × Bool) (i : Fin d) : ℕ :=
  2 * (k.1 i).val + if k.2 = true ∧ i.val = 0 then 1 else 0

noncomputable def pt {m : ℕ} (k : (Fin d → Fin m) × Bool) : Space d :=
  WithLp.toLp 2 fun i => (num k i : ℝ) / (2 * m)

lemma num_ne (hd : 0 < d) {m : ℕ} {k l : (Fin d → Fin m) × Bool} (h : k ≠ l) :
    ∃ i, num k i ≠ num l i := by
  by_cases h1 : k.1 = l.1
  · have h2 : k.2 ≠ l.2 := fun h2 => h (Prod.ext h1 h2)
    refine ⟨⟨0, hd⟩, ?_⟩
    unfold num
    rw [h1]
    cases hk : k.2 <;> cases hl : l.2 <;> simp_all
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    refine ⟨i, ?_⟩
    have : (k.1 i).val ≠ (l.1 i).val := fun h => hi (Fin.ext h)
    unfold num
    split_ifs <;> omega

lemma pt_sep (hd : 0 < d) {m : ℕ} (hm : 0 < m) {k l : (Fin d → Fin m) × Bool} (h : k ≠ l) :
    1 / (2 * (m : ℝ)) ≤ dist (pt k) (pt l) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨i, hi⟩ := num_ne hd h
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le (pt k - pt l) i)
  have : (pt k - pt l) i = ((num k i : ℝ) - num l i) / (2 * m) := by
    simp [pt]; ring
  rw [this, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
  have h1 : (1 : ℝ) ≤ |(num k i : ℝ) - num l i| := by
    have : (1 : ℤ) ≤ |(num k i : ℤ) - num l i| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hi))
    exact_mod_cast this
  gcongr

lemma pt_near {m : ℕ} (hm : 0 < m) (k : Fin d → Fin m) :
    dist (pt (k, false)) (pt (k, true)) ≤ 1 / (2 * (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : ∀ i : Fin d, ‖(pt (k, false) - pt (k, true)) i‖ ^ 2 =
      if i.val = 0 then (1 / (2 * (m : ℝ))) ^ 2 else 0 := by
    intro i
    have : (pt (k, false) - pt (k, true)) i = -((if i.val = 0 then (1 : ℝ) else 0) / (2 * m)) := by
      simp [pt, num]; split_ifs <;> simp <;> ring
    rw [this]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro i _ hi
      rw [if_neg (fun h => hi (Fin.ext h))]
    · simp

lemma pt_norm {m : ℕ} (hm : 0 < m) (k : (Fin d → Fin m) × Bool) : ‖pt k‖ ≤ d := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ i : Fin d, ‖pt k i‖ ^ 2 ≤ 1 := by
    intro i
    have h2 : num k i ≤ 2 * m := by
      unfold num; have := (k.1 i).isLt; split_ifs <;> omega
    have h3 : (num k i : ℝ) ≤ 2 * m := by exact_mod_cast h2
    have h4 : ‖pt k i‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by simp [pt]; positivity)]
      simp only [pt]
      rw [div_le_one (by positivity)]; exact h3
    exact pow_le_one₀ (norm_nonneg _) h4
  calc ∑ i : Fin d, ‖pt k i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
    _ = d := by simp
    _ ≤ (d : ℝ) ^ 2 := by
      have : (d : ℝ) = (d : ℕ) := rfl
      exact_mod_cast Nat.le_self_pow two_ne_zero d

lemma sq_sum_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) : ∑ i ∈ s, a i * b i ≤ (∑ i ∈ s, (a i + b i)) ^ 2 := by
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => add_nonneg (ha i hi) (hb i hi))
  refine Finset.sum_le_sum fun i hi => ?_
  nlinarith [ha i hi, hb i hi, mul_nonneg (ha i hi) (hb i hi)]

lemma nogo (hd : 0 < d) (h γ : ℝ) (hh : (d : ℝ) / 4 < h) (hγ : 0 < γ)
    [MeasurableSpace (Field d)] (μ : Measure (Field d)) [IsProbabilityMeasure μ]
    (S : Field d → Field d) (c : ℝ) (hS : SquareLike μ h γ S) (hc : BoundedBelow μ S c) : False := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨F, F0, -, F1, -, -, -, -⟩ := exists_bump hd (0 : Space d) (d + 1) (by positivity)
  let T : Field d → Test d → ℝ := fun φ f => S φ f + c * ∫ x, f x
  have hT : ∀ f, MemLp (fun φ => T φ f) 2 μ := fun f => (hS.1 f).1.add (memLp_const _)
  set E : ℝ := ∫ φ, T φ F ^ 2 ∂μ with hE
  set K : ℝ := 2 * γ ^ 2 * (v d * (1 / 10) ^ d) ^ 2 with hK
  have hK0 : 0 < K := by have := v_pos (d := d); positivity
  have key : ∀ m : ℕ, 0 < m → K * (m : ℝ) ^ (4 * h - d) ≤ E := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set r : ℝ := 1 / (10 * m) with hr
    have hr0 : 0 < r := by positivity
    have hr5 : 1 / (2 * (m : ℝ)) = 5 * r := by rw [hr]; field_simp; norm_num
    have hr10 : 1 / (m : ℝ) = 10 * r := by rw [hr]; field_simp
    have hr1 : r ≤ 1 / 10 := by
      rw [hr]; gcongr
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    choose f f0 f1 f2 f3 f4 f5 f6 using fun k : (Fin d → Fin m) × Bool => exists_bump hd (pt k) r hr0
    have hnz : ∀ k x, f k x ≠ 0 → dist x (pt k) < 2 * r := fun k x hx => by
      by_contra hcon; exact hx (f3 k x (not_lt.1 hcon))
    -- the sum of the small bumps is below the big one
    have hsum : ∀ x, 0 ≤ (F - ∑ k, f k) x := by
      intro x
      have e : (F - ∑ k, f k) x = F x - ∑ k, f k x := by
        rw [SchwartzMap.sub_apply, SchwartzMap.sum_apply]
      rw [e, sub_nonneg]
      by_cases hx : ∃ k, f k x ≠ 0
      · obtain ⟨k, hk⟩ := hx
        have h1 := hnz k x hk
        rw [Finset.sum_eq_single k]
        · refine (f1 k x).trans (le_of_eq (F1 x ?_).symm)
          have h2 := dist_triangle x (pt k) 0
          have h3 := pt_norm hm k
          rw [dist_zero_right (pt k)] at h2
          linarith
        · intro l _ hl
          by_contra hl'
          have h2 := hnz l x hl'
          have h3 := pt_sep hd hm hl
          have h4 := dist_triangle_left (pt l) (pt k) x
          rw [hr5] at h3; linarith
        · simp
      · push Not at hx
        rw [Finset.sum_eq_zero fun k _ => hx k]; exact F0 x
    have a1 := hc _ hsum
    have a2 : ∀ᵐ φ ∂μ, ∀ k, -c * ∫ x, f k x ≤ S φ (f k) := ae_all_iff.2 fun k => hc _ (f0 k)
    have hpt : ∀ᵐ φ ∂μ, ∑ k : Fin d → Fin m, T φ (f (k, false)) * T φ (f (k, true)) ≤ T φ F ^ 2 := by
      filter_upwards [a1, a2] with φ h1 h2
      have h3 : ∀ k, 0 ≤ T φ (f k) := fun k => by have := h2 k; simp only [T]; linarith
      refine (sq_sum_bound Finset.univ _ _ (fun k _ => h3 _) (fun k _ => h3 _)).trans ?_
      have h4 : ∑ k : Fin d → Fin m, (T φ (f (k, false)) + T φ (f (k, true))) = ∑ k, T φ (f k) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_bool]; ring
      have h5 : ∑ k, T φ (f k) ≤ T φ F := by
        have e1 : S φ (F - ∑ k, f k) = S φ F - ∑ k, S φ (f k) := by rw [map_sub, map_sum]
        have e2 : ∫ x, (F - ∑ k, f k) x = (∫ x, F x) - ∑ k, ∫ x, f k x := by
          rw [← integral_finset_sum _ fun k _ => (f k).integrable,
            ← integral_sub F.integrable (integrable_finset_sum _ fun k _ => (f k).integrable)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          rw [SchwartzMap.sub_apply, SchwartzMap.sum_apply]
        rw [e1, e2] at h1
        simp only [T]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      rw [h4]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => h3 k) h5 2
    have hint : ∀ k : Fin d → Fin m, Integrable (fun φ => T φ (f (k, false)) * T φ (f (k, true))) μ :=
      fun k => (hT _).integrable_mul (hT _)
    have h6 : ∑ k : Fin d → Fin m, ∫ φ, T φ (f (k, false)) * T φ (f (k, true)) ∂μ ≤ E := by
      rw [← integral_finset_sum _ fun k _ => hint k]
      exact integral_mono_ae (integrable_finset_sum _ fun k _ => hint k) (hT F).integrable_sq hpt
    have h7 : ∀ k : Fin d → Fin m, 2 * γ ^ 2 * ((1 / (m : ℝ)) ^ (-(4 * h)) * (v d * r ^ d) ^ 2) ≤
        ∫ φ, T φ (f (k, false)) * T φ (f (k, true)) ∂μ := by
      intro k
      set a := f (k, false) with ha
      set b := f (k, true) with hb
      have hab : (k, false) ≠ (k, true) := by simp
      have hsep := pt_sep hd hm hab
      have hnear := pt_near hm k
      rw [hr5] at hsep hnear
      have hdis : Disjoint (tsupport a) (tsupport b) := by
        rw [Set.disjoint_left]
        intro x hx hy
        have h1 := mem_closedBall.1 (f4 _ hx)
        have h2 := mem_closedBall.1 (f4 _ hy)
        have h3 := dist_triangle_left (pt (k, false)) (pt (k, true)) x
        linarith
      have hcov := hS.2 a b (f5 _) (f5 _) hdis
      have hI : 2 * γ ^ 2 * rieszPair (4 * h) a b ≤ ∫ φ, T φ a * T φ b ∂μ := by
        have i1 := (hS.1 a).1.integrable_mul (hS.1 b).1
        have i2 := (hS.1 a).1.integrable one_le_two
        have i3 := (hS.1 b).1.integrable one_le_two
        have e : ∫ φ, T φ a * T φ b ∂μ = (∫ φ, S φ a * S φ b ∂μ) + (c * ∫ x, a x) * (c * ∫ x, b x) := by
          have e1 : ∀ φ, T φ a * T φ b = S φ a * S φ b + (S φ a * (c * ∫ x, b x) +
              (S φ b * (c * ∫ x, a x) + (c * ∫ x, a x) * (c * ∫ x, b x))) := fun φ => by
            simp only [T]; ring
          rw [integral_congr_ae (Eventually.of_forall e1), integral_add, integral_add, integral_add,
            integral_mul_const, integral_mul_const, (hS.1 a).2, (hS.1 b).2]
          · simp
          · exact i3.mul_const _
          · exact integrable_const _
          · exact i2.mul_const _
          · exact (i3.mul_const _).add (integrable_const _)
          · exact i1
          · exact (i2.mul_const _).add ((i3.mul_const _).add (integrable_const _))
        rw [e, hcov]
        have h1 : 0 ≤ ∫ x, a x := integral_nonneg (f0 _)
        have h2 : 0 ≤ ∫ x, b x := integral_nonneg (f0 _)
        have : (c * ∫ x, a x) * (c * ∫ x, b x) = c ^ 2 * ((∫ x, a x) * ∫ x, b x) := by ring
        rw [this]
        have : 0 ≤ c ^ 2 * ((∫ x, a x) * ∫ x, b x) := by positivity
        linarith
      refine le_trans ?_ hI
      have hR := riesz_lower (f := a) (g := b) (f0 _) (f0 _) (a := 4 * h) (δ := r) (ρ := 1 / (m : ℝ))
        (by linarith) hr0 (by
          intro x y hx hy
          have h1 := hnz _ x hx
          have h2 := hnz _ y hy
          rw [← dist_eq_norm, hr10]
          have h3 := dist_triangle4 (pt (k, false)) x y (pt (k, true))
          have h4 := dist_triangle4 x (pt (k, false)) (pt (k, true)) y
          rw [dist_comm (pt (k, false)) x] at h3
          rw [dist_comm (pt (k, true)) y] at h4
          constructor <;> linarith)
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hR) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sq]
      have := v_pos (d := d)
      exact mul_le_mul (f6 _) (f6 _) (by positivity) (integral_nonneg (f0 _))
    have h8 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h7 k).trans h6
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h8
    refine le_trans (le_of_eq ?_) h8
    have e1 : (1 / (m : ℝ)) ^ (-(4 * h)) = (m : ℝ) ^ (4 * h) := by
      rw [one_div, Real.inv_rpow hm'.le, Real.rpow_neg hm'.le, inv_inv]
    have e2 : r ^ d = (1 / 10) ^ d * ((m : ℝ) ^ d)⁻¹ := by
      rw [hr, show 1 / (10 * (m : ℝ)) = 1 / 10 * (m : ℝ)⁻¹ by field_simp, mul_pow, inv_pow]
    rw [e1, e2, Real.rpow_sub hm', Real.rpow_natCast, hK]
    push_cast
    have : (m : ℝ) ^ d ≠ 0 := by positivity
    field_simp
  have hlim : Tendsto (fun m : ℕ => K * (m : ℝ) ^ (4 * h - d)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hK0
  obtain ⟨m, hm1, hm2⟩ := ((hlim.eventually_gt_atTop E).and (eventually_gt_atTop 0)).exists
  exact absurd (key m hm2) (not_le.2 hm1)

end NoGo

theorem OMA.solution : type_of% @OMA.S_mo_201997_c2.main := by
  intro d hd h γ hh hγ _ _ μ _
  rintro ⟨S, c, hS, hc⟩
  exact NoGo.nogo hd h γ hh hγ μ S c hS hc

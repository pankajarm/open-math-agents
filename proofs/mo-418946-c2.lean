import OMAStatements.S_mo_418946_c2
import Mathlib

namespace P418946
open MeasureTheory ProbabilityTheory Set OMA.S_mo_418946_c2
open scoped ENNReal

noncomputable def g (s : ℝ) : ℝ := s / (1 + s)

lemma fg {s : ℝ} (hs : 0 ≤ s) : f (g s) = s := by
  unfold f g; have : 1 + s ≠ 0 := by positivity
  field_simp; ring

lemma g_le_iff {s t : ℝ} (hs : 0 ≤ s) (ht : t < 1) : g s ≤ t ↔ s ≤ f t := by
  unfold f g
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

lemma lt_g_iff {s t : ℝ} (hs : 0 ≤ s) (ht : t < 1) : t < g s ↔ f t < s := by
  rw [← not_le, ← not_le, g_le_iff hs ht]

lemma g_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ g s := by unfold g; positivity

lemma g_lt {s : ℝ} (hs : 0 ≤ s) : g s < 1 := by
  unfold g; rw [div_lt_one (by linarith)]; linarith

lemma f_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ f t := by
  unfold f; exact div_nonneg ht.1 (by linarith [ht.2])

lemma gf {t : ℝ} (ht : t < 1) : g (f t) = t := by
  unfold f g; have : 1 - t ≠ 0 := by linarith
  have h2 : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp; ring
  rw [h2]; field_simp

lemma f_der {t : ℝ} (ht : t < 1) : HasDerivAt f (((1 - t) ^ 2)⁻¹) t := by
  have h0 : 1 - t ≠ 0 := by linarith
  have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1) h0
  exact h.congr_deriv (by simp only [id_eq]; field_simp; ring)

lemma g_der {s : ℝ} (hs : 0 < s) : HasDerivAt g (((1 + s) ^ 2)⁻¹) s := by
  have h0 : 1 + s ≠ 0 := by positivity
  have h := (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) h0
  exact h.congr_deriv (by simp only [id_eq]; field_simp; ring)

lemma f_image {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : f '' Ioc 0 t = Ioc 0 (f t) := by
  ext r
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    have hs : s < 1 := lt_of_le_of_lt h2 ht.2
    refine ⟨div_pos h1 (by linarith), ?_⟩
    rw [← g_le_iff (f_nonneg ⟨h1.le, hs⟩) ht.2, gf hs]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨g r, ⟨?_, (g_le_iff h1.le ht.2).2 h2⟩, fg h1.le⟩
    unfold g; positivity

lemma g_image : g '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs : 0 < s := hs
    exact ⟨by unfold g; positivity, g_lt hs.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨f t, div_pos h1 (by linarith), gf h2⟩

lemma part1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → MeasurableSpace Ω)
    (W H : ℝ → Ω → ℝ) (Y : Ω → ℝ) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : IsItoIntegral P F W (fun _ => 1) H (f t) Y) :
    IsItoIntegral P (fun s => F (f s)) (fun s => W (f s)) (fun s => ((1 - s) ^ 2)⁻¹)
      (fun s => H (f s)) t Y := by
  intro ε hε
  obtain ⟨n, a, b, ξ, h1, h2, h3⟩ := h ε hε
  have ha : ∀ i, f (g (a i)) = a i := fun i => fg (h1 i).1
  have hb : ∀ i, f (g (b i)) = b i := fun i => fg ((h1 i).1.trans (h1 i).2.1)
  refine ⟨n, fun i => g (a i), fun i => g (b i), ξ, fun i => ?_, ?_, ?_⟩
  · obtain ⟨q1, q2, q3, q4, q5⟩ := h1 i
    refine ⟨g_nonneg q1, ?_, (g_le_iff (q1.trans q2) ht.2).2 q3, ?_, q5⟩
    · rw [g_le_iff q1 (g_lt (q1.trans q2)), hb i]; exact q2
    · show Measurable[F (f (g (a i)))] (ξ i)
      rw [ha i]; exact q4
  · refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) h2
    rw [← f_image ht, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      (fun s hs => (f_der (lt_of_le_of_lt hs.2 ht.2)).hasDerivWithinAt)
      (fun x hx y hy hxy => by
        rw [← gf (lt_of_le_of_lt hx.2 ht.2), hxy, gf (lt_of_le_of_lt hy.2 ht.2)])]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht.2
    have e : ∀ i, (Ioc (g (a i)) (g (b i))).indicator (1 : ℝ → ℝ) s =
        (Ioc (a i) (b i)).indicator 1 (f s) := by
      intro i
      have hm : s ∈ Ioc (g (a i)) (g (b i)) ↔ f s ∈ Ioc (a i) (b i) := by
        have e1 := g_le_iff (f_nonneg ⟨hs.1.le, hs1⟩) (g_lt (h1 i).1)
        have e2 := g_le_iff (f_nonneg ⟨hs.1.le, hs1⟩) (g_lt ((h1 i).1.trans (h1 i).2.1))
        rw [gf hs1, ha i] at e1
        rw [gf hs1, hb i] at e2
        rw [mem_Ioc, mem_Ioc, ← not_le, ← not_le, e1, e2]
      by_cases hc : f s ∈ Ioc (a i) (b i)
      · rw [indicator_of_mem hc, indicator_of_mem (hm.2 hc)]; rfl
      · rw [indicator_of_notMem hc, indicator_of_notMem (fun h => hc (hm.1 h))]
    simp only [e, ENNReal.ofReal_one, one_mul]
    rw [abs_of_nonneg (by positivity)]
  · simpa only [ha, hb] using h3

lemma lint (φ : ℝ → ℝ≥0∞) : ∫⁻ t in Ioo (0 : ℝ) 1, φ t =
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (((1 + s) ^ 2)⁻¹) * φ (g s) := by
  rw [← g_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun s hs => (g_der hs).hasDerivWithinAt)
    (fun x hx y hy hxy => by
      rw [← fg (le_of_lt hx), hxy, fg (le_of_lt hy)])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [abs_of_nonneg (by positivity)]

lemma g_meas : Measurable g := by unfold g; fun_prop

lemma qmp : Measure.QuasiMeasurePreserving g (volume.restrict (Ioi (0 : ℝ)))
    (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨g_meas, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply g_meas hN]
  have h1 : ∫⁻ t in Ioo (0 : ℝ) 1, N.indicator 1 t = 0 := by
    rw [lintegral_indicator_one hN]; exact h0
  rw [lint, lintegral_eq_zero_iff (by
    have : Measurable (N.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hN
    exact (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (((1 + s) ^ 2)⁻¹)).mul
      (this.comp g_meas))] at h1
  have h2 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ∉ g ⁻¹' N := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with s hs hs0 hN
    have hs0 : 0 < s := hs0
    simp only [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero, not_le] at hs
    rcases hs with h | h
    · have : 0 < ((1 + s) ^ 2)⁻¹ := by positivity
      linarith
    · rw [indicator_of_mem (show g s ∈ N from hN)] at h; simp at h
  have h3 := ae_iff.1 h2
  simp only [not_not] at h3
  exact h3

noncomputable abbrev m1 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
noncomputable abbrev m2 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

lemma nrm (h : ℝ → ℝ) : eLpNorm (fun s => h (g s) * (1 + s)⁻¹) 2 m2 = eLpNorm h 2 m1 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), lint]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
  congr 1
  rw [Real.enorm_eq_ofReal (by positivity), ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
    ← ENNReal.ofReal_pow (by positivity), inv_pow]

lemma mem (h : Lp ℝ 2 m1) : MemLp (fun s => h (g s) * (1 + s)⁻¹) 2 m2 := by
  refine ⟨((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving qmp).mul
    (by fun_prop : Measurable fun s : ℝ => (1 + s)⁻¹).aestronglyMeasurable, ?_⟩
  rw [nrm]; exact Lp.eLpNorm_lt_top h

noncomputable def T : Lp ℝ 2 m1 →ₗᵢ[ℝ] Lp ℝ 2 m2 where
  toFun h := (mem h).toLp _
  map_add' h k := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [qmp.ae_eq_comp (Lp.coeFn_add h k)] with s hs
    simp only [Function.comp_apply, Pi.add_apply] at hs ⊢
    rw [hs]; ring
  map_smul' c h := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [qmp.ae_eq_comp (Lp.coeFn_smul c h)] with s hs
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [hs]; ring
  norm_map' h := by
    show ‖(mem h).toLp _‖ = _
    rw [Lp.norm_toLp, nrm, Lp.norm_def]

lemma T_ae (h : Lp ℝ 2 m1) (φ : ℝ → ℝ) (hh : h =ᵐ[m1] φ) :
    T h =ᵐ[m2] fun s => φ (g s) * (1 + s)⁻¹ := by
  filter_upwards [(mem h).coeFn_toLp, qmp.ae_eq_comp hh] with s h1 h2
  simp only [Function.comp_apply] at h2
  rw [← h2]; exact h1

end P418946

open P418946 MeasureTheory ProbabilityTheory Set OMA.S_mo_418946_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_418946_c2.main := by
  intro Ω _ P _
  refine ⟨fun F W X h t ht => part1 P F W _ _ t ht (h (f t) (f_nonneg ht)), ?_⟩
  intro W hW
  refine ⟨W.comp T, fun h => ?_, ?_⟩
  · have := hW (T h)
    rwa [T.nnnorm_map] at this
  · intro t ht h k hk
    show W (T h) = W k
    congr 1
    refine Lp.ext ?_
    have hm : ∀ s : ℝ, 0 < s → (g s ∈ Ioc 0 t ↔ s ∈ Ioc 0 (f t)) := fun s hs => by
      have : 0 < g s := by unfold g; positivity
      simp only [mem_Ioc, this, hs, true_and, g_le_iff hs.le ht.2]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [T_ae h _ h1, h2, ae_restrict_mem measurableSet_Ioi] with s e1 e2 hs
      rw [e1, e2]
      by_cases hc : s ∈ Ioc 0 (f t)
      · rw [indicator_of_mem hc, indicator_of_mem ((hm s hs).2 hc)]; simp
      · rw [indicator_of_notMem hc, indicator_of_notMem (fun h => hc ((hm s hs).1 h)), zero_mul]
    · filter_upwards [T_ae h _ h1, h2, ae_restrict_mem measurableSet_Ioi] with s e1 e2 hs
      rw [e1, e2]
      have hs : 0 < s := hs
      by_cases hc : s ∈ Ioc 0 (f t)
      · rw [indicator_of_mem hc, indicator_of_mem ((hm s hs).2 hc)]
        have h3 : 1 - g s = (1 + s)⁻¹ := by unfold g; field_simp; ring
        rw [h3, inv_inv, mul_inv_cancel₀ (by positivity)]; rfl
      · rw [indicator_of_notMem hc, indicator_of_notMem (fun h => hc ((hm s hs).1 h)), zero_mul]

import OMAStatements.S_mo_109096_c2
import Mathlib

namespace P109096
open MeasureTheory OMA.S_mo_109096_c2

lemma sq_eq : square = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹' (Set.Icc 0 1) := by
  ext x; simp [square, Pi.le_def, forall_and]

lemma sq_closed : IsClosed square := by
  rw [sq_eq]; exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

lemma sq_vol : volume square = 1 := by
  rw [sq_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

lemma sq_dist {x y : Plane} (hx : x ∈ square) (hy : y ∈ square) : dist x y ≤ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h (i) : dist (x i) (y i) ^ 2 ≤ 1 := by
    have := hx i; have := hy i
    simp only [Set.mem_Icc] at *
    rw [Real.dist_eq, sq_abs]; nlinarith
  rw [Real.sqrt_le_left (by norm_num)]
  have := h 0; have := h 1; linarith

lemma sq_bdd : Bornology.IsBounded square :=
  Metric.isBounded_iff.2 ⟨2, fun _ hx _ hy => sq_dist hx hy⟩

lemma sq_compact : IsCompact square := Metric.isCompact_of_isClosed_isBounded sq_closed sq_bdd

lemma int_inf (P : Finset Plane) : IntegrableOn (fun x => Metric.infDist x (P : Set Plane)) square :=
  (Metric.continuous_infDist_pt _).continuousOn.integrableOn_compact sq_compact

/-- Lower bound from a subset where the distance is large. -/
lemma lower (P : Finset Plane) (A : Set Plane) (hA : MeasurableSet A) (hAs : A ⊆ square) (r : ℝ)
    (h : ∀ x ∈ A, r ≤ Metric.infDist x (P : Set Plane)) : r * volume.real A ≤ Davg P := by
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top (by rw [sq_vol]; simp) (measure_mono hAs)
  calc r * volume.real A = ∫ _ in A, r := by simp [mul_comm]
    _ ≤ ∫ x in A, Metric.infDist x (P : Set Plane) :=
        setIntegral_mono_on (integrableOn_const hfin) ((int_inf P).mono_set hAs) hA h
    _ ≤ Davg P := setIntegral_mono_set (int_inf P)
        (Filter.Eventually.of_forall fun _ => Metric.infDist_nonneg) hAs.eventuallyLE

lemma count (P : Finset Plane) (hP : P.Nonempty) : 1 / (2 * √(2 * Real.pi * P.card)) ≤ Davg P := by
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hpi := Real.pi_pos
  set s := √(2 * Real.pi * P.card) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * Real.pi * P.card := Real.sq_sqrt (by positivity)
  set r := 1 / s with hr
  have hr0 : 0 < r := by positivity
  let U : Set Plane := ⋃ p ∈ P, Metric.ball p r
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball
  have hball (p : Plane) : volume.real (Metric.ball p r) = Real.pi * r ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal hr0.le, mul_comm, hpi.le]
  have hU : volume.real U ≤ 1 / 2 := by
    calc volume.real U ≤ ∑ p ∈ P, volume.real (Metric.ball p r) := measureReal_biUnion_finset_le _ _
      _ = P.card * (Real.pi * r ^ 2) := by simp [hball]
      _ = 1 / 2 := by rw [hr, div_pow, hs2]; field_simp
  have hUfin : volume U ≠ ⊤ := by
    refine ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun p _ => measure_ball_lt_top)).ne
  have hsq : volume.real square = 1 := by simp [Measure.real, sq_vol]
  have hd : 1 / 2 ≤ volume.real (square \ U) := by
    have := le_measureReal_diff (μ := volume) (s₁ := square) (s₂ := U) hUfin
    linarith
  have := lower P (square \ U) (sq_closed.measurableSet.diff hUm) Set.diff_subset r (by
    intro x hx
    refine (Metric.le_infDist (by exact_mod_cast hP)).2 fun p hp => ?_
    by_contra hlt
    exact hx.2 (Set.mem_biUnion (Finset.mem_coe.1 hp) (Metric.mem_ball.2 (not_le.1 hlt))))
  calc 1 / (2 * s) = r * (1 / 2) := by rw [hr]; field_simp
    _ ≤ r * volume.real (square \ U) := by gcongr
    _ ≤ _ := this

lemma dense_bd (P : Finset Plane) (hP : P.Nonempty) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (x : Plane)
    (hx : x ∈ square) (hfar : ∀ p ∈ P, ε ≤ dist x p) : ε ^ 3 / 32 ≤ Davg P := by
  have ht : ε / 4 ≠ 0 := by positivity
  let A : Set Plane := AffineMap.homothety x (ε / 4) '' square
  have hAc : IsCompact A := sq_compact.image (AffineMap.homothety_continuous x (ε / 4))
  have hval : volume.real A = (ε / 4) ^ 2 := by
    rw [Measure.real, Measure.addHaar_image_homothety, sq_vol]
    simp [abs_of_pos h0, ENNReal.toReal_ofReal (by positivity : 0 ≤ (ε/4)^2)]
  have := lower P A hAc.measurableSet (by
    rintro _ ⟨y, hy, rfl⟩ i
    have h2 := hx i; have h3 := hy i
    simp only [Set.mem_Icc] at h2 h3
    have e : (AffineMap.homothety x (ε / 4) y) i = ε / 4 * (y i - x i) + x i := by
      simp [AffineMap.homothety_apply]
    rw [e]
    constructor <;> nlinarith) (ε / 2) (by
    rintro _ ⟨y, hy, rfl⟩
    refine (Metric.le_infDist (by exact_mod_cast hP)).2 fun p hp => ?_
    have h4 := hfar p hp
    have h5 : dist (AffineMap.homothety x (ε / 4) y) x = ε / 4 * dist x y := by
      rw [dist_homothety_center, Real.norm_of_nonneg (by positivity)]
    have h6 := sq_dist hx hy
    have h7 := dist_triangle_left x p (AffineMap.homothety x (ε / 4) y)
    rw [h5] at h7
    nlinarith)
  rw [hval] at this
  calc _ = ε / 2 * (ε / 4) ^ 2 := by ring
    _ ≤ _ := this

lemma upper (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : Finset Plane, Q.Nonempty ∧ (Q : Set Plane) ⊆ square ∧ Davg Q ≤ δ := by
  obtain ⟨t, hts, htf, hc⟩ := sq_compact.finite_cover_balls hδ
  have h0 : (0 : Plane) ∈ square := fun i => by simp
  have hne : t.Nonempty := by
    obtain ⟨p, hp, -⟩ := Set.mem_iUnion₂.1 (hc h0)
    exact ⟨p, hp⟩
  refine ⟨htf.toFinset, by simpa using hne, by simpa using hts, ?_⟩
  have hsq : volume.real square = 1 := by simp [Measure.real, sq_vol]
  calc Davg htf.toFinset ≤ ∫ _ in square, δ := by
        refine setIntegral_mono_on (int_inf _) (integrableOn_const (by rw [sq_vol]; simp))
          sq_closed.measurableSet fun x hx => ?_
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (hc hx)
        exact (Metric.infDist_le_dist_of_mem (by simpa using hp)).trans (Metric.mem_ball.1 hxp).le
    _ = δ := by simp [hsq]

lemma len_nonneg (E : Finset (Sym2 Plane)) : 0 ≤ totalLength E := by
  refine Finset.sum_nonneg fun e _ => ?_
  induction e with | _ p q => simp

theorem final : type_of% @OMA.S_mo_109096_c2.main := by
  refine ⟨count, fun T _ ε hε => ?_⟩
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  set δ := η ^ 3 / 128 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Q, hQ, hQs, hQD⟩ := upper δ hδ0
  have hL := len_nonneg (T Q)
  refine ⟨δ / (totalLength (T Q) + 1), by positivity, fun φ h0 h1 P ⟨hP, hPs, hopt⟩ => ?_⟩
  have h2 := hopt Q hQ hQs
  have h3 : φ * (totalLength (T Q) + 1) < δ := (lt_div_iff₀ (by positivity)).1 h1
  have h4 := mul_nonneg h0.le (len_nonneg (T P))
  have hD : Davg P < 2 * δ := by unfold cost at h2; nlinarith
  refine ⟨?_, fun x hx => ?_⟩
  · have h5 := count P hP
    have hn : (1 : ℝ) ≤ P.card := by exact_mod_cast hP.card_pos
    by_contra hlt
    rw [not_le, lt_div_iff₀ hε] at hlt
    have hnη : (P.card : ℝ) * η < 1 := lt_of_le_of_lt (by gcongr) hlt
    have hs : √(2 * Real.pi * P.card) ≤ 8 * P.card := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.pi_le_four]
    have hs0 : 0 < √(2 * Real.pi * P.card) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
    have h6 : 1 / (2 * (8 * (P.card : ℝ))) ≤ Davg P := le_trans (by gcongr) h5
    have h7 : η / 16 ≤ 1 / (2 * (8 * (P.card : ℝ))) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have h8 : η ^ 3 ≤ η := by
      calc η ^ 3 ≤ η ^ 1 := pow_le_pow_of_le_one hη0.le hη1 (by norm_num)
        _ = η := pow_one _
    linarith
  · by_contra hcon
    push_neg at hcon
    have := dense_bd P hP η hη0 hη1 x hx fun p hp => hηε.trans (hcon p hp)
    have h9 : 0 < η ^ 3 := by positivity
    linarith
end P109096

theorem OMA.solution : type_of% @OMA.S_mo_109096_c2.main := P109096.final

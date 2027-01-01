import OMAStatements.S_mo_358940_c2
import Mathlib

namespace PlanarRadius

open MeasureTheory OMA.S_mo_358940_c2
open scoped ENNReal

/-! ### Steiner symmetrization in `ℝ × ℝ` -/

/-- All distances between points of `A` are at most `D`. -/
private def Bdd (A : Set (ℝ × ℝ)) (D : ℝ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2

private noncomputable def len (A : Set (ℝ × ℝ)) (x : ℝ) : ℝ≥0∞ := volume (Prod.mk x ⁻¹' A)

/-- Every vertical slice is replaced by the centred open interval of the same length. -/
private def steiner (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p | ENNReal.ofReal (2 * |p.2|) < len A p.1}

private lemma two_slices {S T : Set ℝ} {h : ℝ} (hS : S.Nonempty) (hT : T.Nonempty)
    (H : ∀ a ∈ S, ∀ b ∈ T, |a - b| ≤ h) : volume S + volume T ≤ ENNReal.ofReal (2 * h) := by
  obtain ⟨a₀, ha₀⟩ := hS
  obtain ⟨b₀, hb₀⟩ := hT
  have Sa : BddAbove S := ⟨b₀ + h, fun a ha => by linarith [(abs_le.mp (H a ha b₀ hb₀)).2]⟩
  have Sb : BddBelow S := ⟨b₀ - h, fun a ha => by linarith [(abs_le.mp (H a ha b₀ hb₀)).1]⟩
  have Ta : BddAbove T := ⟨a₀ + h, fun b hb => by linarith [(abs_le.mp (H a₀ ha₀ b hb)).1]⟩
  have Tb : BddBelow T := ⟨a₀ - h, fun b hb => by linarith [(abs_le.mp (H a₀ ha₀ b hb)).2]⟩
  have h1 : sSup S ≤ sInf T + h := csSup_le ⟨a₀, ha₀⟩ fun a ha => by
    have : a - h ≤ sInf T := le_csInf ⟨b₀, hb₀⟩ fun b hb => by
      linarith [(abs_le.mp (H a ha b hb)).2]
    linarith
  have h2 : sSup T ≤ sInf S + h := csSup_le ⟨b₀, hb₀⟩ fun b hb => by
    have : b - h ≤ sInf S := le_csInf ⟨a₀, ha₀⟩ fun a ha => by
      linarith [(abs_le.mp (H a ha b hb)).1]
    linarith
  have vS : volume S ≤ ENNReal.ofReal (sSup S - sInf S) := by
    rw [← Real.volume_Icc]
    exact measure_mono fun a ha => ⟨csInf_le Sb ha, le_csSup Sa ha⟩
  have vT : volume T ≤ ENNReal.ofReal (sSup T - sInf T) := by
    rw [← Real.volume_Icc]
    exact measure_mono fun b hb => ⟨csInf_le Tb hb, le_csSup Ta hb⟩
  refine (add_le_add vS vT).trans ?_
  rw [← ENNReal.ofReal_add
    (sub_nonneg.mpr ((csInf_le Sb ha₀).trans (le_csSup Sa ha₀)))
    (sub_nonneg.mpr ((csInf_le Tb hb₀).trans (le_csSup Ta hb₀)))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma slice_bound {A : Set (ℝ × ℝ)} {D : ℝ} (hA : Bdd A D) {x x' : ℝ}
    (hx : 0 < len A x) (hx' : 0 < len A x') :
    (x - x') ^ 2 ≤ D ^ 2 ∧
      len A x + len A x' ≤ ENNReal.ofReal (2 * √(D ^ 2 - (x - x') ^ 2)) := by
  have hS := nonempty_of_measure_ne_zero hx.ne'
  have hT := nonempty_of_measure_ne_zero hx'.ne'
  obtain ⟨a₀, ha₀⟩ := hS
  obtain ⟨b₀, hb₀⟩ := hT
  refine ⟨?_, two_slices ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ fun a ha b hb => Real.abs_le_sqrt ?_⟩
  · have := hA _ ha₀ _ hb₀
    simp only at this
    nlinarith [sq_nonneg (a₀ - b₀)]
  · have := hA _ ha _ hb
    simp only at this
    linarith

private lemma len_lt_top {A : Set (ℝ × ℝ)} {D : ℝ} (hA : Bdd A D) (x : ℝ) : len A x < ∞ := by
  rcases eq_zero_or_pos (len A x) with h | h
  · rw [h]; exact ENNReal.zero_lt_top
  · exact (le_self_add.trans (slice_bound hA h h).2).trans_lt ENNReal.ofReal_lt_top

private lemma steiner_bdd {A : Set (ℝ × ℝ)} {D : ℝ} (hA : Bdd A D) : Bdd (steiner A) D := by
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
  have hp' : ENNReal.ofReal (2 * |y|) < len A x := hp
  have hq' : ENNReal.ofReal (2 * |y'|) < len A x' := hq
  obtain ⟨h1, h2⟩ := slice_bound hA (bot_le.trans_lt hp') (bot_le.trans_lt hq')
  have h3 := (add_le_add hp'.le hq'.le).trans h2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : |y - y'| ≤ √(D ^ 2 - (x - x') ^ 2) := (abs_sub _ _).trans (by linarith)
  have h5 := Real.sq_sqrt (sub_nonneg.mpr h1)
  have h6 : (y - y') ^ 2 ≤ D ^ 2 - (x - x') ^ 2 := by
    rw [← h5, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  simp only
  linarith

private lemma steiner_meas {A : Set (ℝ × ℝ)} (hm : MeasurableSet A) :
    MeasurableSet (steiner A) :=
  measurableSet_lt (by fun_prop) ((measurable_measure_prodMk_left hm).comp measurable_fst)

private lemma steiner_vol {A : Set (ℝ × ℝ)} {D : ℝ} (hm : MeasurableSet A) (hA : Bdd A D) :
    volume (steiner A) = volume A := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (steiner_meas hm), Measure.prod_apply hm]
  refine lintegral_congr fun x => ?_
  change _ = len A x
  have ht := (len_lt_top hA x).ne
  have : Prod.mk x ⁻¹' steiner A = Set.Ioo (-((len A x).toReal / 2)) ((len A x).toReal / 2) := by
    ext y
    change ENNReal.ofReal (2 * |y|) < len A x ↔ _
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht, Set.mem_Ioo, ← abs_lt]
    constructor <;> intro h <;> linarith
  rw [this, Real.volume_Ioo, show (len A x).toReal / 2 - -((len A x).toReal / 2)
    = (len A x).toReal by ring, ENNReal.ofReal_toReal ht]

private lemma swap_bdd {A : Set (ℝ × ℝ)} {D : ℝ} (hA : Bdd A D) : Bdd (Prod.swap ⁻¹' A) D :=
  fun p hp q hq => by
    have := hA _ hp _ hq
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    linarith

/-- The planar isodiametric inequality. -/
private lemma isodiametric {A : Set (ℝ × ℝ)} {D : ℝ} (hm : MeasurableSet A) (hA : Bdd A D) :
    volume A ≤ volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (D / 2) ^ 2} := by
  set A₁ := Prod.swap ⁻¹' steiner A with hA₁
  have m₁ : MeasurableSet A₁ := measurable_swap (steiner_meas hm)
  have b₁ : Bdd A₁ D := swap_bdd (steiner_bdd hA)
  have v₁ : volume A₁ = volume A := by
    rw [← steiner_vol hm hA]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage (steiner_meas hm).nullMeasurableSet
  have sym : ∀ x, len A₁ (-x) = len A₁ x := fun x => by
    unfold len
    congr 1
    ext y
    change ENNReal.ofReal (2 * |-x|) < len A y ↔ ENNReal.ofReal (2 * |x|) < len A y
    rw [abs_neg]
  rw [← v₁, ← steiner_vol m₁ b₁]
  refine measure_mono fun p hp => ?_
  have hn : (-p.1, -p.2) ∈ steiner A₁ := by
    change ENNReal.ofReal (2 * |-p.2|) < len A₁ (-p.1)
    rw [abs_neg, sym]; exact hp
  have := steiner_bdd b₁ p hp _ hn
  simp only at this
  change p.1 ^ 2 + p.2 ^ 2 ≤ (D / 2) ^ 2
  linarith

/-! ### Transport to the Euclidean plane -/

private noncomputable def e : E 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e_apply (x : E 2) : e x = (x 0, x 1) := rfl

private lemma e_pres : MeasurePreserving e :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

private lemma dist_sq (x y : E 2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma area_le {A : Set (E 2)} (hA : MeasurableSet A) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) : (volume A).toReal ≤ (D / 2) ^ 2 * Real.pi := by
  have h1 : volume A = volume (e.symm ⁻¹' A) := by
    rw [← e_pres.measure_preimage_equiv, ← Set.preimage_comp]; simp
  have h2 := isodiametric (e.symm.measurable hA) (D := D) (by
    intro p hp q hq
    have := pow_le_pow_left₀ dist_nonneg (h _ hp _ hq) 2
    rw [dist_sq] at this
    have ep := e_apply (e.symm p)
    have eq := e_apply (e.symm q)
    rw [MeasurableEquiv.apply_symm_apply] at ep eq
    rw [ep, eq]
    exact this)
  have h3 : e ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (D / 2) ^ 2} = Metric.closedBall 0 (D / 2) := by
    ext x
    rw [Metric.mem_closedBall, ← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero,
      dist_sq]
    simp [e_apply]
  rw [← h1, ← e_pres.measure_preimage_equiv {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (D / 2) ^ 2}, h3,
    EuclideanSpace.volume_closedBall_fin_two] at h2
  refine (ENNReal.toReal_mono (by finiteness) h2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-! ### Sections -/

/-- The quarter turn. -/
private noncomputable def J (u : E 2) : E 2 := !₂[-u 1, u 0]

private lemma norm_J (u : E 2) : ‖J u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [J, Fin.sum_univ_two, add_comm]

private lemma line_isom (u : E 2) (hu : ‖u‖ = 1) (t : ℝ) :
    Isometry fun s : ℝ => t • u + s • J u := by
  refine Isometry.of_dist_eq fun s s' => ?_
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, norm_J, hu, mul_one, Real.dist_eq,
    Real.norm_eq_abs]

private lemma line_param (u : E 2) (hu : ‖u‖ = 1) (t : ℝ) {x : E 2} (hx : inner ℝ u x = t) :
    x = t • u + (inner ℝ (J u) x : ℝ) • J u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq u
    rw [hu, Fin.sum_univ_two] at this
    linarith
  rw [← hx]
  ext i
  fin_cases i
  · simp [J, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (-x 0) * h1
  · simp [J, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (-x 1) * h1

private lemma section_le {A : Set (E 2)} {D : ℝ} (h : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (u : E 2) (hu : ‖u‖ = 1) (t : ℝ) :
    μH[1] (A ∩ {x | inner ℝ u x = t}) ≤ ENNReal.ofReal D := by
  have hi := line_isom u hu t
  set γ := fun s : ℝ => t • u + s • J u
  have hsub : A ∩ {x | inner ℝ u x = t} ⊆ γ '' (γ ⁻¹' A) := fun x hx => by
    have := line_param u hu t hx.2
    exact ⟨inner ℝ (J u) x, by change γ _ ∈ A; rw [← show x = γ _ from this]; exact hx.1, this.symm⟩
  refine (measure_mono hsub).trans ?_
  rw [hi.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun s hs s' hs' => ?_)
  rw [edist_dist, ← hi.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h _ hs _ hs')

private lemma exists_normal {v : E 2} (hv : v ≠ 0) :
    ∃ u : E 2, ‖u‖ = 1 ∧ inner ℝ u v = (0 : ℝ) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • J v, by rw [norm_smul, norm_J, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
  have : inner ℝ (J v) v = (0 : ℝ) := by
    simp [J, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [real_inner_smul_left, this, mul_zero]

/-- A compact convex set has a section at least as long as its diameter. -/
private lemma long_section {A : Set (E 2)} (hne : A.Nonempty) (hc : IsCompact A)
    (hconv : Convex ℝ A) : ∃ D : ℝ, 0 ≤ D ∧ (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) ∧
      ∃ u t, ‖u‖ = 1 ∧ D ≤ sec A u t := by
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmax⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (continuous_dist.continuousOn)
  have hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dist p q := fun x hx y hy =>
    isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
  refine ⟨dist p q, dist_nonneg, hD, ?_⟩
  rcases eq_or_ne p q with h | h
  · exact ⟨EuclideanSpace.single 0 1, 0, by simp, by
      rw [h, dist_self]; exact ENNReal.toReal_nonneg⟩
  · obtain ⟨u, hu1, horth⟩ := exists_normal (sub_ne_zero.mpr h.symm)
    refine ⟨u, inner ℝ u p, hu1, ?_⟩
    have hseg : segment ℝ p q ⊆ A ∩ {x | inner ℝ u x = inner ℝ u p} := fun x hx => by
      refine ⟨hconv.segment_subset hp hq hx, ?_⟩
      rw [segment_eq_image'] at hx
      obtain ⟨θ, -, rfl⟩ := hx
      change inner ℝ u (p + θ • (q - p)) = inner ℝ u p
      rw [inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
    have := measure_mono (μ := μH[1]) hseg
    rw [hausdorffMeasure_segment, edist_dist] at this
    exact (ENNReal.ofReal_le_iff_le_toReal
      ((section_le hD u hu1 _).trans_lt ENNReal.ofReal_lt_top).ne).mp this

private lemma er_two (v : ℝ) : er 2 v = √(v / Real.pi) := by
  rw [er, EuclideanSpace.volume_ball_fin_two, Real.sqrt_eq_rpow]
  simp [Real.pi_pos.le]

private lemma er_one (v : ℝ) : er 1 v = v / 2 := by
  have : volume (Metric.ball (0 : E 1) 1) = 2 := by
    rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
    simp
  rw [er, this]
  simp

end PlanarRadius

open PlanarRadius in
theorem OMA.solution : type_of% @OMA.S_mo_358940_c2.main := by
  intro A hne hc hconv
  obtain ⟨D, hD0, hD, u₀, t₀, hu₀, hs₀⟩ := long_section hne hc hconv
  refine ⟨⟨u₀, t₀, hu₀, fun u' t' hu' => le_trans ?_ hs₀⟩, fun u t h => ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal hD0 (section_le hD u' hu' t')
  · have h1 := area_le hc.measurableSet hD0 hD
    have h2 := hs₀.trans (h.2 u₀ t₀ hu₀)
    rw [er_two, er_one]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

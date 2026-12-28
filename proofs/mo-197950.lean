import OMAStatements.S_mo_197950
import Mathlib

/-!
mo-197950: the closure of a bounded Lipschitz domain is homeomorphic to the space of a finite
simplicial complex.  Everything in this file is fully proved (no placeholders).  Route (details in
mo-197950.plan.txt):
1. chart calculus (`chartFun`, two-sided cone estimate) and a continuous transversal direction
   field with a uniform two-sided cone property (`exists_direction_field`);
2. a compact union of cells of a finite hyperplane arrangement is homeomorphic to the space of a
   finite simplicial complex (`exists_complex_of_saturated`, order complex of the cells), hence
   it suffices to remove finitely many "bites" covering the frontier (`main_of_bite_family`);
3. one bite (an open truncated polyhedral cone at a frontier point) can be removed up to
   homeomorphism by a vertical shear (`bite_step`); the Euclidean estimates for a finite family
   of bites are in the last section (`top_gen`, `inn_gen`, `cone_incl`, `pair_false`,
   `bite_step_k`), and `main_all` assembles the theorem.
-/

namespace MO197950

open Set OMA.S_mo_197950

/-- ambient space `ℝ^(n+1)` -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- projection to the first `n` coordinates (the argument of `g` in the statement) -/
noncomputable def proj' (n : ℕ) (v : E n) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => v (Fin.castSucc i))

lemma proj'_apply {n : ℕ} (v : E n) (i : Fin n) : proj' n v i = v (Fin.castSucc i) := rfl

lemma proj'_add {n : ℕ} (a b : E n) : proj' n (a + b) = proj' n a + proj' n b := by
  ext i
  simp [proj'_apply]

lemma norm_proj'_le {n : ℕ} (v : E n) : ‖proj' n v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  have h : ∀ i, ‖proj' n v i‖ = ‖v (Fin.castSucc i)‖ := fun i => by rw [proj'_apply]
  simp only [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- the outward chart direction `ν = e⁻¹(e_last)` -/
noncomputable def nu {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) : E n :=
  e.symm (EuclideanSpace.single (Fin.last n) (1 : ℝ))

/-- The chart function: `y ∈ Ω ↔ chartFun e g x y < 0` inside the chart neighbourhood. -/
noncomputable def chartFun {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : E n) : ℝ :=
  e (y - x) (Fin.last n) - g (proj' n (e (y - x)))

lemma chart_iff {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x y : E n) :
    (e (y - x) (Fin.last n) <
        g ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => e (y - x) (Fin.castSucc i))))
      ↔ chartFun e g x y < 0 := by
  unfold chartFun proj'
  exact sub_neg.symm

/-- Key two-sided cone estimate: moving by `t` along `ν` changes the chart function by exactly
`t`, and an extra displacement `w` costs at most `(L+1)‖w‖`. -/
lemma chartFun_cone {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (x y w : E n) (t : ℝ) :
    |chartFun e g x (y + t • nu e + w) - chartFun e g x y - t| ≤ (L + 1) * ‖w‖ := by
  have h1 : e (y + t • nu e + w - x)
      = e (y - x) + t • EuclideanSpace.single (Fin.last n) (1 : ℝ) + e w := by
    have h0 : y + t • nu e + w - x = (y - x) + t • nu e + w := by abel
    rw [h0, map_add, map_add, map_smul]
    unfold nu
    rw [LinearIsometryEquiv.apply_symm_apply]
  unfold chartFun
  rw [h1]
  have h2 : (e (y - x) + t • EuclideanSpace.single (Fin.last n) (1 : ℝ) + e w) (Fin.last n)
      = e (y - x) (Fin.last n) + t + e w (Fin.last n) := by
    simp
  have h3 : proj' n (e (y - x) + t • EuclideanSpace.single (Fin.last n) (1 : ℝ) + e w)
      = proj' n (e (y - x)) + proj' n (e w) := by
    ext i
    simp [proj'_apply, Fin.castSucc_ne_last]
  rw [h2, h3]
  have h4 : |e w (Fin.last n)| ≤ ‖w‖ := by
    have h := PiLp.norm_apply_le (e w) (Fin.last n)
    rwa [Real.norm_eq_abs, LinearIsometryEquiv.norm_map] at h
  have h5 : |g (proj' n (e (y - x)) + proj' n (e w)) - g (proj' n (e (y - x)))| ≤ L * ‖w‖ := by
    have h := hg.dist_le_mul (proj' n (e (y - x)) + proj' n (e w)) (proj' n (e (y - x)))
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h
    calc |g (proj' n (e (y - x)) + proj' n (e w)) - g (proj' n (e (y - x)))|
        ≤ L * ‖proj' n (e w)‖ := h
      _ ≤ L * ‖w‖ := by
        apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
        calc ‖proj' n (e w)‖ ≤ ‖e w‖ := norm_proj'_le _
          _ = ‖w‖ := LinearIsometryEquiv.norm_map e w
  rw [abs_le] at h4 h5 ⊢
  constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2]

/-- The chart function is `(L+1)`-Lipschitz. -/
lemma chartFun_dist_le {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : NNReal} (hg : LipschitzWith L g) (x a b : E n) :
    |chartFun e g x a - chartFun e g x b| ≤ (L + 1) * ‖a - b‖ := by
  have h := chartFun_cone e hg x b (a - b) 0
  have h0 : b + (0 : ℝ) • nu e + (a - b) = a := by
    rw [zero_smul, add_zero]; abel
  rw [h0, sub_zero] at h
  exact h

lemma chartFun_continuous {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : NNReal} (hg : LipschitzWith L g) (x : E n) : Continuous (chartFun e g x) := by
  have hL : LipschitzWith (L + 1) (chartFun e g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, dist_eq_norm]
    have h := chartFun_dist_le e hg x a b
    simpa using h
  exact hL.continuous

/-- Moving exactly along `ν` changes the chart function by exactly the parameter. -/
lemma chartFun_add_smul_nu {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : NNReal} (hg : LipschitzWith L g) (x y : E n) (t : ℝ) :
    chartFun e g x (y + t • nu e) = chartFun e g x y + t := by
  have h := chartFun_cone e hg x y 0 t
  rw [add_zero, norm_zero, mul_zero] at h
  have h' := abs_nonpos_iff.mp h
  linarith

section chart

variable {n : ℕ} {Ω U : Set (E n)} {e : E n ≃ₗᵢ[ℝ] E n} {g : EuclideanSpace ℝ (Fin n) → ℝ}
  {L : NNReal} {x : E n}

/-- In a chart, points of `closure Ω` have chart function `≤ 0`. -/
lemma chartFun_nonpos_of_mem_closure (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y : E n} (hy : y ∈ U)
    (hyc : y ∈ closure Ω) : chartFun e g x y ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  have hV : IsOpen (U ∩ {z | 0 < chartFun e g x z}) :=
    hU.inter (isOpen_lt continuous_const (chartFun_continuous e hg x))
  obtain ⟨z, ⟨hzU, hz⟩, hzΩ⟩ := mem_closure_iff.mp hyc _ hV ⟨hy, hpos⟩
  have := (h z hzU).mp hzΩ
  exact lt_irrefl _ (lt_trans hz this)

/-- In a chart, a point with positive chart function is outside `closure Ω`. -/
lemma not_mem_closure_of_chartFun_pos (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y : E n} (hy : y ∈ U)
    (hpos : 0 < chartFun e g x y) : y ∉ closure Ω := fun hyc =>
  absurd (chartFun_nonpos_of_mem_closure hg hU h hy hyc) (not_le.mpr hpos)

/-- Inward cone: from a point of `closure Ω` in the chart, moving `s` against `ν` plus any
displacement `w` with `(L+1)‖w‖ < s` lands in `Ω` (as long as we stay in the chart). -/
lemma inward_cone (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y w : E n} {s : ℝ} (hy : y ∈ U)
    (hyc : y ∈ closure Ω) (hw : (L + 1) * ‖w‖ < s) (hy' : y + (-s) • nu e + w ∈ U) :
    y + (-s) • nu e + w ∈ Ω := by
  rw [h _ hy']
  have h1 := chartFun_nonpos_of_mem_closure hg hU h hy hyc
  have h2 := chartFun_cone e hg x y w (-s)
  rw [abs_le] at h2
  linarith [h2.1, h2.2]

/-- Outward cone: from a point of the chart outside `Ω`, moving `s` along `ν` plus any
displacement `w` with `(L+1)‖w‖ < s` lands outside `closure Ω`. -/
lemma outward_cone (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y w : E n} {s : ℝ} (hy : y ∈ U)
    (hyΩ : y ∉ Ω) (hw : (L + 1) * ‖w‖ < s) (hy' : y + s • nu e + w ∈ U) :
    y + s • nu e + w ∉ closure Ω := by
  apply not_mem_closure_of_chartFun_pos hg hU h hy'
  have h1 : 0 ≤ chartFun e g x y := by
    by_contra hneg
    exact hyΩ ((h y hy).mpr (not_le.mp hneg))
  have h2 := chartFun_cone e hg x y w s
  rw [abs_le] at h2
  linarith [h2.1, h2.2]

/-- In a chart, the frontier of `Ω` is exactly the zero set of the chart function, i.e. the
graph of `g`. -/
lemma mem_frontier_iff_chartFun_eq_zero (hΩ : IsOpen Ω) (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y : E n} (hy : y ∈ U) :
    y ∈ frontier Ω ↔ chartFun e g x y = 0 := by
  rw [hΩ.frontier_eq]
  constructor
  · rintro ⟨hc, hnot⟩
    have h1 := chartFun_nonpos_of_mem_closure hg hU h hy hc
    have h2 : ¬ chartFun e g x y < 0 := fun hlt => hnot ((h y hy).mpr hlt)
    linarith [not_lt.mp h2]
  · intro h0
    refine ⟨?_, fun hyΩ => ?_⟩
    · -- `y - s ν ∈ Ω` for small `s > 0`, and these points converge to `y`
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hy
      have hν : ‖nu e‖ = 1 := by
        unfold nu
        rw [LinearIsometryEquiv.norm_map]
        simp
      set s : ℝ := min (ε / 2) (δ / 2) with hs
      have hs0 : 0 < s := lt_min (by linarith) (by linarith)
      have hsε : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hsδ : s < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hd : dist (y + (-s) • nu e) y = s := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos hs0]
      refine ⟨y + (-s) • nu e, ?_, ?_⟩
      · have hmem : y + (-s) • nu e ∈ U := hball (by rw [Metric.mem_ball, hd]; exact hsδ)
        rw [h _ hmem, chartFun_add_smul_nu e hg, h0]
        linarith
      · rw [dist_comm, hd]; exact hsε
    · have := (h y hy).mp hyΩ
      linarith

/-- In a chart, `chartFun ≤ 0` characterises `closure Ω`. -/
lemma mem_closure_iff_chartFun_nonpos (hΩ : IsOpen Ω) (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y : E n} (hy : y ∈ U) :
    y ∈ closure Ω ↔ chartFun e g x y ≤ 0 := by
  constructor
  · exact chartFun_nonpos_of_mem_closure hg hU h hy
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure ((h y hy).mpr hlt)
    · exact frontier_subset_closure
        ((mem_frontier_iff_chartFun_eq_zero hΩ hg hU h hy).mpr heq)

/-- Non-strict inward cone, with conclusion in `closure Ω`. -/
lemma inward_cone_closure (hΩ : IsOpen Ω) (hg : LipschitzWith L g) (hU : IsOpen U)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y w : E n} {s : ℝ} (hy : y ∈ U)
    (hyc : y ∈ closure Ω) (hw : (L + 1) * ‖w‖ ≤ s) (hy' : y + (-s) • nu e + w ∈ U) :
    y + (-s) • nu e + w ∈ closure Ω := by
  rw [mem_closure_iff_chartFun_nonpos hΩ hg hU h hy']
  have h1 := chartFun_nonpos_of_mem_closure hg hU h hy hyc
  have h2 := chartFun_cone e hg x y w (-s)
  rw [abs_le] at h2
  linarith [h2.1, h2.2]

end chart

/-- The closure of a bounded set of `ℝ^(n+1)` is compact; so is its frontier. -/
lemma isCompact_closure_of_bounded {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω) :
    IsCompact (closure Ω) := hb.isCompact_closure

lemma isCompact_frontier_of_bounded {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Repackaging of the definition: every frontier point has a chart in `chartFun` form, with
`chartFun = 0` at the base point. -/
lemma exists_chart {n : ℕ} {Ω : Set (E n)} (hΩ : IsLipschitzDomain Ω) {x : E n}
    (hx : x ∈ frontier Ω) :
    ∃ (e : E n ≃ₗᵢ[ℝ] E n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (L : NNReal) (U : Set (E n)),
      LipschitzWith L g ∧ IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) ∧
        chartFun e g x x = 0 := by
  obtain ⟨hopen, -, hch⟩ := hΩ
  obtain ⟨e, g, L, U, hg, hU, hxU, hiff⟩ := hch x hx
  have h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0) := fun y hy =>
    (hiff y hy).trans (chart_iff e g x y)
  exact ⟨e, g, L, U, hg, hU, hxU, h,
    (mem_frontier_iff_chartFun_eq_zero hopen hg hU h hxU).mp hx⟩

/-- For a Lipschitz domain `interior (closure Ω) ⊆ Ω` (no slits): next to a frontier point there
are points outside `closure Ω`, along the chart direction. -/
lemma interior_closure_subset {n : ℕ} {Ω : Set (E n)} (hΩ : IsLipschitzDomain Ω) :
    interior (closure Ω) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have hyc : y ∈ closure Ω := interior_subset hy
  have hfr : y ∈ frontier Ω := by
    rw [hΩ.1.frontier_eq]; exact ⟨hyc, hyΩ⟩
  obtain ⟨e, g, L, U, hg, hU, hyU, h, h0⟩ := exists_chart hΩ hfr
  have hopen : IsOpen (U ∩ interior (closure Ω)) := hU.inter isOpen_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y ⟨hyU, hy⟩
  have hν : ‖nu e‖ = 1 := by
    unfold nu
    rw [LinearIsometryEquiv.norm_map]
    simp
  have hmem : y + (ε / 2) • nu e ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hin := hball hmem
  have hpos : 0 < chartFun e g y (y + (ε / 2) • nu e) := by
    rw [chartFun_add_smul_nu e hg, h0]; linarith
  exact not_mem_closure_of_chartFun_pos hg hU h hin.1 hpos (interior_subset hin.2)

/-- Finitely many charts with one Lipschitz constant, centred at frontier points, such that the
balls `B(c, ρ c)` cover the frontier and the chart description holds on `B(c, 3 ρ c)`.
(First half of step (I.1) of the plan.) -/
lemma exists_finite_charts {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω)
    (hΩ : IsLipschitzDomain Ω) :
    ∃ (t : Finset (E n)) (ρ : E n → ℝ) (e : E n → (E n ≃ₗᵢ[ℝ] E n))
      (g : E n → EuclideanSpace ℝ (Fin n) → ℝ) (L : NNReal),
      (∀ c ∈ t, c ∈ frontier Ω) ∧ (∀ c ∈ t, 0 < ρ c) ∧ (∀ c ∈ t, LipschitzWith L (g c)) ∧
      frontier Ω ⊆ ⋃ c ∈ t, Metric.ball c (ρ c) ∧
      ∀ c ∈ t, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0) := by
  classical
  have hch : ∀ x : E n, ∃ (e : E n ≃ₗᵢ[ℝ] E n) (g : EuclideanSpace ℝ (Fin n) → ℝ) (L : NNReal)
      (ρ : ℝ), x ∈ frontier Ω → (LipschitzWith L g ∧ 0 < ρ ∧
        ∀ y ∈ Metric.ball x (3 * ρ), (y ∈ Ω ↔ chartFun e g x y < 0)) := by
    intro x
    by_cases hx : x ∈ frontier Ω
    · obtain ⟨e, g, L, U, hg, hU, hxU, h, -⟩ := exists_chart hΩ hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      refine ⟨e, g, L, ε / 3, fun _ => ⟨hg, by positivity, fun y hy => h y (hball ?_)⟩⟩
      have h3 : 3 * (ε / 3) = ε := by ring
      rwa [h3] at hy
    · exact ⟨LinearIsometryEquiv.refl ℝ (E n), fun _ => 0, 0, 1, fun h => absurd h hx⟩
  choose e g L ρ hdata using hch
  have hcompact := isCompact_frontier_of_bounded hb
  obtain ⟨t, htsub, hcover⟩ := hcompact.elim_nhds_subcover (fun x => Metric.ball x (ρ x))
    (fun x hx => Metric.ball_mem_nhds x (hdata x hx).2.1)
  refine ⟨t, ρ, e, g, t.sup L, htsub, fun c hc => (hdata c (htsub c hc)).2.1, fun c hc => ?_,
    hcover, fun c hc => (hdata c (htsub c hc)).2.2⟩
  exact (hdata c (htsub c hc)).1.weaken (Finset.le_sup hc)

lemma norm_nu {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) : ‖nu e‖ = 1 := by
  unfold nu
  rw [LinearIsometryEquiv.norm_map]
  simp

/-- Several chart steps in a row (the convex-combination argument behind the transversal field):
starting in `closure Ω` and moving by `∑ c ∈ s, (-(a c) • ν_c + w c)` with `(L+1)‖w c‖ ≤ a c`
stays in `closure Ω`, provided the whole path stays inside the chart balls. -/
lemma multi_inward {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω) {ρ : E n → ℝ}
    {e : E n → (E n ≃ₗᵢ[ℝ] E n)} {g : E n → EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (s : Finset (E n))
    (hL : ∀ c ∈ s, LipschitzWith L (g c))
    (hchart : ∀ c ∈ s, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0))
    (a : E n → ℝ) (w : E n → E n) (hw : ∀ c ∈ s, (L + 1) * ‖w c‖ ≤ a c) :
    ∀ y : E n, y ∈ closure Ω →
      (∀ c ∈ s, dist y c + ∑ c' ∈ s, (a c' + ‖w c'‖) < 3 * ρ c) →
      y + ∑ c ∈ s, ((-(a c)) • nu (e c) + w c) ∈ closure Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy _
    simpa using hy
  | insert c0 s' hc0 ih =>
    intro y hy hball
    have hnonneg : ∀ c ∈ insert c0 s', 0 ≤ a c + ‖w c‖ := by
      intro c hc
      have h1 := hw c hc
      have h2 : 0 ≤ (L + 1 : ℝ) * ‖w c‖ := by positivity
      have h3 := norm_nonneg (w c)
      linarith
    have hsum_nonneg : 0 ≤ ∑ c' ∈ s', (a c' + ‖w c'‖) :=
      Finset.sum_nonneg (fun c hc => hnonneg c (Finset.mem_insert_of_mem hc))
    have hc0mem : c0 ∈ insert c0 s' := Finset.mem_insert_self c0 s'
    have hsum : ∑ c' ∈ insert c0 s', (a c' + ‖w c'‖)
        = (a c0 + ‖w c0‖) + ∑ c' ∈ s', (a c' + ‖w c'‖) := Finset.sum_insert hc0
    have ha0 : 0 ≤ a c0 := by
      have h1 := hw c0 hc0mem
      have h2 : 0 ≤ (L + 1 : ℝ) * ‖w c0‖ := by positivity
      linarith
    have hstep : ‖(-(a c0)) • nu (e c0) + w c0‖ ≤ a c0 + ‖w c0‖ := by
      calc ‖(-(a c0)) • nu (e c0) + w c0‖
          ≤ ‖(-(a c0)) • nu (e c0)‖ + ‖w c0‖ := norm_add_le _ _
        _ = a c0 + ‖w c0‖ := by
          rw [norm_smul, norm_nu, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha0]
    have hdist : ∀ c, dist (y + ((-(a c0)) • nu (e c0) + w c0)) c
        ≤ dist y c + (a c0 + ‖w c0‖) := by
      intro c
      calc dist (y + ((-(a c0)) • nu (e c0) + w c0)) c
          ≤ dist (y + ((-(a c0)) • nu (e c0) + w c0)) y + dist y c := dist_triangle _ _ _
        _ = ‖(-(a c0)) • nu (e c0) + w c0‖ + dist y c := by
          rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ dist y c + (a c0 + ‖w c0‖) := by linarith
    have hyU : y ∈ Metric.ball c0 (3 * ρ c0) := by
      rw [Metric.mem_ball]
      have h1 := hball c0 hc0mem
      have h0 := hnonneg c0 hc0mem
      linarith
    have hy1U : y + (-(a c0)) • nu (e c0) + w c0 ∈ Metric.ball c0 (3 * ρ c0) := by
      rw [Metric.mem_ball, add_assoc]
      have h1 := hball c0 hc0mem
      have h2 := hdist c0
      linarith
    have hy1 : y + (-(a c0)) • nu (e c0) + w c0 ∈ closure Ω :=
      inward_cone_closure hΩ (hL c0 hc0mem) Metric.isOpen_ball (hchart c0 hc0mem) hyU hy
        (hw c0 hc0mem) hy1U
    have hrest := ih (fun c hc => hL c (Finset.mem_insert_of_mem hc))
      (fun c hc => hchart c (Finset.mem_insert_of_mem hc))
      (fun c hc => hw c (Finset.mem_insert_of_mem hc))
      (y + (-(a c0)) • nu (e c0) + w c0) hy1 (fun c hc => by
        have h1 := hball c (Finset.mem_insert_of_mem hc)
        have h2 := hdist c
        rw [add_assoc]
        linarith)
    have heq : y + ∑ c ∈ insert c0 s', ((-(a c)) • nu (e c) + w c)
        = (y + (-(a c0)) • nu (e c0) + w c0) + ∑ c ∈ s', ((-(a c)) • nu (e c) + w c) := by
      rw [Finset.sum_insert hc0]; abel
    rw [heq]
    exact hrest

/-- weight of the chart centred at `c` at the point `q` -/
noncomputable def wt {n : ℕ} (ρ : E n → ℝ) (q c : E n) : ℝ := max 0 (2 * ρ c - dist q c)

/-- the transversal field of a finite chart family: `X(q) = ∑ c, wt q c • ν_c` -/
noncomputable def field {n : ℕ} (t : Finset (E n)) (ρ : E n → ℝ) (e : E n → (E n ≃ₗᵢ[ℝ] E n))
    (q : E n) : E n := ∑ c ∈ t, wt ρ q c • nu (e c)

/-- Uniform inward cone property of the field (step (I.1) of the plan, closure version):
with `σ(q) = ∑ c, wt q c`, moving from `y ∈ closure Ω` by `-τ X(q) + τ σ(q) u`, `(L+1)‖u‖ ≤ 1`,
stays in `closure Ω` as long as `dist y q + 2 τ σ(q) ≤ r ≤ min ρ`. -/
lemma field_inward {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω) {ρ : E n → ℝ}
    {e : E n → (E n ≃ₗᵢ[ℝ] E n)} {g : E n → EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (t : Finset (E n))
    (hL : ∀ c ∈ t, LipschitzWith L (g c))
    (hchart : ∀ c ∈ t, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0))
    {r : ℝ} (hr : ∀ c ∈ t, r ≤ ρ c) (q y u : E n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hu : (L + 1) * ‖u‖ ≤ 1) (hy : y ∈ closure Ω)
    (hsmall : dist y q + 2 * τ * ∑ c ∈ t, wt ρ q c ≤ r) :
    y + ((-τ) • field t ρ e q + (∑ c ∈ t, wt ρ q c) • (τ • u)) ∈ closure Ω := by
  classical
  have hωnn : ∀ c, 0 ≤ wt ρ q c := fun c => le_max_left _ _
  set s := t.filter (fun c => 0 < wt ρ q c) with hs
  have hsub : s ⊆ t := Finset.filter_subset _ _
  have hzero : ∀ c ∈ t, c ∉ s → wt ρ q c = 0 := by
    intro c hc hcs
    by_contra hne
    exact hcs (Finset.mem_filter.mpr ⟨hc, lt_of_le_of_ne (hωnn c) (Ne.symm hne)⟩)
  have hsumσ : ∑ c ∈ s, wt ρ q c = ∑ c ∈ t, wt ρ q c :=
    Finset.sum_subset hsub (fun c hc hcs => hzero c hc hcs)
  have hu1 : ‖u‖ ≤ 1 := by
    nlinarith [mul_nonneg L.coe_nonneg (norm_nonneg u), norm_nonneg u]
  have hnorm : ∀ c, ‖(τ * wt ρ q c) • u‖ = τ * wt ρ q c * ‖u‖ := fun c => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτ (hωnn c))]
  have hsumle : ∑ c' ∈ s, (τ * wt ρ q c' + ‖(τ * wt ρ q c') • u‖)
      ≤ 2 * τ * ∑ c ∈ t, wt ρ q c := by
    calc ∑ c' ∈ s, (τ * wt ρ q c' + ‖(τ * wt ρ q c') • u‖)
        ≤ ∑ c' ∈ s, 2 * τ * wt ρ q c' := Finset.sum_le_sum (fun c' _ => by
          rw [hnorm]
          nlinarith [mul_nonneg (mul_nonneg hτ (hωnn c')) (sub_nonneg.mpr hu1)])
      _ = 2 * τ * ∑ c' ∈ s, wt ρ q c' := by rw [Finset.mul_sum]
      _ = 2 * τ * ∑ c ∈ t, wt ρ q c := by rw [hsumσ]
  have hmain := multi_inward hΩ s (fun c hc => hL c (hsub hc)) (fun c hc => hchart c (hsub hc))
    (fun c => τ * wt ρ q c) (fun c => (τ * wt ρ q c) • u)
    (fun c _ => by
      show (↑L + 1) * ‖(τ * wt ρ q c) • u‖ ≤ τ * wt ρ q c
      rw [hnorm]
      nlinarith [mul_nonneg (mul_nonneg hτ (hωnn c)) (sub_nonneg.mpr hu)])
    y hy
    (fun c hc => by
      show dist y c + ∑ c' ∈ s, (τ * wt ρ q c' + ‖(τ * wt ρ q c') • u‖) < 3 * ρ c
      have hpos : 0 < wt ρ q c := (Finset.mem_filter.mp hc).2
      have hlt : 0 < 2 * ρ c - dist q c := by
        rcases lt_max_iff.mp hpos with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have htri := dist_triangle y q c
      have hrc := hr c (hsub hc)
      linarith)
  have hsum1 : ∑ c ∈ s, ((-(τ * wt ρ q c)) • nu (e c) + (τ * wt ρ q c) • u)
      = ∑ c ∈ t, ((-(τ * wt ρ q c)) • nu (e c) + (τ * wt ρ q c) • u) := by
    apply Finset.sum_subset hsub
    intro c hc hcs
    rw [hzero c hc hcs]; simp
  have hvec : ∑ c ∈ s, ((-(τ * wt ρ q c)) • nu (e c) + (τ * wt ρ q c) • u)
      = (-τ) • field t ρ e q + (∑ c ∈ t, wt ρ q c) • (τ • u) := by
    rw [hsum1]
    unfold field
    rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    module
  rw [← hvec]
  exact hmain

/-- Non-strict outward cone, with conclusion outside `Ω`. -/
lemma outward_cone_compl {n : ℕ} {Ω U : Set (E n)} {e : E n ≃ₗᵢ[ℝ] E n}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal} {x : E n} (hg : LipschitzWith L g)
    (h : ∀ y ∈ U, (y ∈ Ω ↔ chartFun e g x y < 0)) {y w : E n} {s : ℝ} (hy : y ∈ U)
    (hyΩ : y ∉ Ω) (hw : (L + 1) * ‖w‖ ≤ s) (hy' : y + s • nu e + w ∈ U) :
    y + s • nu e + w ∉ Ω := by
  rw [h _ hy', not_lt]
  have h1 : 0 ≤ chartFun e g x y := by
    by_contra hneg
    exact hyΩ ((h y hy).mpr (not_le.mp hneg))
  have h2 := chartFun_cone e hg x y w s
  rw [abs_le] at h2
  linarith [h2.1, h2.2]

/-- Outward companion of `multi_inward`: starting outside `Ω` and moving by
`∑ c ∈ s, (a c • ν_c + w c)` with `(L+1)‖w c‖ ≤ a c` stays outside `Ω`. -/
lemma multi_outward {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ}
    {e : E n → (E n ≃ₗᵢ[ℝ] E n)} {g : E n → EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (s : Finset (E n))
    (hL : ∀ c ∈ s, LipschitzWith L (g c))
    (hchart : ∀ c ∈ s, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0))
    (a : E n → ℝ) (w : E n → E n) (hw : ∀ c ∈ s, (L + 1) * ‖w c‖ ≤ a c) :
    ∀ y : E n, y ∉ Ω →
      (∀ c ∈ s, dist y c + ∑ c' ∈ s, (a c' + ‖w c'‖) < 3 * ρ c) →
      y + ∑ c ∈ s, ((a c) • nu (e c) + w c) ∉ Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy _
    simpa using hy
  | insert c0 s' hc0 ih =>
    intro y hy hball
    have hnonneg : ∀ c ∈ insert c0 s', 0 ≤ a c + ‖w c‖ := by
      intro c hc
      have h1 := hw c hc
      have h2 : 0 ≤ (L + 1 : ℝ) * ‖w c‖ := by positivity
      have h3 := norm_nonneg (w c)
      linarith
    have hsum_nonneg : 0 ≤ ∑ c' ∈ s', (a c' + ‖w c'‖) :=
      Finset.sum_nonneg (fun c hc => hnonneg c (Finset.mem_insert_of_mem hc))
    have hc0mem : c0 ∈ insert c0 s' := Finset.mem_insert_self c0 s'
    have hsum : ∑ c' ∈ insert c0 s', (a c' + ‖w c'‖)
        = (a c0 + ‖w c0‖) + ∑ c' ∈ s', (a c' + ‖w c'‖) := Finset.sum_insert hc0
    have ha0 : 0 ≤ a c0 := by
      have h1 := hw c0 hc0mem
      have h2 : 0 ≤ (L + 1 : ℝ) * ‖w c0‖ := by positivity
      linarith
    have hstep : ‖(a c0) • nu (e c0) + w c0‖ ≤ a c0 + ‖w c0‖ := by
      calc ‖(a c0) • nu (e c0) + w c0‖
          ≤ ‖(a c0) • nu (e c0)‖ + ‖w c0‖ := norm_add_le _ _
        _ = a c0 + ‖w c0‖ := by
          rw [norm_smul, norm_nu, mul_one, Real.norm_eq_abs, abs_of_nonneg ha0]
    have hdist : ∀ c, dist (y + ((a c0) • nu (e c0) + w c0)) c
        ≤ dist y c + (a c0 + ‖w c0‖) := by
      intro c
      calc dist (y + ((a c0) • nu (e c0) + w c0)) c
          ≤ dist (y + ((a c0) • nu (e c0) + w c0)) y + dist y c := dist_triangle _ _ _
        _ = ‖(a c0) • nu (e c0) + w c0‖ + dist y c := by
          rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ dist y c + (a c0 + ‖w c0‖) := by linarith
    have hyU : y ∈ Metric.ball c0 (3 * ρ c0) := by
      rw [Metric.mem_ball]
      have h1 := hball c0 hc0mem
      have h0 := hnonneg c0 hc0mem
      linarith
    have hy1U : y + (a c0) • nu (e c0) + w c0 ∈ Metric.ball c0 (3 * ρ c0) := by
      rw [Metric.mem_ball, add_assoc]
      have h1 := hball c0 hc0mem
      have h2 := hdist c0
      linarith
    have hy1 : y + (a c0) • nu (e c0) + w c0 ∉ Ω :=
      outward_cone_compl (hL c0 hc0mem) (hchart c0 hc0mem) hyU hy
        (hw c0 hc0mem) hy1U
    have hrest := ih (fun c hc => hL c (Finset.mem_insert_of_mem hc))
      (fun c hc => hchart c (Finset.mem_insert_of_mem hc))
      (fun c hc => hw c (Finset.mem_insert_of_mem hc))
      (y + (a c0) • nu (e c0) + w c0) hy1 (fun c hc => by
        have h1 := hball c (Finset.mem_insert_of_mem hc)
        have h2 := hdist c
        rw [add_assoc]
        linarith)
    have heq : y + ∑ c ∈ insert c0 s', ((a c) • nu (e c) + w c)
        = (y + (a c0) • nu (e c0) + w c0) + ∑ c ∈ s', ((a c) • nu (e c) + w c) := by
      rw [Finset.sum_insert hc0]; abel
    rw [heq]
    exact hrest

/-- Uniform outward cone property of the field: moving from `y ∉ Ω` by `τ X(q) + τ σ(q) u`,
`(L+1)‖u‖ ≤ 1`, stays outside `Ω` as long as `dist y q + 2 τ σ(q) ≤ r ≤ min ρ`. -/
lemma field_outward {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ}
    {e : E n → (E n ≃ₗᵢ[ℝ] E n)} {g : E n → EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (t : Finset (E n))
    (hL : ∀ c ∈ t, LipschitzWith L (g c))
    (hchart : ∀ c ∈ t, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0))
    {r : ℝ} (hr : ∀ c ∈ t, r ≤ ρ c) (q y u : E n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hu : (L + 1) * ‖u‖ ≤ 1) (hy : y ∉ Ω)
    (hsmall : dist y q + 2 * τ * ∑ c ∈ t, wt ρ q c ≤ r) :
    y + (τ • field t ρ e q + (∑ c ∈ t, wt ρ q c) • (τ • u)) ∉ Ω := by
  classical
  have hωnn : ∀ c, 0 ≤ wt ρ q c := fun c => le_max_left _ _
  set s := t.filter (fun c => 0 < wt ρ q c) with hs
  have hsub : s ⊆ t := Finset.filter_subset _ _
  have hzero : ∀ c ∈ t, c ∉ s → wt ρ q c = 0 := by
    intro c hc hcs
    by_contra hne
    exact hcs (Finset.mem_filter.mpr ⟨hc, lt_of_le_of_ne (hωnn c) (Ne.symm hne)⟩)
  have hsumσ : ∑ c ∈ s, wt ρ q c = ∑ c ∈ t, wt ρ q c :=
    Finset.sum_subset hsub (fun c hc hcs => hzero c hc hcs)
  have hu1 : ‖u‖ ≤ 1 := by
    nlinarith [mul_nonneg L.coe_nonneg (norm_nonneg u), norm_nonneg u]
  have hnorm : ∀ c, ‖(τ * wt ρ q c) • u‖ = τ * wt ρ q c * ‖u‖ := fun c => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτ (hωnn c))]
  have hsumle : ∑ c' ∈ s, (τ * wt ρ q c' + ‖(τ * wt ρ q c') • u‖)
      ≤ 2 * τ * ∑ c ∈ t, wt ρ q c := by
    calc ∑ c' ∈ s, (τ * wt ρ q c' + ‖(τ * wt ρ q c') • u‖)
        ≤ ∑ c' ∈ s, 2 * τ * wt ρ q c' := Finset.sum_le_sum (fun c' _ => by
          rw [hnorm]
          nlinarith [mul_nonneg (mul_nonneg hτ (hωnn c')) (sub_nonneg.mpr hu1)])
      _ = 2 * τ * ∑ c' ∈ s, wt ρ q c' := by rw [Finset.mul_sum]
      _ = 2 * τ * ∑ c ∈ t, wt ρ q c := by rw [hsumσ]
  have hmain := multi_outward s (fun c hc => hL c (hsub hc)) (fun c hc => hchart c (hsub hc))
    (fun c => τ * wt ρ q c) (fun c => (τ * wt ρ q c) • u)
    (fun c _ => by
      show (↑L + 1) * ‖(τ * wt ρ q c) • u‖ ≤ τ * wt ρ q c
      rw [hnorm]
      nlinarith [mul_nonneg (mul_nonneg hτ (hωnn c)) (sub_nonneg.mpr hu)])
    y hy
    (fun c hc => by
      show dist y c + ∑ c' ∈ s, (τ * wt ρ q c' + ‖(τ * wt ρ q c') • u‖) < 3 * ρ c
      have hpos : 0 < wt ρ q c := (Finset.mem_filter.mp hc).2
      have hlt : 0 < 2 * ρ c - dist q c := by
        rcases lt_max_iff.mp hpos with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have htri := dist_triangle y q c
      have hrc := hr c (hsub hc)
      linarith)
  have hsum1 : ∑ c ∈ s, ((τ * wt ρ q c) • nu (e c) + (τ * wt ρ q c) • u)
      = ∑ c ∈ t, ((τ * wt ρ q c) • nu (e c) + (τ * wt ρ q c) • u) := by
    apply Finset.sum_subset hsub
    intro c hc hcs
    rw [hzero c hc hcs]; simp
  have hvec : ∑ c ∈ s, ((τ * wt ρ q c) • nu (e c) + (τ * wt ρ q c) • u)
      = τ • field t ρ e q + (∑ c ∈ t, wt ρ q c) • (τ • u) := by
    rw [hsum1]
    unfold field
    rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    module
  rw [← hvec]
  exact hmain

/-- Strict version of `field_inward`: if `(L+1)‖u‖ < 1`, `0 < τ` and `0 < σ(q)`, the end point
lies in `Ω` itself. -/
lemma field_inward_strict {n : ℕ} {Ω : Set (E n)} (hΩ : IsLipschitzDomain Ω) {ρ : E n → ℝ}
    {e : E n → (E n ≃ₗᵢ[ℝ] E n)} {g : E n → EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (t : Finset (E n))
    (hL : ∀ c ∈ t, LipschitzWith L (g c))
    (hchart : ∀ c ∈ t, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0))
    {r : ℝ} (hr : ∀ c ∈ t, r ≤ ρ c) (q y u : E n) {τ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < ∑ c ∈ t, wt ρ q c)
    (hu : (L + 1) * ‖u‖ < 1) (hy : y ∈ closure Ω)
    (hsmall : dist y q + 2 * τ * ∑ c ∈ t, wt ρ q c ≤ r) :
    y + ((-τ) • field t ρ e q + (∑ c ∈ t, wt ρ q c) • (τ • u)) ∈ Ω := by
  apply interior_closure_subset hΩ
  set σ := ∑ c ∈ t, wt ρ q c with hσdef
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  have hL1ne : (L : ℝ) + 1 ≠ 0 := hL1.ne'
  set η : ℝ := (1 - (L + 1) * ‖u‖) / (L + 1) with hη
  have hηpos : 0 < η := div_pos (by linarith) hL1
  have hστ : 0 < σ * τ := mul_pos hσ hτ
  rw [mem_interior]
  refine ⟨Metric.ball (y + ((-τ) • field t ρ e q + σ • (τ • u))) (σ * τ * η), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos hστ hηpos)⟩
  intro p hp
  set z := p - (y + ((-τ) • field t ρ e q + σ • (τ • u))) with hz
  have hznorm : ‖z‖ < σ * τ * η := by
    rw [Metric.mem_ball, dist_eq_norm] at hp; exact hp
  have hu' : (L + 1) * ‖u + (σ * τ)⁻¹ • z‖ ≤ 1 := by
    have h1 : ‖u + (σ * τ)⁻¹ • z‖ ≤ ‖u‖ + (σ * τ)⁻¹ * ‖z‖ := by
      calc ‖u + (σ * τ)⁻¹ • z‖ ≤ ‖u‖ + ‖(σ * τ)⁻¹ • z‖ := norm_add_le _ _
        _ = ‖u‖ + (σ * τ)⁻¹ * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hστ)]
    have h2 : (σ * τ)⁻¹ * ‖z‖ ≤ η := by
      rw [inv_mul_le_iff₀ hστ]; exact hznorm.le
    have h12 : ‖u + (σ * τ)⁻¹ • z‖ ≤ ‖u‖ + η := by linarith
    have h3 : (L + 1) * η = 1 - (L + 1) * ‖u‖ := by rw [hη]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h12 hL1.le, h3]
  have key := field_inward hΩ.1 t hL hchart hr q y (u + (σ * τ)⁻¹ • z) hτ.le hu' hy hsmall
  have hp_eq : p = y + ((-τ) • field t ρ e q + σ • (τ • (u + (σ * τ)⁻¹ • z))) := by
    have h4 : σ • (τ • ((σ * τ)⁻¹ • z)) = z := by
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hστ.ne', one_smul]
    rw [smul_add, smul_add, h4, hz]; abel
  rw [hp_eq]; exact key

/-- The total weight is positive at every point within `2 ρ c` of some chart centre `c`
(in particular on the frontier, which is covered by the balls `B(c, ρ c)`). -/
lemma sigma_pos {n : ℕ} {t : Finset (E n)} {ρ : E n → ℝ} {q c : E n} (hc : c ∈ t)
    (hq : dist q c < 2 * ρ c) : 0 < ∑ c ∈ t, wt ρ q c := by
  have h1 : 0 < wt ρ q c := lt_max_of_lt_right (by linarith)
  have h0 : ∀ c' ∈ t, 0 ≤ wt ρ q c' := fun c' _ => le_max_left _ _
  have h2 : wt ρ q c ≤ ∑ c ∈ t, wt ρ q c :=
    Finset.single_le_sum (f := fun c => wt ρ q c) h0 hc
  exact lt_of_lt_of_le h1 h2

/-- Strict version of `field_outward`: if `(L+1)‖u‖ < 1`, `0 < τ` and `0 < σ(q)`, the end point
lies outside `closure Ω`. -/
lemma field_outward_strict {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ}
    {e : E n → (E n ≃ₗᵢ[ℝ] E n)} {g : E n → EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (t : Finset (E n))
    (hL : ∀ c ∈ t, LipschitzWith L (g c))
    (hchart : ∀ c ∈ t, ∀ y ∈ Metric.ball c (3 * ρ c), (y ∈ Ω ↔ chartFun (e c) (g c) c y < 0))
    {r : ℝ} (hr : ∀ c ∈ t, r ≤ ρ c) (q y u : E n) {τ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < ∑ c ∈ t, wt ρ q c)
    (hu : (L + 1) * ‖u‖ < 1) (hy : y ∉ Ω)
    (hsmall : dist y q + 2 * τ * ∑ c ∈ t, wt ρ q c ≤ r) :
    y + (τ • field t ρ e q + (∑ c ∈ t, wt ρ q c) • (τ • u)) ∉ closure Ω := by
  set σ := ∑ c ∈ t, wt ρ q c with hσdef
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  have hL1ne : (L : ℝ) + 1 ≠ 0 := hL1.ne'
  set η : ℝ := (1 - (L + 1) * ‖u‖) / (L + 1) with hη
  have hηpos : 0 < η := div_pos (by linarith) hL1
  have hστ : 0 < σ * τ := mul_pos hσ hτ
  intro hcl
  obtain ⟨p, hpΩ, hpd⟩ := Metric.mem_closure_iff.mp hcl (σ * τ * η) (mul_pos hστ hηpos)
  set z := p - (y + (τ • field t ρ e q + σ • (τ • u))) with hz
  have hznorm : ‖z‖ < σ * τ * η := by
    rw [dist_comm, dist_eq_norm] at hpd; exact hpd
  have hu' : (L + 1) * ‖u + (σ * τ)⁻¹ • z‖ ≤ 1 := by
    have h1 : ‖u + (σ * τ)⁻¹ • z‖ ≤ ‖u‖ + (σ * τ)⁻¹ * ‖z‖ := by
      calc ‖u + (σ * τ)⁻¹ • z‖ ≤ ‖u‖ + ‖(σ * τ)⁻¹ • z‖ := norm_add_le _ _
        _ = ‖u‖ + (σ * τ)⁻¹ * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hστ)]
    have h2 : (σ * τ)⁻¹ * ‖z‖ ≤ η := by
      rw [inv_mul_le_iff₀ hστ]; exact hznorm.le
    have h12 : ‖u + (σ * τ)⁻¹ • z‖ ≤ ‖u‖ + η := by linarith
    have h3 : (L + 1) * η = 1 - (L + 1) * ‖u‖ := by rw [hη]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h12 hL1.le, h3]
  have key := field_outward t hL hchart hr q y (u + (σ * τ)⁻¹ • z) hτ.le hu' hy hsmall
  have hp_eq : p = y + (τ • field t ρ e q + σ • (τ • (u + (σ * τ)⁻¹ • z))) := by
    have h4 : σ • (τ • ((σ * τ)⁻¹ • z)) = z := by
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hστ.ne', one_smul]
    rw [smul_add, smul_add, h4, hz]; abel
  have hpΩ' : y + (τ • field t ρ e q + σ • (τ • (u + (σ * τ)⁻¹ • z))) ∈ Ω := by
    rw [← hp_eq]; exact hpΩ
  exact key hpΩ'

/-- The transversal field is continuous (it is even Lipschitz; continuity is what the bite
argument needs, through uniform continuity on a compact neighbourhood of the frontier). -/
lemma field_continuous {n : ℕ} (t : Finset (E n)) (ρ : E n → ℝ) (e : E n → (E n ≃ₗᵢ[ℝ] E n)) :
    Continuous (field t ρ e) := by
  unfold field wt
  exact continuous_finset_sum t (fun c _ =>
    (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).smul
      continuous_const)

/-- A positive lower bound for finitely many positive radii. -/
lemma exists_pos_le {n : ℕ} (t : Finset (E n)) (ρ : E n → ℝ) (hρ : ∀ c ∈ t, 0 < ρ c) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ t, r ≤ ρ c := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun c hc => by simp at hc⟩
  | insert c0 s' hc0 ih =>
    obtain ⟨r, hr, hle⟩ := ih (fun c hc => hρ c (Finset.mem_insert_of_mem hc))
    refine ⟨min r (ρ c0), lt_min hr (hρ c0 (Finset.mem_insert_self c0 s')), fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle c hc')

/-- **Step (I.1) of the plan, packaged.** A bounded Lipschitz domain has a continuous transversal
field `X` with a weight `σ` that is positive near the frontier, and a uniform two-sided cone
property: for `‖u‖ < δ`, `τ > 0`, `σ q > 0` and `dist y q + 2 τ σ(q) ≤ r`,
`y ∈ closure Ω ⟹ y - τ X(q) + τ σ(q) u ∈ Ω` and `y ∉ Ω ⟹ y + τ X(q) + τ σ(q) u ∉ closure Ω`. -/
theorem exists_transversal_field {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω)
    (hΩ : IsLipschitzDomain Ω) :
    ∃ (X : E n → E n) (σ : E n → ℝ) (δ r : ℝ), Continuous X ∧ 0 < δ ∧ 0 < r ∧
      (∀ q x, x ∈ frontier Ω → dist q x < r → 0 < σ q) ∧
      (∀ q y u τ, 0 < τ → 0 < σ q → ‖u‖ < δ → dist y q + 2 * τ * σ q ≤ r →
        (y ∈ closure Ω → y + ((-τ) • X q + σ q • (τ • u)) ∈ Ω) ∧
        (y ∉ Ω → y + (τ • X q + σ q • (τ • u)) ∉ closure Ω)) := by
  obtain ⟨t, ρ, e, g, L, hfr, hρ, hL, hcov, hchart⟩ := exists_finite_charts hb hΩ
  obtain ⟨r, hr, hle⟩ := exists_pos_le t ρ hρ
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  refine ⟨field t ρ e, fun q => ∑ c ∈ t, wt ρ q c, 1 / (L + 1), r, field_continuous t ρ e,
    by positivity, hr, ?_, ?_⟩
  · intro q x hx hqx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
    apply sigma_pos hc
    have h1 := dist_triangle q x c
    have h2 := hle c hc
    rw [Metric.mem_ball] at hxc
    linarith
  · intro q y u τ hτ hσ hu hsmall
    have hu' : (L + 1) * ‖u‖ < 1 := by
      rw [lt_div_iff₀ hL1] at hu
      first
        | linarith
        | nlinarith [hu]
    exact ⟨fun hy => field_inward_strict hΩ t hL hchart hle q y u hτ hσ hu' hy hsmall,
      fun hy => field_outward_strict t hL hchart hle q y u hτ hσ hu' hy hsmall⟩

/-- the total weight is continuous -/
lemma sigma_continuous {n : ℕ} (t : Finset (E n)) (ρ : E n → ℝ) :
    Continuous (fun q : E n => ∑ c ∈ t, wt ρ q c) := by
  unfold wt
  exact continuous_finsetSum t (fun c _ =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))

/-- the field is dominated by the total weight -/
lemma norm_field_le {n : ℕ} (t : Finset (E n)) (ρ : E n → ℝ) (e : E n → (E n ≃ₗᵢ[ℝ] E n))
    (q : E n) : ‖field t ρ e q‖ ≤ ∑ c ∈ t, wt ρ q c := by
  unfold field
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
  rw [norm_smul, norm_nu, mul_one, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]

/-- `exists_transversal_field` with two more facts needed by the bite construction: the weight
`σ` is continuous and `‖X q‖ ≤ σ q`. -/
theorem exists_transversal_field' {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω)
    (hΩ : IsLipschitzDomain Ω) :
    ∃ (X : E n → E n) (σ : E n → ℝ) (δ r : ℝ), Continuous X ∧ Continuous σ ∧
      (∀ q, ‖X q‖ ≤ σ q) ∧ 0 < δ ∧ 0 < r ∧
      (∀ q x, x ∈ frontier Ω → dist q x < r → 0 < σ q) ∧
      (∀ q y u τ, 0 < τ → 0 < σ q → ‖u‖ < δ → dist y q + 2 * τ * σ q ≤ r →
        (y ∈ closure Ω → y + ((-τ) • X q + σ q • (τ • u)) ∈ Ω) ∧
        (y ∉ Ω → y + (τ • X q + σ q • (τ • u)) ∉ closure Ω)) := by
  obtain ⟨t, ρ, e, g, L, hfr, hρ, hL, hcov, hchart⟩ := exists_finite_charts hb hΩ
  obtain ⟨r, hr, hle⟩ := exists_pos_le t ρ hρ
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  refine ⟨field t ρ e, fun q => ∑ c ∈ t, wt ρ q c, 1 / (L + 1), r, field_continuous t ρ e,
    sigma_continuous t ρ, norm_field_le t ρ e, by positivity, hr, ?_, ?_⟩
  · intro q x hx hqx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
    apply sigma_pos hc
    have h1 := dist_triangle q x c
    have h2 := hle c hc
    rw [Metric.mem_ball] at hxc
    linarith
  · intro q y u τ hτ hσ hu hsmall
    have hu' : (L + 1) * ‖u‖ < 1 := by
      rw [lt_div_iff₀ hL1] at hu
      linarith
    exact ⟨fun hy => field_inward_strict hΩ t hL hchart hle q y u hτ hσ hu' hy hsmall,
      fun hy => field_outward_strict t hL hchart hle q y u hτ hσ hu' hy hsmall⟩

/-- Normalised form of the transversal field: directions `v q = (σ q)⁻¹ • X q` of norm `≤ 1`,
with the cone property (P3') in the step parameter `t`: for `σ q > 0`, `t > 0`, `‖u‖ < δ` and
`dist y q + 2 t ≤ r`, `y ∈ closure Ω ⟹ y - t v_q + t u ∈ Ω` and
`y ∉ Ω ⟹ y + t v_q + t u ∉ closure Ω`. -/
theorem exists_direction_field {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω)
    (hΩ : IsLipschitzDomain Ω) :
    ∃ (v : E n → E n) (σ : E n → ℝ) (δ r : ℝ), Continuous σ ∧
      ContinuousOn v {q | 0 < σ q} ∧ (∀ q, 0 < σ q → ‖v q‖ ≤ 1) ∧ 0 < δ ∧ 0 < r ∧
      (∀ q x, x ∈ frontier Ω → dist q x < r → 0 < σ q) ∧
      (∀ q y u t, 0 < t → 0 < σ q → ‖u‖ < δ → dist y q + 2 * t ≤ r →
        (y ∈ closure Ω → y + ((-t) • v q + t • u) ∈ Ω) ∧
        (y ∉ Ω → y + (t • v q + t • u) ∉ closure Ω)) := by
  obtain ⟨X, σ, δ, r, hX, hσ, hXσ, hδ, hr, hpos, hcone⟩ := exists_transversal_field' hb hΩ
  refine ⟨fun q => (σ q)⁻¹ • X q, σ, δ, r, hσ, ?_, ?_, hδ, hr, hpos, ?_⟩
  · exact (hσ.continuousOn.inv₀ (fun q hq => ne_of_gt hq)).smul hX.continuousOn
  · intro q hq
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hq, inv_mul_le_iff₀ hq, mul_one]
    exact hXσ q
  · intro q y u t ht hq hu hsmall
    have hne : σ q ≠ 0 := hq.ne'
    have hτ : 0 < t / σ q := div_pos ht hq
    have h2 : dist y q + 2 * (t / σ q) * σ q ≤ r := by
      have h3 : 2 * (t / σ q) * σ q = 2 * t := by field_simp
      rw [h3]; exact hsmall
    obtain ⟨h1, h1'⟩ := hcone q y u (t / σ q) hτ hq hu h2
    have e1 : (-(t / σ q)) • X q = (-t) • ((σ q)⁻¹ • X q) := by
      rw [smul_smul]; congr 1; ring
    have e2 : σ q • ((t / σ q) • u) = t • u := by
      rw [smul_smul]; congr 1; field_simp
    have e3 : (t / σ q) • X q = t • ((σ q)⁻¹ • X q) := by
      rw [smul_smul]; congr 1
    rw [e1, e2] at h1
    rw [e3, e2] at h1'
    exact ⟨h1, h1'⟩

/-! ### A single simplex as a finite simplicial complex, and the case `n = 0` (dimension one) -/

/-- The complex of all nonempty faces of an affinely independent finite set. -/
noncomputable def simplexComplex {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (s : Finset E')
    (hs : AffineIndependent ℝ ((↑) : s → E')) : Geometry.SimplicialComplex ℝ E' :=
  Geometry.SimplicialComplex.ofErase {t | t ⊆ s}
    (fun _ ht => hs.mono (Finset.coe_subset.mpr ht))
    (fun _ _ hba ha => Finset.Subset.trans hba ha)
    (fun _ h1 _ h2 => (hs.convexHull_inter h1 h2).ge)

lemma simplexComplex_finite {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (s : Finset E')
    (hs : AffineIndependent ℝ ((↑) : s → E')) : (simplexComplex s hs).faces.Finite := by
  classical
  apply Set.Finite.subset (s.powerset.finite_toSet)
  intro t ht
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr ht.1)

lemma simplexComplex_space {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (s : Finset E')
    (hs : AffineIndependent ℝ ((↑) : s → E')) (hne : s.Nonempty) :
    (simplexComplex s hs).space = convexHull ℝ (s : Set E') := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr ht.1) hxt
  · exact Geometry.SimplicialComplex.convexHull_subset_space
      (show s ∈ (simplexComplex s hs).faces from
        ⟨Finset.Subset.refl s, by simpa using hne.ne_empty⟩)

/-- two distinct points form an affinely independent finset -/
lemma affineIndependent_pair {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [DecidableEq E']
    {p q : E'} (hpq : p ≠ q) :
    AffineIndependent ℝ ((↑) : (({p, q} : Finset E')) → E') := by
  have h := (affineIndependent_of_ne ℝ hpq).range
  have hr : Set.range ![p, q] = ((({p, q} : Finset E')) : Set E') := by
    ext z
    simp [eq_comm]
    exact or_comm
  rw [hr] at h
  exact h

/-- **`main` in the case `n = 0`** (bounded Lipschitz domains of the line): the closure is a
segment, i.e. a `1`-simplex. Only openness, connectedness and boundedness are used. -/
theorem main_dim_one (Ω : Set (EuclideanSpace ℝ (Fin (0 + 1)))) (hb : Bornology.IsBounded Ω)
    (hΩ : IsLipschitzDomain Ω) :
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ Nonempty (K.space ≃ₜ closure Ω) := by
  classical
  obtain ⟨hopen, hconn, -⟩ := hΩ
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  let φ : EuclideanSpace ℝ (Fin (0 + 1)) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin (0 + 1)) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin (0 + 1)) ℝ ℝ)
  set S : Set ℝ := φ '' Ω with hS
  have hSo : IsOpen S := φ.toHomeomorph.isOpenMap Ω hopen
  have hSc : IsConnected S := hconn.image φ φ.continuous.continuousOn
  have hSb : Bornology.IsBounded S := by
    have hcomp : IsCompact (φ '' closure Ω) := hb.isCompact_closure.image φ.continuous
    exact hcomp.isBounded.subset (Set.image_mono subset_closure)
  have hbelow : BddBelow S := hSb.bddBelow
  have habove : BddAbove S := hSb.bddAbove
  set a := sInf S with ha
  set b := sSup S with hb'
  have hIoo : Ioo a b ⊆ S := hSc.Ioo_csInf_csSup_subset hbelow habove
  have hIcc : S ⊆ Icc a b := subset_Icc_csInf_csSup hbelow habove
  have haS : a ∉ S := by
    intro h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSo a h
    have hmem : a - ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have := (hIcc hmem).1
    linarith
  obtain ⟨z, hz⟩ := hSc.nonempty
  have hab : a < b := by
    have h1 := (hIcc hz).1
    have h2 := (hIcc hz).2
    have h3 : a ≠ z := fun h => haS (h ▸ hz)
    exact lt_of_lt_of_le (lt_of_le_of_ne h1 h3) h2
  have hcl : closure S = Icc a b := by
    apply Set.Subset.antisymm
    · exact closure_minimal hIcc isClosed_Icc
    · rw [← closure_Ioo hab.ne]
      exact closure_mono hIoo
  have hclΩ : φ '' closure Ω = Icc a b := by
    rw [← hcl]
    exact φ.toHomeomorph.image_closure Ω
  have h3 : (φ.symm : ℝ → EuclideanSpace ℝ (Fin (0 + 1))) '' (Icc a b)
      = convexHull ℝ ({φ.symm a, φ.symm b} : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    rw [← segment_eq_Icc hab.le, ← convexHull_pair]
    have h4 := LinearMap.image_convexHull (φ.symm.toLinearEquiv.toLinearMap) ({a, b} : Set ℝ)
    simp only [Set.image_pair] at h4
    first
      | exact h4
      | simpa using h4
  have hclΩ' : closure Ω = convexHull ℝ
      ((({φ.symm a, φ.symm b} : Finset (EuclideanSpace ℝ (Fin (0 + 1))))) :
        Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    have h1 : closure Ω = (φ.symm : ℝ → EuclideanSpace ℝ (Fin (0 + 1))) '' (φ '' closure Ω) := by
      rw [Set.image_image]; simp
    rw [h1, hclΩ, h3, Finset.coe_insert, Finset.coe_singleton]
  have hpq : φ.symm a ≠ φ.symm b := fun h => hab.ne (φ.symm.injective h)
  refine ⟨0 + 1, simplexComplex {φ.symm a, φ.symm b} (affineIndependent_pair hpq), ?_, ⟨?_⟩⟩
  · exact simplexComplex_finite _ _
  · exact Homeomorph.setCongr ((simplexComplex_space _ _ (by simp)).trans hclΩ'.symm)

/-! ### Triangulating a compact union of cells of a hyperplane arrangement

`P` compact and saturated for the sign vectors of finitely many affine functionals
`x ↦ φ i x - β i`.  Vertices: one point `b t` in every cell `t` (sign vector) of `P`; simplices:
chains of cells for the face order.  Every point of `P` has exactly one chain representation. -/

section arrangement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

lemma signType_cases (a : SignType) : a = 0 ∨ a = 1 ∨ a = -1 := by
  cases a <;> decide

/-- sign vector of `x` for the affine functionals `y ↦ φ i y - β i` -/
noncomputable def sgn (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) (x : V) : ι → SignType :=
  fun i => SignType.sign (φ i x - β i)

/-- face order on sign vectors: `s` is obtained from `t` by setting some entries to zero -/
def fle (s t : ι → SignType) : Prop := ∀ i, s i = 0 ∨ s i = t i

lemma fle_refl (s : ι → SignType) : fle s s := fun _ => Or.inr rfl

lemma fle_trans {s t u : ι → SignType} (h1 : fle s t) (h2 : fle t u) : fle s u := by
  intro i
  rcases h1 i with h | h
  · exact Or.inl h
  · rcases h2 i with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')

lemma fle_antisymm {s t : ι → SignType} (h1 : fle s t) (h2 : fle t s) : s = t := by
  funext i
  rcases h1 i with h | h
  · rcases h2 i with h' | h'
    · rw [h, h']
    · exact h'.symm
  · exact h

/-- an affine functional of a convex combination -/
lemma aff_combo {T : Type*} [Fintype T] (φ : V →L[ℝ] ℝ) (β : ℝ) (p : T → V) (w : T → ℝ)
    (hw1 : ∑ t, w t = 1) :
    φ (∑ t, w t • p t) - β = ∑ t, w t * (φ (p t) - β) := by
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]

/-- (F1) a convex combination of points in cells `≤ s`, one of them in the cell `s` with a
positive weight, lies in the cell `s`. -/
lemma sgn_combo {T : Type*} [Fintype T] (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) (p : T → V) (w : T → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (s : ι → SignType)
    (h : ∀ t, w t ≠ 0 → fle (sgn φ β (p t)) s) (t0 : T) (ht0 : w t0 ≠ 0)
    (hs : sgn φ β (p t0) = s) : sgn φ β (∑ t, w t • p t) = s := by
  funext i
  show SignType.sign (φ i (∑ t, w t • p t) - β i) = s i
  rw [aff_combo (φ i) (β i) p w hw1]
  have hpos0 : 0 < w t0 := lt_of_le_of_ne (hw0 t0) (Ne.symm ht0)
  have ht0i : SignType.sign (φ i (p t0) - β i) = s i := congrFun hs i
  have hall : ∀ t, w t ≠ 0 →
      (SignType.sign (φ i (p t) - β i) = 0 ∨ SignType.sign (φ i (p t) - β i) = s i) :=
    fun t ht => h t ht i
  rcases signType_cases (s i) with h0 | h1 | hm
  · rw [h0, sign_eq_zero_iff]
    apply Finset.sum_eq_zero
    intro t _
    by_cases hwt : w t = 0
    · rw [hwt, zero_mul]
    · have h' : SignType.sign (φ i (p t) - β i) = 0 := by
        rcases hall t hwt with h' | h'
        · exact h'
        · rw [h'] ; exact h0
      rw [sign_eq_zero_iff.mp h', mul_zero]
  · rw [h1, sign_eq_one_iff]
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ w t * (φ i (p t) - β i) := by
      intro t _
      by_cases hwt : w t = 0
      · rw [hwt, zero_mul]
      · apply mul_nonneg (hw0 t)
        rcases hall t hwt with h' | h'
        · exact (sign_eq_zero_iff.mp h').ge
        · rw [h1] at h'
          exact (sign_eq_one_iff.mp h').le
    apply Finset.sum_pos' hnn
    refine ⟨t0, Finset.mem_univ _, mul_pos hpos0 ?_⟩
    rw [h1] at ht0i
    exact sign_eq_one_iff.mp ht0i
  · rw [hm, sign_eq_neg_one_iff]
    have hnn : ∀ t ∈ Finset.univ, 0 ≤ -(w t * (φ i (p t) - β i)) := by
      intro t _
      by_cases hwt : w t = 0
      · rw [hwt, zero_mul, neg_zero]
      · have h2 : φ i (p t) - β i ≤ 0 := by
          rcases hall t hwt with h' | h'
          · exact (sign_eq_zero_iff.mp h').le
          · rw [hm] at h'
            exact (sign_eq_neg_one_iff.mp h').le
        nlinarith [hw0 t]
    have hsum : 0 < ∑ t, -(w t * (φ i (p t) - β i)) := by
      apply Finset.sum_pos' hnn
      refine ⟨t0, Finset.mem_univ _, ?_⟩
      rw [hm] at ht0i
      have := sign_eq_neg_one_iff.mp ht0i
      nlinarith
    rw [Finset.sum_neg_distrib] at hsum
    linarith

/-- a finite nonempty chain for the face order has a top element -/
lemma exists_top (c : Finset (ι → SignType)) (hc : c.Nonempty)
    (hchain : ∀ s ∈ c, ∀ t ∈ c, fle s t ∨ fle t s) : ∃ t0 ∈ c, ∀ t ∈ c, fle t t0 := by
  classical
  induction c using Finset.induction_on with
  | empty => exact absurd hc (by simp)
  | insert a c' ha ih =>
    by_cases hc' : c'.Nonempty
    · obtain ⟨t0, ht0, htop⟩ := ih hc' (fun s hs t ht =>
        hchain s (Finset.mem_insert_of_mem hs) t (Finset.mem_insert_of_mem ht))
      rcases hchain a (Finset.mem_insert_self a c') t0 (Finset.mem_insert_of_mem ht0) with h | h
      · refine ⟨t0, Finset.mem_insert_of_mem ht0, fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact h
        · exact htop t ht'
      · refine ⟨a, Finset.mem_insert_self a c', fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact fle_refl _
        · exact fle_trans (htop t ht') h
    · rw [Finset.not_nonempty_iff_eq_empty] at hc'
      subst hc'
      refine ⟨a, by simp, fun t ht => ?_⟩
      have : t = a := by simpa using ht
      rw [this]
      exact fle_refl _

/-- `w` is a chain representation of `x`: a convex combination of the cell points `b t` whose
support is a chain of cells of `S`. -/
structure IsRep (S : Set (ι → SignType)) (b : (ι → SignType) → V) (w : (ι → SignType) → ℝ)
    (x : V) : Prop where
  nonneg : ∀ t, 0 ≤ w t
  sum_one : ∑ t, w t = 1
  sum_eq : ∑ t, w t • b t = x
  mem : ∀ t, w t ≠ 0 → t ∈ S
  chain : ∀ t t', w t ≠ 0 → w t' ≠ 0 → fle t t' ∨ fle t' t

/-- (T) the top of the support of a chain representation of `x` is the cell of `x`. -/
lemma IsRep.top {φ : ι → V →L[ℝ] ℝ} {β : ι → ℝ} {S : Set (ι → SignType)}
    {b : (ι → SignType) → V} (hb : ∀ t ∈ S, sgn φ β (b t) = t) {w : (ι → SignType) → ℝ} {x : V}
    (h : IsRep S b w x) : w (sgn φ β x) ≠ 0 ∧ ∀ t, w t ≠ 0 → fle t (sgn φ β x) := by
  classical
  set c : Finset (ι → SignType) := Finset.univ.filter (fun t => w t ≠ 0) with hcdef
  have hmem : ∀ t, t ∈ c ↔ w t ≠ 0 := fun t => by simp [hcdef]
  have hc : c.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hz : ∀ t, w t = 0 := by
      intro t
      by_contra ht
      have : t ∈ c := (hmem t).mpr ht
      rw [hne] at this
      simp at this
    have := h.sum_one
    simp [hz] at this
  obtain ⟨t0, ht0, htop⟩ := exists_top c hc (fun s hs t ht =>
    h.chain s t ((hmem s).mp hs) ((hmem t).mp ht))
  have hsgn : sgn φ β (∑ t, w t • b t) = t0 :=
    sgn_combo φ β b w h.nonneg h.sum_one t0
      (fun t ht => by rw [hb t (h.mem t ht)]; exact htop t ((hmem t).mpr ht)) t0
      ((hmem t0).mp ht0) (hb t0 (h.mem t0 ((hmem t0).mp ht0)))
  rw [h.sum_eq] at hsgn
  rw [hsgn]
  exact ⟨(hmem t0).mp ht0, fun t ht => htop t ((hmem t).mpr ht)⟩

/-- remove the amount `a` of weight from the cell `s` and renormalise -/
noncomputable def shiftW (w : (ι → SignType) → ℝ) (s : ι → SignType) (a : ℝ) :
    (ι → SignType) → ℝ :=
  fun t => (w t - if t = s then a else 0) / (1 - a)

lemma shiftW_sum (w : (ι → SignType) → ℝ) (s : ι → SignType) (a : ℝ) (hw : ∑ t, w t = 1)
    (ha : a ≠ 1) : ∑ t, shiftW w s a t = 1 := by
  unfold shiftW
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hw]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact div_self (sub_ne_zero.mpr (Ne.symm ha))

lemma shiftW_sum_smul (w : (ι → SignType) → ℝ) (s : ι → SignType) (a : ℝ)
    (b : (ι → SignType) → V) :
    ∑ t, shiftW w s a t • b t = (1 - a)⁻¹ • ((∑ t, w t • b t) - a • b s) := by
  unfold shiftW
  have h : ∀ t, ((w t - if t = s then a else 0) / (1 - a)) • b t
      = (1 - a)⁻¹ • (w t • b t - (if t = s then a • b t else 0)) := by
    intro t
    rw [div_eq_inv_mul, mul_smul, sub_smul]
    congr 2
    split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma shiftW_self_ne_zero {w : (ι → SignType) → ℝ} {s t : ι → SignType}
    (ht : shiftW w s (w s) t ≠ 0) : w t ≠ 0 ∧ t ≠ s := by
  constructor
  · intro hw
    apply ht
    unfold shiftW
    by_cases hts : t = s
    · subst hts; simp
    · simp [hts, hw]
  · intro hts
    apply ht
    unfold shiftW
    subst hts
    simp

/-- the rest of a chain representation after removing its top cell -/
lemma IsRep.rest {S : Set (ι → SignType)} {b : (ι → SignType) → V} {w : (ι → SignType) → ℝ}
    {x : V} (h : IsRep S b w x) (s : ι → SignType) (hlt : w s < 1) :
    IsRep S b (shiftW w s (w s)) ((1 - w s)⁻¹ • (x - w s • b s)) where
  nonneg := fun t => by
    unfold shiftW
    apply div_nonneg _ (by linarith)
    split_ifs with hts
    · rw [hts]; simp
    · simpa using h.nonneg t
  sum_one := shiftW_sum w s (w s) h.sum_one hlt.ne
  sum_eq := by rw [shiftW_sum_smul, h.sum_eq]
  mem := fun t ht => h.mem t (shiftW_self_ne_zero ht).1
  chain := fun t t' ht ht' => h.chain t t' (shiftW_self_ne_zero ht).1 (shiftW_self_ne_zero ht').1

/-- the weight of the top cell is determined by the point -/
lemma IsRep.top_weight_le {φ : ι → V →L[ℝ] ℝ} {β : ι → ℝ} {S : Set (ι → SignType)}
    {b : (ι → SignType) → V} (hb : ∀ t ∈ S, sgn φ β (b t) = t) {w w' : (ι → SignType) → ℝ}
    {x : V} (h : IsRep S b w x) (h' : IsRep S b w' x) :
    w (sgn φ β x) ≤ w' (sgn φ β x) := by
  by_contra hlt
  rw [not_le] at hlt
  set s := sgn φ β x with hs
  have hws1 : w s ≤ 1 := by
    have := Finset.single_le_sum (fun t _ => h.nonneg t) (Finset.mem_univ s)
    rwa [h.sum_one] at this
  have hw's : w' s < 1 := lt_of_lt_of_le hlt hws1
  have hw's0 : 0 ≤ w' s := h'.nonneg s
  have hr' := h'.rest s hw's
  have htop' := (hr'.top hb).1
  have hwsne : w s ≠ 0 := by
    intro h0
    rw [h0] at hlt
    linarith
  have hsx'' : sgn φ β ((1 - w' s)⁻¹ • (x - w' s • b s)) = s := by
    have hsum : ∑ t, shiftW w s (w' s) t • b t = (1 - w' s)⁻¹ • (x - w' s • b s) := by
      rw [shiftW_sum_smul, h.sum_eq]
    rw [← hsum]
    refine sgn_combo φ β b _ ?_ (shiftW_sum w s (w' s) h.sum_one hw's.ne) s ?_ s ?_
      (hb s (h.mem s hwsne))
    · intro t
      unfold shiftW
      apply div_nonneg _ (by linarith)
      split_ifs with hts
      · rw [hts]; linarith
      · simpa using h.nonneg t
    · intro t ht
      have hwt : w t ≠ 0 := by
        by_cases hts : t = s
        · rw [hts]; exact hwsne
        · intro hw
          apply ht
          unfold shiftW
          simp [hts, hw]
      rw [hb t (h.mem t hwt)]
      exact (h.top hb).2 t hwt
    · unfold shiftW
      rw [if_pos rfl]
      exact div_ne_zero (sub_ne_zero.mpr hlt.ne') (sub_ne_zero.mpr hw's.ne')
  rw [hsx''] at htop'
  apply htop'
  unfold shiftW
  simp

/-- (U) a point has at most one chain representation -/
lemma IsRep.unique {φ : ι → V →L[ℝ] ℝ} {β : ι → ℝ} {S : Set (ι → SignType)}
    {b : (ι → SignType) → V} (hb : ∀ t ∈ S, sgn φ β (b t) = t) :
    ∀ (k : ℕ) (w w' : (ι → SignType) → ℝ) (x : V), IsRep S b w x → IsRep S b w' x →
      (Finset.univ.filter (fun t => w t ≠ 0)).card ≤ k → w = w' := by
  intro k
  induction k with
  | zero =>
    intro w w' x h h' hk
    exfalso
    have h1 := (h.top hb).1
    have hmem : sgn φ β x ∈ Finset.univ.filter (fun t => w t ≠ 0) := by simp [h1]
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  | succ k ih =>
    intro w w' x h h' hk
    set s := sgn φ β x with hs
    have hws : w s = w' s := le_antisymm (h.top_weight_le hb h') (h'.top_weight_le hb h)
    have hle1 : w s ≤ 1 := by
      have := Finset.single_le_sum (fun t _ => h.nonneg t) (Finset.mem_univ s)
      rwa [h.sum_one] at this
    have hz : ∀ (v : (ι → SignType) → ℝ), (∀ t, 0 ≤ v t) → ∑ t, v t = 1 → v s = 1 →
        ∀ t, t ≠ s → v t = 0 := by
      intro v hv0 hv1 hvs t hts
      have h2 : ∑ t' ∈ ({t, s} : Finset (ι → SignType)), v t' ≤ ∑ t', v t' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t' _ _ => hv0 t')
      rw [Finset.sum_pair hts, hv1, hvs] at h2
      linarith [hv0 t]
    by_cases h1 : w s = 1
    · funext t
      by_cases hts : t = s
      · rw [hts, hws]
      · rw [hz w h.nonneg h.sum_one h1 t hts, hz w' h'.nonneg h'.sum_one (hws ▸ h1) t hts]
    · have hlt : w s < 1 := lt_of_le_of_ne hle1 h1
      have hr := h.rest s hlt
      have hr' := h'.rest s (hws ▸ hlt)
      rw [← hws] at hr'
      have hsub : Finset.univ.filter (fun t => shiftW w s (w s) t ≠ 0)
          ⊆ (Finset.univ.filter (fun t => w t ≠ 0)).erase s := by
        intro t ht
        have ht' := shiftW_self_ne_zero (Finset.mem_filter.mp ht).2
        exact Finset.mem_erase.mpr ⟨ht'.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.1⟩⟩
      have hsmem : s ∈ Finset.univ.filter (fun t => w t ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.top hb).1⟩
      have hcard : (Finset.univ.filter (fun t => shiftW w s (w s) t ≠ 0)).card ≤ k := by
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hsmem] at h3
        omega
      have heq := ih _ _ _ hr hr' hcard
      funext t
      by_cases hts : t = s
      · rw [hts, hws]
      · have h4 := congrFun heq t
        unfold shiftW at h4
        simp only [if_neg hts, sub_zero] at h4
        have hne : (1 - w s) ≠ 0 := by linarith
        exact (div_left_inj' hne).mp h4

/-- two-point version of (F1): moving from a point `y` of a cell `≤ s` towards a point `b` of the
cell `s` lands in the cell `s`. -/
lemma sgn_segment (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) {y b : V} {s : ι → SignType}
    (hy : fle (sgn φ β y) s) (hb : sgn φ β b = s) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    sgn φ β ((1 - ε) • y + ε • b) = s := by
  have h := sgn_combo φ β (fun i : Bool => if i then b else y)
    (fun i : Bool => if i then ε else 1 - ε)
    (fun i => by cases i <;> simp <;> linarith) (by simp) s
    (fun i _ => by
      cases i
      · simpa using hy
      · simp only [if_true]; rw [hb]; exact fle_refl s)
    true (by simpa using h0.ne') (by simpa using hb)
  rw [Fintype.sum_bool] at h
  simp only [if_true, Bool.false_eq_true, if_false] at h
  rw [add_comm] at h
  exact h

lemma isClosed_sign_set (σ : SignType) :
    IsClosed {a : ℝ | SignType.sign a = 0 ∨ SignType.sign a = σ} := by
  rcases signType_cases σ with h | h | h
  · have : {a : ℝ | SignType.sign a = 0 ∨ SignType.sign a = σ} = {0} := by
      ext a
      simp only [h, mem_ofPred_eq, or_self, sign_eq_zero_iff, mem_singleton_iff]
    rw [this]; exact isClosed_singleton
  · have : {a : ℝ | SignType.sign a = 0 ∨ SignType.sign a = σ} = Ici 0 := by
      ext a
      simp only [h, mem_ofPred_eq, mem_Ici, sign_eq_zero_iff, sign_eq_one_iff]
      constructor
      · rintro (h' | h')
        · exact h'.ge
        · exact h'.le
      · intro h'
        rcases h'.eq_or_lt with h'' | h''
        · exact Or.inl h''.symm
        · exact Or.inr h''
    rw [this]; exact isClosed_Ici
  · have : {a : ℝ | SignType.sign a = 0 ∨ SignType.sign a = σ} = Iic 0 := by
      ext a
      simp only [h, mem_ofPred_eq, mem_Iic, sign_eq_zero_iff, sign_eq_neg_one_iff]
      constructor
      · rintro (h' | h')
        · exact h'.le
        · exact h'.le
      · intro h'
        rcases h'.eq_or_lt with h'' | h''
        · exact Or.inl h''
        · exact Or.inr h''
    rw [this]; exact isClosed_Iic

/-- (exit point) in a compact saturated set, the ray from the cell point `b` through another
point `x` of the same cell leaves the cell at a point `x'` of a strictly smaller cell. -/
lemma exists_exit (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) {P : Set V} (hP : IsCompact P)
    (hsat : ∀ x ∈ P, ∀ y, sgn φ β y = sgn φ β x → y ∈ P)
    {x b : V} (hx : x ∈ P) (hb : sgn φ β b = sgn φ β x) (hne : x ≠ b) :
    ∃ x' ∈ P, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ x = (1 - θ) • b + θ • x' ∧
      fle (sgn φ β x') (sgn φ β x) ∧ sgn φ β x' ≠ sgn φ β x := by
  set s := sgn φ β x with hs
  set d := x - b with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hg : ∀ i (r : ℝ), φ i (b + r • d) - β i = (φ i b - β i) + r * φ i d := by
    intro i r
    rw [map_add, map_smul, smul_eq_mul]; ring
  let I : Set ℝ := {r | 0 ≤ r ∧ fle (sgn φ β (b + r • d)) s}
  have h1I : (1 : ℝ) ∈ I := by
    refine ⟨zero_le_one, ?_⟩
    have : b + (1 : ℝ) • d = x := by rw [one_smul, hd]; abel
    rw [this]; exact fle_refl _
  have hIP : ∀ r ∈ I, b + r • d ∈ P := by
    rintro r ⟨hr0, hr⟩
    have hcont : Continuous (fun ε : ℝ => (1 - ε) • (b + r • d) + ε • b) := by fun_prop
    have hsub : Ioc (0 : ℝ) 1 ⊆ (fun ε : ℝ => (1 - ε) • (b + r • d) + ε • b) ⁻¹' P := by
      intro ε hε
      exact hsat x hx _ (sgn_segment φ β hr hb hε.1 hε.2)
    have hcl := closure_minimal hsub (hP.isClosed.preimage hcont)
    rw [closure_Ioc (by norm_num)] at hcl
    have h0 := hcl (left_mem_Icc.mpr zero_le_one)
    simpa using h0
  have hbdd : BddAbove I := by
    obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall (0 : V)
    refine ⟨(R + ‖b‖) / ‖d‖, ?_⟩
    intro r hr
    have hmem := hR (hIP r hr)
    rw [mem_closedBall_zero_iff] at hmem
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    rw [le_div_iff₀ hdpos]
    have h2 : ‖r • d‖ ≤ ‖b + r • d‖ + ‖b‖ := by
      calc ‖r • d‖ = ‖(b + r • d) - b‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖b + r • d‖ + ‖b‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1] at h2
    linarith
  have hclosed : IsClosed I := by
    have hI : I = Ici 0 ∩ ⋂ i, (fun r : ℝ => φ i (b + r • d) - β i) ⁻¹'
        {a | SignType.sign a = 0 ∨ SignType.sign a = s i} := by
      ext r
      simp only [I, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter, mem_preimage]
      rfl
    rw [hI]
    exact isClosed_Ici.inter (isClosed_iInter fun i =>
      (isClosed_sign_set (s i)).preimage (by fun_prop))
  set rs := sSup I with hrs
  have hrsI : rs ∈ I := hclosed.csSup_mem ⟨1, h1I⟩ hbdd
  have h1rs : 1 ≤ rs := le_csSup hbdd h1I
  have hrs0 : rs ≠ 0 := by linarith
  refine ⟨b + rs • d, hIP rs hrsI, rs⁻¹, by positivity, inv_le_one_of_one_le₀ h1rs, ?_, hrsI.2, ?_⟩
  · rw [smul_add, smul_smul, inv_mul_cancel₀ hrs0, one_smul, hd, sub_smul, one_smul]
    abel
  · intro heq
    have hev : ∀ i, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), sgn φ β (b + (rs + ε) • d) i = s i := by
      intro i
      have hα : SignType.sign (φ i b - β i) = s i := congrFun hb i
      have hxi : SignType.sign ((φ i b - β i) + rs * φ i d) = s i := by
        have := congrFun heq i
        unfold sgn at this
        rwa [hg] at this
      have hc : Continuous (fun ε : ℝ => (φ i b - β i) + (rs + ε) * φ i d) := by fun_prop
      have hc0 := (hc.tendsto 0)
      simp only [add_zero] at hc0
      rcases signType_cases (s i) with h | h | h
      · rw [h, sign_eq_zero_iff] at hα hxi
        have hδ : φ i d = 0 := by
          rw [hα, zero_add] at hxi
          rcases mul_eq_zero.mp hxi with h' | h'
          · exact absurd h' hrs0
          · exact h'
        apply Filter.Eventually.of_forall
        intro ε
        show SignType.sign (φ i (b + (rs + ε) • d) - β i) = s i
        rw [hg, hα, hδ, h]
        simp
      · rw [h, sign_eq_one_iff] at hxi
        have h7 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < (φ i b - β i) + (rs + ε) * φ i d :=
          (hc0.eventually (lt_mem_nhds hxi)).filter_mono nhdsWithin_le_nhds
        filter_upwards [h7] with ε hε
        show SignType.sign (φ i (b + (rs + ε) • d) - β i) = s i
        rw [hg, h, sign_eq_one_iff]
        exact hε
      · rw [h, sign_eq_neg_one_iff] at hxi
        have h7 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), (φ i b - β i) + (rs + ε) * φ i d < 0 :=
          (hc0.eventually (gt_mem_nhds hxi)).filter_mono nhdsWithin_le_nhds
        filter_upwards [h7] with ε hε
        show SignType.sign (φ i (b + (rs + ε) • d) - β i) = s i
        rw [hg, h, sign_eq_neg_one_iff]
        exact hε
    have hall := Filter.eventually_all.mpr hev
    obtain ⟨ε, hε, hεpos⟩ := (hall.and self_mem_nhdsWithin).exists
    have hεpos' : 0 < ε := hεpos
    have hmem : rs + ε ∈ I := by
      refine ⟨by have := hrsI.1; linarith, fun i => Or.inr (hε i)⟩
    have := le_csSup hbdd hmem
    linarith

/-- (E) every point of a compact saturated set has a chain representation. -/
lemma exists_rep (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) {P : Set V} (hP : IsCompact P)
    (hsat : ∀ x ∈ P, ∀ y, sgn φ β y = sgn φ β x → y ∈ P) {S : Set (ι → SignType)}
    {b : (ι → SignType) → V} (hb : ∀ t ∈ S, sgn φ β (b t) = t) (hS : ∀ x ∈ P, sgn φ β x ∈ S) :
    ∀ (k : ℕ) (x : V), x ∈ P → (Finset.univ.filter (fun i => sgn φ β x i ≠ 0)).card ≤ k →
      ∃ w, IsRep S b w x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk
    set s := sgn φ β x with hs
    have hsS : s ∈ S := hS x hx
    by_cases hxb : x = b s
    · refine ⟨fun t => if t = s then 1 else 0, ⟨fun t => by split_ifs <;> norm_num, by simp,
        by simp [hxb], fun t ht => ?_, fun t t' ht ht' => ?_⟩⟩
      · have : t = s := by
          by_contra hts
          exact ht (if_neg hts)
        rw [this]; exact hsS
      · have h1 : t = s := by
          by_contra hts
          exact ht (if_neg hts)
        have h2 : t' = s := by
          by_contra hts
          exact ht' (if_neg hts)
        rw [h1, h2]; exact Or.inl (fle_refl s)
    · obtain ⟨x', hx'P, θ, hθ0, hθ1, hxeq, hle, hneq⟩ :=
        exists_exit φ β hP hsat hx (hb s hsS) hxb
      have hlt : (Finset.univ.filter (fun i => sgn φ β x' i ≠ 0)).card
          < (Finset.univ.filter (fun i => sgn φ β x i ≠ 0)).card := by
        apply Finset.card_lt_card
        refine ⟨fun i hi => ?_, fun hsub => hneq ?_⟩
        · have hi' := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hle i with h | h
          · exact absurd h hi'
          · rw [← h]; exact hi'
        · funext i
          rcases hle i with h | h
          · by_contra hne'
            have hi : i ∈ Finset.univ.filter (fun i => sgn φ β x i ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne' (by rw [h, h0])⟩
            exact (Finset.mem_filter.mp (hsub hi)).2 h
          · exact h
      obtain ⟨w', hw'⟩ := ih _ (lt_of_lt_of_le hlt hk) x' hx'P le_rfl
      have htop' := hw'.top hb
      have hsupp : ∀ t, (θ * w' t + if t = s then 1 - θ else 0) ≠ 0 → w' t ≠ 0 ∨ t = s := by
        intro t ht
        by_cases hts : t = s
        · exact Or.inr hts
        · left
          intro hw
          apply ht
          simp [hts, hw]
      have hfle : ∀ t, (θ * w' t + if t = s then 1 - θ else 0) ≠ 0 → fle t s := by
        intro t ht
        rcases hsupp t ht with h | h
        · exact fle_trans (htop'.2 t h) hle
        · rw [h]; exact fle_refl s
      refine ⟨fun t => θ * w' t + if t = s then 1 - θ else 0, ⟨fun t => ?_, ?_, ?_, fun t ht => ?_,
        fun t t' ht ht' => ?_⟩⟩
      · have := hw'.nonneg t
        split_ifs <;> nlinarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw'.sum_one]
        simp
      · simp only [add_smul, mul_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
          ← Finset.smul_sum, hw'.sum_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hxeq]; abel
      · rcases hsupp t ht with h | h
        · exact hw'.mem t h
        · rw [h]; exact hsS
      · rcases hsupp t ht with h | h
        · rcases hsupp t' ht' with h' | h'
          · exact hw'.chain t t' h h'
          · rw [h']; exact Or.inl (hfle t ht)
        · rw [h]; exact Or.inr (hfle t' ht')

/-- (R) a point with a chain representation lies in the saturated set. -/
lemma IsRep.mem_of {φ : ι → V →L[ℝ] ℝ} {β : ι → ℝ} {S : Set (ι → SignType)}
    {b : (ι → SignType) → V} (hb : ∀ t ∈ S, sgn φ β (b t) = t) {P : Set V}
    (hsat : ∀ x ∈ P, ∀ y, sgn φ β y = sgn φ β x → y ∈ P)
    (hSP : ∀ t ∈ S, ∃ p ∈ P, sgn φ β p = t) {w : (ι → SignType) → ℝ} {x : V}
    (h : IsRep S b w x) : x ∈ P := by
  obtain ⟨p, hp, hpt⟩ := hSP _ (h.mem _ (h.top hb).1)
  exact hsat p hp x hpt.symm

/-- **Triangulation of a compact union of cells of a hyperplane arrangement.**  If `P` is compact
and saturated for the sign vectors of finitely many affine functionals, then `P` is homeomorphic
to the space of a finite simplicial complex (the order complex of the cells of `P`, realised
inside a standard simplex; the homeomorphism is the linear map sending the vertex of a cell to
the chosen point of that cell). -/
theorem exists_complex_of_saturated (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) {P : Set V}
    (hP : IsCompact P) (hsat : ∀ x ∈ P, ∀ y, sgn φ β y = sgn φ β x → y ∈ P) :
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ Nonempty (K.space ≃ₜ P) := by
  classical
  set S : Set (ι → SignType) := sgn φ β '' P with hSdef
  have hSP : ∀ t ∈ S, ∃ p ∈ P, sgn φ β p = t := fun t ht => ht
  have hS : ∀ x ∈ P, sgn φ β x ∈ S := fun x hx => ⟨x, hx, rfl⟩
  have hex : ∀ t : ι → SignType, ∃ p : V, t ∈ S → sgn φ β p = t := by
    intro t
    by_cases ht : t ∈ S
    · obtain ⟨p, -, hp⟩ := ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose b hb using hex
  obtain ⟨m, ⟨eqv⟩⟩ : ∃ m : ℕ, Nonempty ((ι → SignType) ≃ Fin m) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let ev : Fin m → EuclideanSpace ℝ (Fin m) := fun j => EuclideanSpace.single j (1 : ℝ)
  have hev_apply : ∀ j j', ev j j' = if j' = j then 1 else 0 := by
    intro j j'
    exact PiLp.single_apply 2 ℝ j (1 : ℝ) j'
  have hev_inj : Function.Injective ev := by
    intro j j' h
    have h2 : ev j j = ev j' j := by rw [h]
    rw [hev_apply, hev_apply] at h2
    by_contra hne
    simp [hne] at h2
  have hli : LinearIndependent ℝ ev := by
    have h := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent
    have heq : ⇑(EuclideanSpace.basisFun (Fin m) ℝ).toBasis = ev := by
      funext j
      simp [ev]
    rwa [heq] at h
  have haff : AffineIndependent ℝ
      ((↑) : ((Finset.univ.image ev : Finset (EuclideanSpace ℝ (Fin m)))) →
        EuclideanSpace ℝ (Fin m)) := by
    have h := hli.affineIndependent.range
    have hr : Set.range ev = ((Finset.univ.image ev : Finset (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m))) := by
      ext z
      simp
    rw [hr] at h
    exact h
  let F : Set (Finset (EuclideanSpace ℝ (Fin m))) := {f | f ⊆ Finset.univ.image ev ∧
    ∀ j j', ev j ∈ f → ev j' ∈ f →
      (eqv.symm j ∈ S ∧ (fle (eqv.symm j) (eqv.symm j') ∨ fle (eqv.symm j') (eqv.symm j)))}
  let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)) :=
    Geometry.SimplicialComplex.ofErase F
      (fun f hf => haff.mono (Finset.coe_subset.mpr hf.1))
      (fun f f' hff' hf => ⟨hff'.trans hf.1, fun j j' hj hj' => hf.2 j j' (hff' hj) (hff' hj')⟩)
      (fun f hf f' hf' => (haff.convexHull_inter hf.1 hf'.1).ge)
  have hfin : K.faces.Finite := by
    apply Set.Finite.subset ((Finset.univ.image ev).powerset.finite_toSet)
    intro f hf
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hf.1.1)
  let Φ : EuclideanSpace ℝ (Fin m) → V := fun ξ => ∑ j, ξ j • b (eqv.symm j)
  have hcoord : ∀ j : Fin m, Continuous fun ξ : EuclideanSpace ℝ (Fin m) => ξ j := by
    intro j
    fun_prop
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ (fun j _ => (hcoord j).smul continuous_const)
  -- every point of the complex gives a chain representation of its image
  have hA : ∀ ξ ∈ K.space, IsRep S b (fun t => ξ (eqv t)) (Φ ξ) := by
    intro ξ hξ
    obtain ⟨f, hf, hξf⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hξ
    have hfF : f ∈ F := hf.1
    let C : Set (EuclideanSpace ℝ (Fin m)) :=
      {η | (∀ j, 0 ≤ η j) ∧ ∑ j, η j = 1 ∧ ∀ j, η j ≠ 0 → ev j ∈ f}
    have hcomb : ∀ (η ζ : EuclideanSpace ℝ (Fin m)) (a c : ℝ) (j : Fin m),
        (a • η + c • ζ) j = a * η j + c * ζ j := fun η ζ a c j => by simp
    have hCconv : Convex ℝ C := by
      intro η hη ζ hζ a c ha hc hac
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · rw [hcomb]
        exact add_nonneg (mul_nonneg ha (hη.1 j)) (mul_nonneg hc (hζ.1 j))
      · simp_rw [hcomb]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hη.2.1, hζ.2.1]
        linarith
      · by_contra hjf
        have h1 : η j = 0 := by
          by_contra h
          exact hjf (hη.2.2 j h)
        have h2 : ζ j = 0 := by
          by_contra h
          exact hjf (hζ.2.2 j h)
        apply hj
        rw [hcomb, h1, h2]; ring
    have hfC : (f : Set (EuclideanSpace ℝ (Fin m))) ⊆ C := by
      intro z hz
      obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp (hfF.1 hz)
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · rw [hev_apply]; split_ifs <;> norm_num
      · simp_rw [hev_apply]; simp
      · rw [hev_apply] at hj
        have : j = j0 := by
          by_contra hne
          exact hj (if_neg hne)
        rw [this]; exact hz
    have hξC := convexHull_min hfC hCconv hξf
    refine ⟨fun t => hξC.1 _, ?_, ?_, fun t ht => ?_, fun t t' ht ht' => ?_⟩
    · rw [Equiv.sum_comp eqv (fun j => ξ j)]; exact hξC.2.1
    · show ∑ t, ξ (eqv t) • b t = ∑ j, ξ j • b (eqv.symm j)
      rw [← Equiv.sum_comp eqv (fun j => ξ j • b (eqv.symm j))]
      simp
    · have := (hfF.2 _ _ (hξC.2.2 _ ht) (hξC.2.2 _ ht)).1
      simpa using this
    · have := (hfF.2 _ _ (hξC.2.2 _ ht) (hξC.2.2 _ ht')).2
      simpa using this
  have hinj : ∀ ξ ∈ K.space, ∀ ξ' ∈ K.space, Φ ξ = Φ ξ' → ξ = ξ' := by
    intro ξ hξ ξ' hξ' heq
    have h1 := hA ξ hξ
    have h2 := hA ξ' hξ'
    rw [← heq] at h2
    have h3 := IsRep.unique hb _ _ _ _ h1 h2 le_rfl
    ext j
    have h4 := congrFun h3 (eqv.symm j)
    simpa using h4
  have hsurj : ∀ x ∈ P, ∃ ξ ∈ K.space, Φ ξ = x := by
    intro x hx
    obtain ⟨w, hw⟩ := exists_rep φ β hP hsat hb hS _ x hx le_rfl
    let ξ : EuclideanSpace ℝ (Fin m) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => w (eqv.symm j))
    have hξj : ∀ j, ξ j = w (eqv.symm j) := fun j => rfl
    let c : Finset (Fin m) := Finset.univ.filter (fun j => w (eqv.symm j) ≠ 0)
    have hcmem : ∀ j, j ∈ c ↔ w (eqv.symm j) ≠ 0 := fun j => by simp [c]
    let f : Finset (EuclideanSpace ℝ (Fin m)) := c.image ev
    have hfmem : ∀ j, ev j ∈ f → w (eqv.symm j) ≠ 0 := by
      intro j h
      obtain ⟨j', hj', hjj'⟩ := Finset.mem_image.mp h
      rw [← hev_inj hjj']; exact (hcmem j').mp hj'
    have hfF : f ∈ F := by
      refine ⟨Finset.image_subset_image (Finset.subset_univ _), fun j j' hj hj' => ?_⟩
      exact ⟨hw.mem _ (hfmem j hj), hw.chain _ _ (hfmem j hj) (hfmem j' hj')⟩
    have hsum1 : ∑ j, w (eqv.symm j) • ev j = ξ := by
      have h := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr ξ
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
      exact h
    have hsum2 : ∑ j ∈ c, w (eqv.symm j) • ev j = ∑ j, w (eqv.symm j) • ev j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
        have h0 : w (eqv.symm j) = 0 := by
          by_contra h
          exact hj ((hcmem j).mpr h)
        rw [h0, zero_smul])
    have hξf : ξ ∈ convexHull ℝ (f : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [← hsum1, ← hsum2]
      apply (convex_convexHull ℝ _).sum_mem
      · intro j _
        exact hw.nonneg _
      · have h5 : ∑ j ∈ c, w (eqv.symm j) = ∑ j, w (eqv.symm j) :=
          Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
            by_contra h
            exact hj ((hcmem j).mpr h))
        rw [h5, Equiv.sum_comp eqv.symm w]; exact hw.sum_one
      · intro j hj
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem ev hj))
    have hne : f ≠ ∅ := by
      intro h0
      rw [h0] at hξf
      simp at hξf
    refine ⟨ξ, Geometry.SimplicialComplex.mem_space_iff.mpr ⟨f, ⟨hfF, by simpa using hne⟩, hξf⟩,
      ?_⟩
    show ∑ j, ξ j • b (eqv.symm j) = x
    simp_rw [hξj]
    rw [Equiv.sum_comp eqv.symm (fun t => w t • b t)]
    exact hw.sum_eq
  have hcompact : IsCompact K.space := by
    have h0 : K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin m))) := rfl
    rw [h0]
    exact hfin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp hcompact
  have hmemP : ∀ ξ : K.space, Φ ξ ∈ P := fun ξ => (hA ξ ξ.2).mem_of hb hsat hSP
  let g : K.space → P := fun ξ => ⟨Φ ξ, hmemP ξ⟩
  have hgc : Continuous g := (hΦc.comp continuous_subtype_val).subtype_mk _
  have hgbij : Function.Bijective g := by
    constructor
    · intro ξ ξ' h
      have h' : Φ ξ = Φ ξ' := congrArg Subtype.val h
      exact Subtype.ext (hinj ξ ξ.2 ξ' ξ'.2 h')
    · rintro ⟨x, hx⟩
      obtain ⟨ξ, hξ, hξx⟩ := hsurj x hx
      exact ⟨⟨ξ, hξ⟩, Subtype.ext hξx⟩
  exact ⟨m, K, hfin, ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgbij) hgc⟩⟩

/-- If the open set `D` is a union of cells and contains the frontier of the open set `Ω`, then
`closure Ω \ D` is a union of cells (a cell is convex, hence connected, and cannot cross the
frontier). -/
lemma saturated_closure_diff (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) {Ω D : Set V} (hΩ : IsOpen Ω)
    (hD : ∀ x y, sgn φ β y = sgn φ β x → x ∈ D → y ∈ D) (hfr : frontier Ω ⊆ D) :
    ∀ x ∈ closure Ω \ D, ∀ y, sgn φ β y = sgn φ β x → y ∈ closure Ω \ D := by
  rintro x ⟨hxc, hxD⟩ y hy
  have hyD : y ∉ D := fun h => hxD (hD y x hy.symm h)
  refine ⟨?_, hyD⟩
  have hxΩ : x ∈ Ω := by
    by_contra h
    exact hxD (hfr (by rw [hΩ.frontier_eq]; exact ⟨hxc, h⟩))
  have hseg : segment ℝ x y ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro z hz
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
    have hsz : sgn φ β (a • x + c • y) = sgn φ β x := by
      rcases hc.eq_or_lt with h0 | h0
      · have h1 : a = 1 := by linarith
        rw [← h0, h1]; simp
      · have ha' : a = 1 - c := by linarith
        rw [ha']
        exact sgn_segment φ β (fle_refl _) hy h0 (by linarith)
    have hzD : a • x + c • y ∉ D := fun h => hxD (hD _ x hsz.symm h)
    by_cases hzc : a • x + c • y ∈ closure Ω
    · left
      by_contra hzΩ
      exact hzD (hfr (by rw [hΩ.frontier_eq]; exact ⟨hzc, hzΩ⟩))
    · right; exact hzc
  have hpre : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have hsub := hpre.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hseg ⟨x, left_mem_segment ℝ x y, hxΩ⟩
  exact subset_closure (hsub (right_mem_segment ℝ x y))

/-- **Reduction of the main theorem to the bite construction.**  If the frontier of the bounded
open set `Ω` is covered by an open union of cells `D` of a finite hyperplane arrangement and
`closure Ω` is homeomorphic to `closure Ω \ D`, then `closure Ω` is homeomorphic to the space
of a finite simplicial complex. -/
theorem triangulation_of_bites {Ω : Set V} (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    [ProperSpace V]
    (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) (D : Set V)
    (hDo : IsOpen D) (hD : ∀ x y, sgn φ β y = sgn φ β x → x ∈ D → y ∈ D)
    (hfr : frontier Ω ⊆ D) (hom : Nonempty (closure Ω ≃ₜ ↥(closure Ω \ D))) :
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ Nonempty (K.space ≃ₜ closure Ω) := by
  have hcomp : IsCompact (closure Ω \ D) := hb.isCompact_closure.diff hDo
  obtain ⟨m, K, hfin, ⟨h⟩⟩ := exists_complex_of_saturated φ β hcomp
    (saturated_closure_diff φ β hΩ hD hfr)
  obtain ⟨h'⟩ := hom
  exact ⟨m, K, hfin, ⟨h.trans h'.symm⟩⟩

/-- composing the one-bite homeomorphisms -/
lemma homeo_bites {W : Type*} [TopologicalSpace W] {A : Set W} (D : ℕ → Set W) (M : ℕ)
    (hstep : ∀ k < M, Nonempty (↥(A \ ⋃ j ∈ Finset.range k, D j) ≃ₜ
      ↥((A \ ⋃ j ∈ Finset.range k, D j) \ D k))) :
    Nonempty (A ≃ₜ ↥(A \ ⋃ j ∈ Finset.range M, D j)) := by
  induction M with
  | zero =>
    exact ⟨Homeomorph.setCongr (by simp)⟩
  | succ M ih =>
    obtain ⟨f⟩ := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    obtain ⟨g⟩ := hstep M (Nat.lt_succ_self M)
    have heq : (A \ ⋃ j ∈ Finset.range M, D j) \ D M = A \ ⋃ j ∈ Finset.range (M + 1), D j := by
      ext x
      simp only [Set.mem_diff, Set.mem_iUnion, Finset.mem_range, not_exists, exists_prop, not_and]
      constructor
      · rintro ⟨⟨hA, h1⟩, h2⟩
        refine ⟨hA, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h1 j h
        · rw [h]; exact h2
      · rintro ⟨hA, h1⟩
        exact ⟨⟨hA, fun j hj => h1 j (Nat.lt_succ_of_lt hj)⟩, h1 M (Nat.lt_succ_self M)⟩
    exact ⟨(f.trans g).trans (Homeomorph.setCongr heq)⟩

/-- **Reduction of the main theorem to a family of bites.**  It remains to produce bites
`D 0, …, D (M-1)` (open unions of cells of one finite arrangement) covering the frontier such that
removing `D k` from `closure Ω \ (D 0 ∪ … ∪ D (k-1))` does not change the homeomorphism type
(`shear_homeomorph` is the tool for that). -/
theorem main_of_bite_family {Ω : Set V} [ProperSpace V] (hb : Bornology.IsBounded Ω)
    (hΩ : IsOpen Ω) (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) (D : ℕ → Set V) (M : ℕ)
    (hDo : ∀ k < M, IsOpen (D k))
    (hD : ∀ k < M, ∀ x y, sgn φ β y = sgn φ β x → x ∈ D k → y ∈ D k)
    (hfr : frontier Ω ⊆ ⋃ j ∈ Finset.range M, D j)
    (hstep : ∀ k < M, Nonempty (↥(closure Ω \ ⋃ j ∈ Finset.range k, D j) ≃ₜ
      ↥((closure Ω \ ⋃ j ∈ Finset.range k, D j) \ D k))) :
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ Nonempty (K.space ≃ₜ closure Ω) := by
  refine triangulation_of_bites hb hΩ φ β (⋃ j ∈ Finset.range M, D j) ?_ ?_ hfr
    (homeo_bites D M hstep)
  · exact isOpen_biUnion (fun j hj => hDo j (Finset.mem_range.mp hj))
  · intro x y hxy hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hD j (Finset.mem_range.mp hj) x y hxy hxj⟩

end arrangement

/-! ### The abstract one-bite lemma (vertical shear) -/

section shear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Abstract one-bite lemma (vertical shear).**  `B` compact, `v` a direction, `h` a height
function along `v`, `c` and `G` constant on `v`-lines (`c` = lower boundary of the bite,
`G` = boundary height of `B`).  If on the lines through the `η₁`-shadow `{c < η₁}` the set `B` is
the subgraph `{h ≤ G}` (for heights in `(G - d, η)`), `G < η₁`, `G - c < d`, `η₁ + d ≤ η`, and the
part of the bite outside the shadow misses `B`, then `B` is homeomorphic to `B` minus the bite
`{c < h < η}`. -/
theorem shear_homeomorph {B : Set V} (hB : IsCompact B) (v : V) (h c G : V → ℝ) (η η₁ d : ℝ)
    (hh : Continuous h) (hhv : ∀ (z : V) (t : ℝ), h (z + t • v) = h z + t)
    (hc : Continuous c) (hcv : ∀ (z : V) (t : ℝ), c (z + t • v) = c z)
    (hGv : ∀ (z : V) (t : ℝ), G (z + t • v) = G z) (hGc : ContinuousOn G {z | c z < η₁})
    (hd : 0 < d) (hη : η₁ + d ≤ η)
    (hG1 : ∀ z, c z < η₁ → G z < η₁) (hG2 : ∀ z, c z < η₁ → G z - c z < d)
    (hLG : ∀ z, c z < η₁ → G z - d < h z → h z < η → (z ∈ B ↔ h z ≤ G z))
    (hTOP : ∀ z ∈ B, η₁ ≤ c z → ¬ (c z < h z ∧ h z < η)) :
    Nonempty (B ≃ₜ ↥(B \ {z | c z < h z ∧ h z < η})) := by
  classical
  set m : V → ℝ := fun z => max 0 (min (G z) η₁ - c z) with hm
  set lam : V → ℝ := fun z => max 0 (1 - |h z - G z| / d) with hlam
  set Ψ : V → V := fun z => z - (m z * lam z) • v with hΨ
  have hdne : d ≠ 0 := hd.ne'
  have hm0 : ∀ z, 0 ≤ m z := fun z => le_max_left _ _
  have hl0 : ∀ z, 0 ≤ lam z := fun z => le_max_left _ _
  have hl1 : ∀ z, lam z ≤ 1 := by
    intro z
    apply max_le zero_le_one
    have : 0 ≤ |h z - G z| / d := div_nonneg (abs_nonneg _) hd.le
    linarith
  have hmpos : ∀ z, 0 < m z → c z < η₁ ∧ m z = G z - c z ∧ G z - c z < d := by
    intro z hz
    have h1 : 0 < min (G z) η₁ - c z := by
      by_contra hneg
      have h0 : m z = 0 := max_eq_left (not_lt.mp hneg)
      linarith
    have h2 : c z < η₁ := by
      have := min_le_right (G z) η₁
      linarith
    have h3 : min (G z) η₁ = G z := min_eq_left (hG1 z h2).le
    refine ⟨h2, ?_, hG2 z h2⟩
    show max 0 (min (G z) η₁ - c z) = G z - c z
    rw [max_eq_right h1.le, h3]
  have hmv : ∀ (z : V) (t : ℝ), m (z + t • v) = m z := by
    intro z t
    show max 0 (min (G (z + t • v)) η₁ - c (z + t • v)) = max 0 (min (G z) η₁ - c z)
    rw [hGv, hcv]
  have hΨeq : ∀ z, Ψ z = z + (-(m z * lam z)) • v := by
    intro z
    show z - (m z * lam z) • v = z + (-(m z * lam z)) • v
    rw [neg_smul, sub_eq_add_neg]
  -- continuity of the shear
  have hμc : Continuous (fun z => m z * lam z) := by
    rw [continuous_iff_continuousAt]
    intro z0
    by_cases hz0 : c z0 < η₁
    · have hopen : IsOpen {z | c z < η₁} := isOpen_lt hc continuous_const
      have hon : ContinuousOn (fun z => m z * lam z) {z | c z < η₁} := by
        have hmax : Continuous (fun x : ℝ => max 0 x) := continuous_const.max continuous_id
        have hmin : Continuous (fun x : ℝ => min x η₁) := continuous_id.min continuous_const
        have hφ : Continuous (fun x : ℝ => max 0 (1 - |x| / d)) :=
          continuous_const.max (continuous_const.sub (continuous_abs.div_const d))
        have h1 : ContinuousOn (fun z => m z) {z | c z < η₁} :=
          hmax.comp_continuousOn ((hmin.comp_continuousOn hGc).sub hc.continuousOn)
        have h2 : ContinuousOn (fun z => lam z) {z | c z < η₁} :=
          hφ.comp_continuousOn (hh.continuousOn.sub hGc)
        exact h1.mul h2
      exact hon.continuousAt (hopen.mem_nhds hz0)
    · have hz0' : η₁ ≤ c z0 := not_lt.mp hz0
      have hval : m z0 * lam z0 = 0 := by
        have h0 : m z0 = 0 := by
          apply max_eq_left
          have := min_le_right (G z0) η₁
          linarith
        rw [h0, zero_mul]
      have hbound : ∀ z, m z * lam z ≤ max 0 (η₁ - c z) := by
        intro z
        have h1 : m z ≤ max 0 (η₁ - c z) := by
          apply max_le_max le_rfl
          have := min_le_right (G z) η₁
          linarith
        calc m z * lam z ≤ m z * 1 := mul_le_mul_of_nonneg_left (hl1 z) (hm0 z)
          _ = m z := mul_one _
          _ ≤ _ := h1
      have hg : Filter.Tendsto (fun z => max 0 (η₁ - c z)) (nhds z0) (nhds 0) := by
        have hcont : Continuous (fun z => max 0 (η₁ - c z)) :=
          continuous_const.max (continuous_const.sub hc)
        have h1 := hcont.tendsto z0
        have h0 : max 0 (η₁ - c z0) = 0 := max_eq_left (by linarith)
        rwa [h0] at h1
      show Filter.Tendsto (fun z => m z * lam z) (nhds z0) (nhds (m z0 * lam z0))
      rw [hval]
      exact squeeze_zero (fun z => mul_nonneg (hm0 z) (hl0 z)) hbound hg
  have hΨc : Continuous Ψ := continuous_id.sub (hμc.smul continuous_const)
  -- a point that is really moved lies on a shadow line, strictly less than `d` from the graph
  have hmoved : ∀ z, m z * lam z ≠ 0 →
      0 < m z ∧ c z < η₁ ∧ m z = G z - c z ∧ G z - c z < d ∧ G z - d < h z ∧ h z < η := by
    intro z hμ
    have hmz : 0 < m z := lt_of_le_of_ne (hm0 z) (fun h0 => hμ (by rw [← h0, zero_mul]))
    have hlz : 0 < lam z := lt_of_le_of_ne (hl0 z) (fun h0 => hμ (by rw [← h0, mul_zero]))
    obtain ⟨hcz, hmeq, hmd⟩ := hmpos z hmz
    have habs : |h z - G z| < d := by
      by_contra hge
      have h0 : lam z = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div hd]
        exact not_lt.mp hge
      linarith
    have hGlt := hG1 z hcz
    exact ⟨hmz, hcz, hmeq, hmd, by have := (abs_lt.mp habs).1; linarith,
      by have := (abs_lt.mp habs).2; linarith⟩
  -- the shear maps `B` into `B` minus the bite
  have hmaps : ∀ z ∈ B, Ψ z ∈ B \ {z | c z < h z ∧ h z < η} := by
    intro z hz
    by_cases hμ : m z * lam z = 0
    · have hΨz : Ψ z = z := by rw [hΨeq, hμ]; simp
      rw [hΨz]
      refine ⟨hz, ?_⟩
      rintro ⟨h1, h2⟩
      by_cases hcz : c z < η₁
      · have h3 : G z - d < h z := by have := hG2 z hcz; linarith
        have h4 : h z ≤ G z := (hLG z hcz h3 h2).mp hz
        have h5 : 0 < m z := by
          show 0 < max 0 (min (G z) η₁ - c z)
          rw [min_eq_left (hG1 z hcz).le]
          exact lt_max_of_lt_right (by linarith)
        have h6 : 0 < lam z := by
          show 0 < max 0 (1 - |h z - G z| / d)
          apply lt_max_of_lt_right
          rw [abs_of_nonpos (by linarith), sub_pos, div_lt_one hd]
          have := hG2 z hcz
          linarith
        exact absurd hμ (mul_pos h5 h6).ne'
      · exact hTOP z hz (not_lt.mp hcz) ⟨h1, h2⟩
    · obtain ⟨hmz, hcz, hmeq, hmd, h3, h3'⟩ := hmoved z hμ
      have h4 : h z ≤ G z := (hLG z hcz h3 h3').mp hz
      have hlam_eq : lam z = 1 - (G z - h z) / d := by
        show max 0 (1 - |h z - G z| / d) = _
        rw [abs_of_nonpos (by linarith), neg_sub]
        apply max_eq_right
        rw [sub_nonneg, div_le_one hd]; linarith
      have hhΨ : h (Ψ z) = h z - m z * lam z := by rw [hΨeq, hhv]; ring
      have hcΨ : c (Ψ z) = c z := by rw [hΨeq, hcv]
      have hGΨ : G (Ψ z) = G z := by rw [hΨeq, hGv]
      have hu0 : 0 ≤ G z - h z := by linarith
      have hud : G z - h z < d := by linarith
      have hfrac : 0 < 1 - (G z - h z) / d := by rw [sub_pos, div_lt_one hd]; exact hud
      have hfrac1 : 1 - (G z - h z) / d ≤ 1 := by
        have : 0 ≤ (G z - h z) / d := div_nonneg hu0 hd.le
        linarith
      have hval : h (Ψ z) = h z - (G z - c z) * (1 - (G z - h z) / d) := by
        rw [hhΨ, hmeq, hlam_eq]
      have hmm0 : 0 < G z - c z := by rw [← hmeq]; exact hmz
      have hlow : G z - d < h (Ψ z) := by
        rw [hval]
        have h7 : (G z - c z) * (1 - (G z - h z) / d) < d * (1 - (G z - h z) / d) :=
          mul_lt_mul_of_pos_right hmd hfrac
        have h8 : d * (1 - (G z - h z) / d) = d - (G z - h z) := by field_simp
        linarith
      have hup : h (Ψ z) ≤ c z := by
        rw [hval]
        have h9 : (G z - c z) * ((G z - h z) / d) ≤ G z - h z := by
          have h10 : (G z - c z) * ((G z - h z) / d) = (G z - h z) * ((G z - c z) / d) := by ring
          rw [h10]
          have h11 : (G z - c z) / d ≤ 1 := by rw [div_le_one hd]; exact hmd.le
          nlinarith
        nlinarith
      have hupG : h (Ψ z) ≤ G z := by
        rw [hval]
        have h11 : 0 ≤ (G z - c z) * (1 - (G z - h z) / d) := mul_nonneg hmm0.le hfrac.le
        linarith
      have hGlt := hG1 z hcz
      refine ⟨?_, ?_⟩
      · rw [hLG (Ψ z) (by rw [hcΨ]; exact hcz) (by rw [hGΨ]; exact hlow)
          (lt_of_le_of_lt hupG (by linarith)), hGΨ]
        exact hupG
      · rintro ⟨h1, _⟩
        rw [hcΨ] at h1
        linarith
  -- injectivity
  have hinj : ∀ z₁ z₂, Ψ z₁ = Ψ z₂ → z₁ = z₂ := by
    intro z₁ z₂ heq
    have h1 : z₁ = z₂ + (m z₁ * lam z₁ - m z₂ * lam z₂) • v := by
      have h0 : z₁ - (m z₁ * lam z₁) • v = z₂ - (m z₂ * lam z₂) • v := heq
      have h' : z₁ = z₂ - (m z₂ * lam z₂) • v + (m z₁ * lam z₁) • v := by rw [← h0]; abel
      calc z₁ = z₂ - (m z₂ * lam z₂) • v + (m z₁ * lam z₁) • v := h'
        _ = z₂ + (m z₁ * lam z₁ - m z₂ * lam z₂) • v := by rw [sub_smul]; abel
    have hm12 : m z₁ = m z₂ := by rw [h1, hmv]
    have hG12 : G z₁ = G z₂ := by rw [h1, hGv]
    have hh12 : h z₁ = h z₂ + (m z₁ * lam z₁ - m z₂ * lam z₂) := by
      conv_lhs => rw [h1]
      rw [hhv]
    set a := m z₁ * lam z₁ - m z₂ * lam z₂ with ha
    have hlip : |lam z₁ - lam z₂| ≤ |a| / d := by
      show |max 0 (1 - |h z₁ - G z₁| / d) - max 0 (1 - |h z₂ - G z₂| / d)| ≤ |a| / d
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [hG12, hh12]
      have h2 : (1 - |h z₂ + a - G z₂| / d) - (1 - |h z₂ - G z₂| / d)
          = (|h z₂ - G z₂| - |h z₂ + a - G z₂|) / d := by ring
      rw [h2, abs_div, abs_of_pos hd]
      apply div_le_div_of_nonneg_right _ hd.le
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      have h3 : h z₂ - G z₂ - (h z₂ + a - G z₂) = -a := by ring
      rw [h3, abs_neg]
    suffices ha0 : a = 0 by rw [h1, ha0, zero_smul, add_zero]
    by_contra hane
    have ha' : a = m z₂ * (lam z₁ - lam z₂) := by rw [ha, hm12]; ring
    have hle : |a| ≤ m z₂ * (|a| / d) := by
      calc |a| = |m z₂ * (lam z₁ - lam z₂)| := by rw [← ha']
        _ = m z₂ * |lam z₁ - lam z₂| := by rw [abs_mul, abs_of_nonneg (hm0 z₂)]
        _ ≤ m z₂ * (|a| / d) := mul_le_mul_of_nonneg_left hlip (hm0 z₂)
    have hmd : m z₂ < d := by
      rcases (hm0 z₂).eq_or_lt with h0 | h0
      · rw [← h0]; exact hd
      · obtain ⟨_, hmeq, hlt⟩ := hmpos z₂ h0
        rw [hmeq]; exact hlt
    have hapos : 0 < |a| := abs_pos.mpr hane
    have hlt : m z₂ * (|a| / d) < |a| := by
      have h4 : m z₂ * (|a| / d) = |a| * (m z₂ / d) := by ring
      rw [h4]
      have h5 : m z₂ / d < 1 := by rw [div_lt_one hd]; exact hmd
      nlinarith
    linarith
  -- surjectivity (explicit preimage)
  have hsurj : ∀ z' ∈ B \ {z | c z < h z ∧ h z < η}, ∃ z ∈ B, Ψ z = z' := by
    rintro z' ⟨hz'B, hz'D⟩
    by_cases hμ : m z' * lam z' = 0
    · exact ⟨z', hz'B, by rw [hΨeq, hμ]; simp⟩
    · obtain ⟨hmz, hcz, hmeq, hmd, h3, h3'⟩ := hmoved z' hμ
      have hGlt := hG1 z' hcz
      have h4 : h z' ≤ G z' := (hLG z' hcz h3 h3').mp hz'B
      have h5 : h z' ≤ c z' := by
        by_contra hlt
        exact hz'D ⟨not_le.mp hlt, h3'⟩
      have hmm0 : 0 < G z' - c z' := by rw [← hmeq]; exact hmz
      have hdm : 0 < d - (G z' - c z') := by linarith
      have hdmne : d - (G z' - c z') ≠ 0 := hdm.ne'
      set u := (c z' - h z') * d / (d - (G z' - c z')) with hu
      have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hd.le) hdm.le
      have hud : u < d := by
        rw [hu, div_lt_iff₀ hdm]
        nlinarith
      set z := z' + (G z' - u - h z') • v with hz
      have hhz : h z = G z' - u := by rw [hz, hhv]; ring
      have hcz' : c z = c z' := by rw [hz, hcv]
      have hGz : G z = G z' := by rw [hz, hGv]
      have hmz' : m z = m z' := by rw [hz, hmv]
      have hzB : z ∈ B := by
        rw [hLG z (by rw [hcz']; exact hcz) (by rw [hGz, hhz]; linarith) (by rw [hhz]; linarith),
          hhz, hGz]
        linarith
      refine ⟨z, hzB, ?_⟩
      have hlam_eq : lam z = 1 - u / d := by
        show max 0 (1 - |h z - G z| / d) = _
        rw [hhz, hGz]
        have h6 : G z' - u - G z' = -u := by ring
        rw [h6, abs_neg, abs_of_nonneg hu0]
        apply max_eq_right
        rw [sub_nonneg, div_le_one hd]; exact hud.le
      have hcoef : G z' - u - h z' + -((G z' - c z') * (1 - u / d)) = 0 := by
        rw [hu]
        field_simp
        ring
      rw [hΨeq, hmz', hmeq, hlam_eq, hz, add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let g : B → ↥(B \ {z | c z < h z ∧ h z < η}) := fun z => ⟨Ψ z, hmaps z z.2⟩
  have hgc : Continuous g := (hΨc.comp continuous_subtype_val).subtype_mk _
  have hgbij : Function.Bijective g := by
    constructor
    · intro z z' hzz'
      exact Subtype.ext (hinj z z' (congrArg Subtype.val hzz'))
    · rintro ⟨z', hz'⟩
      obtain ⟨z, hz, hzz'⟩ := hsurj z' hz'
      exact ⟨⟨z, hz⟩, Subtype.ext hzz'⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgbij) hgc⟩

end shear

/-! ### The graph lemma: a cone-monotone closed set is locally a Lipschitz subgraph -/

section graph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Graph lemma.**  Let `B` be closed, `v` a direction with height function `h`, `Sh` a union of
`v`-lines.  If the points of `Sh` at height `a` are in `B` and `B ∩ Sh` (heights in `[a, b]`) is
stable under moving into the downward cone of slope `L` around `-v`, then on the lines of `Sh`
the set `B` is, for heights in `[a, b]`, the subgraph `{h ≤ G}` of a function `G` which is
constant on `v`-lines and `L`-Lipschitz in the transversal variable `z - h z • v`. -/
theorem graph_of_monotone {B : Set V} (hB : IsClosed B) (v : V) (h : V → ℝ)
    (hhv : ∀ (z : V) (t : ℝ), h (z + t • v) = h z + t)
    (Sh : Set V) (hSh : ∀ z ∈ Sh, ∀ t : ℝ, z + t • v ∈ Sh) (a b L : ℝ) (hab : a ≤ b)
    (hL : 0 ≤ L) (hbot : ∀ z ∈ Sh, h z = a → z ∈ B)
    (hcone : ∀ z ∈ Sh, z ∈ B → h z ≤ b → ∀ z' ∈ Sh, a ≤ h z' →
      h z' + L * ‖(z' - h z' • v) - (z - h z • v)‖ ≤ h z → z' ∈ B) :
    ∃ G : V → ℝ, (∀ (z : V) (t : ℝ), G (z + t • v) = G z) ∧
      (∀ z ∈ Sh, ∀ z' ∈ Sh, G z - L * ‖(z - h z • v) - (z' - h z' • v)‖ ≤ G z') ∧
      (∀ z ∈ Sh, a ≤ G z ∧ G z ≤ b) ∧
      (∀ z ∈ Sh, a ≤ h z → h z ≤ b → (z ∈ B ↔ h z ≤ G z)) := by
  classical
  have hπ : ∀ (z : V) (t : ℝ), (z + t • v) - h (z + t • v) • v = z - h z • v := by
    intro z t
    rw [hhv, add_smul]; abel
  have hrew : ∀ (z : V) (s : ℝ), (z - h z • v) + s • v = z + (s - h z) • v := by
    intro z s
    rw [sub_smul]; abel
  have hhπ : ∀ (z : V) (s : ℝ), h ((z - h z • v) + s • v) = s := by
    intro z s
    rw [hrew, hhv]; ring
  have hSh' : ∀ z ∈ Sh, ∀ s : ℝ, (z - h z • v) + s • v ∈ Sh := by
    intro z hz s
    rw [hrew]; exact hSh z hz _
  let S : V → Set ℝ := fun z => {s | a ≤ s ∧ s ≤ b ∧ (z - h z • v) + s • v ∈ B}
  have hSa : ∀ z ∈ Sh, a ∈ S z := fun z hz =>
    ⟨le_rfl, hab, hbot _ (hSh' z hz a) (hhπ z a)⟩
  have hSbdd : ∀ z, BddAbove (S z) := fun z => ⟨b, fun s hs => hs.2.1⟩
  have hSclosed : ∀ z, IsClosed (S z) := by
    intro z
    have h1 : S z = Icc a b ∩ (fun s : ℝ => (z - h z • v) + s • v) ⁻¹' B := by
      ext s
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
    rw [h1]
    exact isClosed_Icc.inter (hB.preimage (by fun_prop))
  have hGmem : ∀ z ∈ Sh, sSup (S z) ∈ S z := fun z hz =>
    (hSclosed z).csSup_mem ⟨a, hSa z hz⟩ (hSbdd z)
  have hdown : ∀ z ∈ Sh, ∀ s ∈ S z, ∀ s', a ≤ s' → s' ≤ s → s' ∈ S z := by
    intro z hz s hs s' has' hs's
    refine ⟨has', hs's.trans hs.2.1, ?_⟩
    apply hcone _ (hSh' z hz s) hs.2.2 (by rw [hhπ]; exact hs.2.1) _ (hSh' z hz s')
      (by rw [hhπ]; exact has')
    rw [hhπ, hhπ, add_sub_cancel_right, add_sub_cancel_right, sub_self, norm_zero, mul_zero,
      add_zero]
    exact hs's
  refine ⟨fun z => sSup (S z), ?_, ?_, ?_, ?_⟩
  · intro z t
    have h1 : S (z + t • v) = S z := by
      show {s | a ≤ s ∧ s ≤ b ∧ ((z + t • v) - h (z + t • v) • v) + s • v ∈ B}
        = {s | a ≤ s ∧ s ≤ b ∧ (z - h z • v) + s • v ∈ B}
      rw [hπ]
    show sSup (S (z + t • v)) = sSup (S z)
    rw [h1]
  · intro z hz z' hz'
    show sSup (S z) - L * ‖(z - h z • v) - (z' - h z' • v)‖ ≤ sSup (S z')
    have hnn : 0 ≤ L * ‖(z - h z • v) - (z' - h z' • v)‖ := mul_nonneg hL (norm_nonneg _)
    by_cases hsa : sSup (S z) - L * ‖(z - h z • v) - (z' - h z' • v)‖ < a
    · have := (hGmem z' hz').1
      linarith
    · have hG := hGmem z hz
      have hs_mem : sSup (S z) - L * ‖(z - h z • v) - (z' - h z' • v)‖ ∈ S z' := by
        refine ⟨not_lt.mp hsa, by have := hG.2.1; linarith, ?_⟩
        apply hcone _ (hSh' z hz (sSup (S z))) hG.2.2 (by rw [hhπ]; exact hG.2.1) _
          (hSh' z' hz' _) (by rw [hhπ]; exact not_lt.mp hsa)
        rw [hhπ, hhπ, add_sub_cancel_right, add_sub_cancel_right, norm_sub_rev]
        linarith
      exact le_csSup (hSbdd z') hs_mem
  · intro z hz
    exact ⟨(hGmem z hz).1, (hGmem z hz).2.1⟩
  · intro z hz ha hb'
    have hz_eq : (z - h z • v) + h z • v = z := by abel
    constructor
    · intro hzB
      exact le_csSup (hSbdd z) ⟨ha, hb', by rw [hz_eq]; exact hzB⟩
    · intro hle
      have h1 := (hdown z hz _ (hGmem z hz) (h z) ha hle).2.2
      rwa [hz_eq] at h1

end graph

section graph2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- the transversal Lipschitz bound of `graph_of_monotone` gives continuity on the shadow -/
lemma continuousOn_of_transversal_lip {G h : V → ℝ} {v : V} {Sh : Set V} {L : ℝ}
    (hh : Continuous h)
    (hlip : ∀ z ∈ Sh, ∀ z' ∈ Sh, G z - L * ‖(z - h z • v) - (z' - h z' • v)‖ ≤ G z') :
    ContinuousOn G Sh := by
  intro z0 hz0
  have hπ : Continuous (fun z : V => L * ‖(z - h z • v) - (z0 - h z0 • v)‖) := by fun_prop
  have h0 : Filter.Tendsto (fun z : V => L * ‖(z - h z • v) - (z0 - h z0 • v)‖)
      (nhdsWithin z0 Sh) (nhds 0) := by
    have h1 := (hπ.tendsto z0).mono_left (nhdsWithin_le_nhds (s := Sh))
    simpa using h1
  show Filter.Tendsto G (nhdsWithin z0 Sh) (nhds (G z0))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun z => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun z hz => ?_) h0
  rw [Real.dist_eq, abs_le]
  have h1 := hlip z hz z0 hz0
  have h2 := hlip z0 hz0 z hz
  rw [norm_sub_rev] at h2
  constructor <;> linarith

end graph2

/-! ### Sets cut out by strict inequalities are open unions of cells -/

section cells

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- a set cut out by strict inequalities of some of the functionals is a union of cells -/
lemma bite_saturated (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) (J : Set ι) :
    ∀ x y, sgn φ β y = sgn φ β x → x ∈ {y : V | ∀ i ∈ J, φ i y - β i < 0} →
      y ∈ {y : V | ∀ i ∈ J, φ i y - β i < 0} := by
  intro x y hxy hx i hi
  have h1 : SignType.sign (φ i x - β i) = -1 := sign_eq_neg_one_iff.mpr (hx i hi)
  have h2 : SignType.sign (φ i y - β i) = -1 := by
    rw [← h1]; exact congrFun hxy i
  exact sign_eq_neg_one_iff.mp h2

/-- such a set is open -/
lemma bite_isOpen (φ : ι → V →L[ℝ] ℝ) (β : ι → ℝ) (J : Set ι) :
    IsOpen {y : V | ∀ i ∈ J, φ i y - β i < 0} := by
  have h1 : {y : V | ∀ i ∈ J, φ i y - β i < 0} = ⋂ i ∈ J, {y | φ i y - β i < 0} := by
    ext y
    simp
  rw [h1]
  exact (Set.toFinite J).isOpen_biInter (fun i _ => isOpen_lt (by fun_prop) continuous_const)

end cells

/-! ### One bite: the geometric interface -/

section bitestep

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **One bite, geometric form** (`graph_of_monotone` + `shear_homeomorph`).  `B` compact, `v` a
direction with height `h`, `c ≥ 0` constant on `v`-lines (lower boundary of the bite).  If, on
the lines through the shadow `{c < η₁}`: the points at heights in `[a, a + η₁]` are in `B`,
`B` is stable under moving into the downward cone of slope `L` (heights in `[a, 2η₁]`), and no
point of `B` lies in the bite at a height in `[η₁, 2η₁]`, then `B` is homeomorphic to `B` minus
the bite `{c < h < 2η₁}`. -/
theorem bite_step {B : Set V} (hB : IsCompact B) (v : V) (h c : V → ℝ)
    (hh : Continuous h) (hhv : ∀ (z : V) (t : ℝ), h (z + t • v) = h z + t)
    (hc : Continuous c) (hcv : ∀ (z : V) (t : ℝ), c (z + t • v) = c z) (hc0 : ∀ z, 0 ≤ c z)
    (a η₁ L : ℝ) (ha : a ≤ 0) (hη₁ : 0 < η₁) (hL : 0 ≤ L)
    (hdeep : ∀ z, c z < η₁ → a ≤ h z → h z ≤ a + η₁ → z ∈ B)
    (hcone : ∀ z ∈ {z | c z < η₁}, z ∈ B → h z ≤ 2 * η₁ → ∀ z' ∈ {z | c z < η₁}, a ≤ h z' →
      h z' + L * ‖(z' - h z' • v) - (z - h z • v)‖ ≤ h z → z' ∈ B)
    (htop : ∀ z ∈ B, η₁ ≤ h z → h z ≤ 2 * η₁ → c z < h z → False) :
    Nonempty (B ≃ₜ ↥(B \ {z | c z < h z ∧ h z < 2 * η₁})) := by
  have hSh : ∀ z ∈ {z | c z < η₁}, ∀ t : ℝ, z + t • v ∈ {z | c z < η₁} := by
    intro z hz t
    show c (z + t • v) < η₁
    rw [hcv]; exact hz
  obtain ⟨G, hGv, hlip, hGb, hLG⟩ := graph_of_monotone hB.isClosed v h hhv {z | c z < η₁} hSh a
    (2 * η₁) L (by linarith) hL (fun z hz hza => hdeep z hz hza.ge (by linarith)) hcone
  have hGlow : ∀ z, c z < η₁ → a + η₁ ≤ G z := by
    intro z hz
    have h1 : h (z + (a + η₁ - h z) • v) = a + η₁ := by rw [hhv]; ring
    have h2 : c (z + (a + η₁ - h z) • v) < η₁ := by rw [hcv]; exact hz
    have h3 : z + (a + η₁ - h z) • v ∈ B := hdeep _ h2 (by rw [h1]; linarith) (by rw [h1])
    have h4 := (hLG _ h2 (by rw [h1]; linarith) (by rw [h1]; linarith)).mp h3
    rwa [h1, hGv] at h4
  have hG1 : ∀ z, c z < η₁ → G z < η₁ := by
    intro z hz
    by_contra hge
    have hge' : η₁ ≤ G z := not_lt.mp hge
    have h1 : h (z + (G z - h z) • v) = G z := by rw [hhv]; ring
    have h2 : c (z + (G z - h z) • v) < η₁ := by rw [hcv]; exact hz
    have hb := hGb z hz
    have h3 : z + (G z - h z) • v ∈ B :=
      (hLG _ h2 (by rw [h1]; exact hb.1) (by rw [h1]; exact hb.2)).mpr (by rw [h1, hGv])
    exact htop _ h3 (by rw [h1]; exact hge') (by rw [h1]; exact hb.2)
      (by rw [h1, hcv]; exact lt_of_lt_of_le hz hge')
  refine shear_homeomorph hB v h c G (2 * η₁) η₁ η₁ hh hhv hc hcv hGv
    (continuousOn_of_transversal_lip hh hlip) hη₁ (by linarith) hG1
    (fun z hz => by have := hG1 z hz; have := hc0 z; linarith) ?_ ?_
  · intro z hz h1 h2
    exact hLG z hz (by have := hGlow z hz; linarith) h2.le
  · rintro z hz hcz ⟨h1, h2⟩
    exact htop z hz (by linarith) h2.le h1

end bitestep

end MO197950

namespace MO197950
open Set

/-! ### Geometry of one bite -/

section bitegeom

variable {n : ℕ}

/-- the height functional of the axis `w`: `Hf w y = ⟪w, y⟫ / ‖w‖²` -/
noncomputable def Hf (w : E n) : E n →L[ℝ] ℝ := (‖w‖ ^ 2)⁻¹ • innerSL ℝ w

lemma Hf_apply (w y : E n) : Hf w y = (‖w‖ ^ 2)⁻¹ * inner ℝ w y := by
  simp [Hf, innerSL_apply_apply]

lemma Hf_self {w : E n} (hw : w ≠ 0) : Hf w w = 1 := by
  have h : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [Hf_apply, real_inner_self_eq_norm_sq, inv_mul_cancel₀ h]

lemma abs_Hf_mul_le {w : E n} (hw : w ≠ 0) (y : E n) : |Hf w y| * ‖w‖ ≤ ‖y‖ := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := abs_real_inner_le_norm w y
  have h2 : |Hf w y| * ‖w‖ = |inner ℝ w y| / ‖w‖ := by
    rw [Hf_apply, abs_mul, abs_inv, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖w‖ ^ 2)]
    field_simp
  rw [h2, div_le_iff₀ h0]
  linarith

lemma abs_Hf_le {w : E n} {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ ‖w‖) (y : E n) :
    |Hf w y| ≤ ‖y‖ / δ := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have h1 := abs_Hf_mul_le hw0 y
  rw [le_div_iff₀ hδ]
  have h2 : |Hf w y| * δ ≤ |Hf w y| * ‖w‖ := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  linarith

/-- the projection along `w` onto `w^⊥` -/
noncomputable def prj (w y : E n) : E n := y - Hf w y • w

lemma prj_add (w y y' : E n) : prj w (y + y') = prj w y + prj w y' := by
  unfold prj; rw [map_add, add_smul]; abel

lemma prj_smul (w : E n) (t : ℝ) (y : E n) : prj w (t • y) = t • prj w y := by
  unfold prj; rw [map_smul, smul_sub, smul_eq_mul, mul_smul]

lemma prj_self {w : E n} (hw : w ≠ 0) : prj w w = 0 := by
  unfold prj; rw [Hf_self hw, one_smul, sub_self]

lemma norm_prj_le {w : E n} (hw : w ≠ 0) (y : E n) : ‖prj w y‖ ≤ 2 * ‖y‖ := by
  unfold prj
  have h1 := abs_Hf_mul_le hw y
  calc ‖y - Hf w y • w‖ ≤ ‖y‖ + ‖Hf w y • w‖ := norm_sub_le _ _
    _ = ‖y‖ + |Hf w y| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * ‖y‖ := by linarith

/-- the sup norm of the coordinates -/
noncomputable def supn (y : E n) : ℝ := ‖WithLp.ofLp y‖

lemma supn_nonneg (y : E n) : 0 ≤ supn y := norm_nonneg _

lemma supn_le (y : E n) : supn y ≤ ‖y‖ := by
  unfold supn
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro i
  exact PiLp.norm_apply_le y i

lemma le_supn (y : E n) : ‖y‖ ≤ ((n : ℝ) + 1) * supn y := by
  have hs : 0 ≤ supn y := supn_nonneg y
  have hi : ∀ i : Fin (n + 1), ‖y i‖ ≤ supn y := fun i => norm_le_pi_norm (WithLp.ofLp y) i
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin (n + 1), supn y ^ 2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
    _ = ((n : ℝ) + 1) * supn y ^ 2 := by simp
    _ ≤ (((n : ℝ) + 1) * supn y) ^ 2 := by
        nlinarith [sq_nonneg (supn y), mul_nonneg hn (sq_nonneg (supn y))]

lemma supn_add_le (y y' : E n) : supn (y + y') ≤ supn y + supn y' := by
  unfold supn; rw [WithLp.ofLp_add]; exact norm_add_le _ _

lemma supn_smul (t : ℝ) (y : E n) : supn (t • y) = |t| * supn y := by
  unfold supn; rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]

lemma supn_lt_iff (y : E n) {s : ℝ} (hs : 0 < s) : supn y < s ↔ ∀ k, |y k| < s := by
  unfold supn; rw [pi_norm_lt_iff hs]; rfl

lemma continuous_supn : Continuous (supn : E n → ℝ) := by
  unfold supn
  exact continuous_norm.comp (PiLp.lipschitzWith_ofLp 2 _).continuous

/-- the opening constant of the polyhedral cones -/
noncomputable def cz (n : ℕ) (δ : ℝ) : ℝ := δ / (2 * ((n : ℝ) + 1))

lemma cz_pos (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < cz n δ := by
  unfold cz; positivity

/-- height above the apex `p` along `w` -/
noncomputable def hgt (w p z : E n) : ℝ := Hf w (z - p)

/-- the cross-section gauge of the polyhedral cone -/
noncomputable def crs (w p : E n) (c₀ : ℝ) (z : E n) : ℝ := supn (prj w (z - p)) / c₀

lemma hgt_continuous (w p : E n) : Continuous (hgt w p) :=
  (Hf w).continuous.comp (continuous_id.sub continuous_const)

lemma hgt_add (w p z d : E n) : hgt w p (z + d) = hgt w p z + Hf w d := by
  unfold hgt; rw [show z + d - p = (z - p) + d by abel, map_add]

lemma hgt_add_smul {w : E n} (hw : w ≠ 0) (p z : E n) (t : ℝ) :
    hgt w p (z + t • w) = hgt w p z + t := by
  rw [hgt_add, map_smul, Hf_self hw, smul_eq_mul, mul_one]

lemma crs_continuous (w p : E n) (c₀ : ℝ) : Continuous (crs w p c₀) := by
  unfold crs prj
  exact (continuous_supn.comp (by fun_prop)).div_const _

lemma crs_add_smul {w : E n} (hw : w ≠ 0) (p : E n) (c₀ : ℝ) (z : E n) (t : ℝ) :
    crs w p c₀ (z + t • w) = crs w p c₀ z := by
  unfold crs
  rw [show z + t • w - p = (z - p) + t • w by abel, prj_add, prj_smul, prj_self hw, smul_zero,
    add_zero]

lemma crs_nonneg (w p : E n) {c₀ : ℝ} (hc : 0 < c₀) (z : E n) : 0 ≤ crs w p c₀ z :=
  div_nonneg (supn_nonneg _) hc.le

lemma norm_prj_le_crs (w p z : E n) {δ : ℝ} (hδ : 0 < δ) :
    ‖prj w (z - p)‖ ≤ δ / 2 * crs w p (cz n δ) z := by
  have h1 := le_supn (prj w (z - p))
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : δ / 2 * crs w p (cz n δ) z = ((n : ℝ) + 1) * supn (prj w (z - p)) := by
    unfold crs cz; field_simp
  rw [h2]; exact h1

lemma decomp_apex (w x z : E n) (ε₀ : ℝ) :
    z = x + ((hgt w (x - ε₀ • w) z - ε₀) • w + prj w (z - (x - ε₀ • w))) := by
  unfold hgt prj; module

lemma decomp_apex' (w x z : E n) (ε₀ : ℝ) :
    z = x + ((-(ε₀ - hgt w (x - ε₀ • w) z)) • w + prj w (z - (x - ε₀ • w))) := by
  unfold hgt prj; module

/-- the cone properties of the direction `w` at the frontier point `x` -/
structure Geo (Ω : Set (E n)) (δ r : ℝ) (x w : E n) : Prop where
  wlo : δ ≤ ‖w‖
  whi : ‖w‖ ≤ 1
  out : ∀ (t : ℝ) (u : E n), 0 < t → ‖u‖ < δ → 2 * t ≤ r → x + (t • w + t • u) ∉ closure Ω
  inn : ∀ (y : E n) (t : ℝ) (u : E n), y ∈ closure Ω → 0 < t → ‖u‖ < δ → dist y x + 2 * t ≤ r →
    y + ((-t) • w + t • u) ∈ Ω

/-- (TOP) a point of the cone at height `≥ 2ε₀` is outside `closure Ω` -/
lemma top_gen {Ω : Set (E n)} {δ r ε₀ : ℝ} {x w : E n} (G : Geo Ω δ r x w) (hδ : 0 < δ)
    {z : E n} (hz : z ∈ closure Ω)
    (hc : crs w (x - ε₀ • w) (cz n δ) z < hgt w (x - ε₀ • w) z)
    (hε : 0 < ε₀) (h2 : 2 * ε₀ ≤ hgt w (x - ε₀ • w) z)
    (hr : 2 * (hgt w (x - ε₀ • w) z - ε₀) ≤ r) : False := by
  have ht : 0 < hgt w (x - ε₀ • w) z - ε₀ := by linarith
  have hY := norm_prj_le_crs w (x - ε₀ • w) z hδ
  have hu : ‖(hgt w (x - ε₀ • w) z - ε₀)⁻¹ • prj w (z - (x - ε₀ • w))‖ < δ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht, inv_mul_lt_iff₀ ht]
    nlinarith
  have h := G.out _ _ ht hu hr
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← decomp_apex w x z ε₀] at h
  exact h hz

/-- points deep below the frontier point, in the shadow, are in `Ω` -/
lemma inn_gen {Ω : Set (E n)} {δ r ε₀ : ℝ} {x w : E n} (G : Geo Ω δ r x w) (hδ : 0 < δ)
    (hx : x ∈ closure Ω) {z : E n}
    (hc : crs w (x - ε₀ • w) (cz n δ) z < 2 * (ε₀ - hgt w (x - ε₀ • w) z))
    (hr : 2 * (ε₀ - hgt w (x - ε₀ • w) z) ≤ r) : z ∈ Ω := by
  have hc0 := crs_nonneg w (x - ε₀ • w) (cz_pos n hδ) z
  have ht : 0 < ε₀ - hgt w (x - ε₀ • w) z := by linarith
  have hY := norm_prj_le_crs w (x - ε₀ • w) z hδ
  have hu : ‖(ε₀ - hgt w (x - ε₀ • w) z)⁻¹ • prj w (z - (x - ε₀ • w))‖ < δ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht, inv_mul_lt_iff₀ ht]
    nlinarith
  have h := G.inn x _ _ hx ht hu (by rw [dist_self]; linarith)
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← decomp_apex' w x z ε₀] at h
  exact h

/-- size of the region -/
lemma region {δ ε₀ : ℝ} {x w : E n} (hδ : 0 < δ) (hhi : ‖w‖ ≤ 1) (z : E n) :
    ‖z - x‖ ≤ |hgt w (x - ε₀ • w) z - ε₀| + δ / 2 * crs w (x - ε₀ • w) (cz n δ) z := by
  have h1 : z - x = (hgt w (x - ε₀ • w) z - ε₀) • w + prj w (z - (x - ε₀ • w)) := by
    unfold hgt prj; module
  have hY := norm_prj_le_crs w (x - ε₀ • w) z hδ
  rw [h1]
  calc _ ≤ ‖(hgt w (x - ε₀ • w) z - ε₀) • w‖ + ‖prj w (z - (x - ε₀ • w))‖ := norm_add_le _ _
    _ ≤ |hgt w (x - ε₀ • w) z - ε₀| * 1 + δ / 2 * crs w (x - ε₀ • w) (cz n δ) z := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left hhi (abs_nonneg _)) hY
    _ = _ := by ring

/-- cone inclusion: moving along `w + e` with `e` small stays in the cone and gains height -/
lemma cone_incl {δ : ℝ} {w : E n} (hδ : 0 < δ) (hlo : δ ≤ ‖w‖) (p z e : E n) {τ : ℝ}
    (hτ : 0 ≤ τ) (he : (4 * ((n : ℝ) + 1) + 1) * ‖e‖ ≤ δ) :
    crs w p (cz n δ) (z + τ • (w + e)) - hgt w p (z + τ • (w + e)) ≤
        crs w p (cz n δ) z - hgt w p z ∧
      hgt w p z + 4 / 5 * τ ≤ hgt w p (z + τ • (w + e)) ∧
      hgt w p (z + τ • (w + e)) ≤ hgt w p z + 2 * τ := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hlo; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 := cz_pos n hδ
  have hH : hgt w p (z + τ • (w + e)) = hgt w p z + τ * (1 + Hf w e) := by
    rw [hgt_add, map_smul, map_add, Hf_self hw0, smul_eq_mul]
  have hHe : |Hf w e| ≤ ‖e‖ / δ := abs_Hf_le hδ hlo e
  have he5 : ‖e‖ / δ ≤ 1 / 5 := by
    rw [div_le_iff₀ hδ]; nlinarith [norm_nonneg e]
  have hC : crs w p (cz n δ) (z + τ • (w + e)) ≤
      crs w p (cz n δ) z + τ * (2 * ‖e‖ / cz n δ) := by
    unfold crs
    rw [show z + τ • (w + e) - p = (z - p) + τ • (w + e) by abel, prj_add, prj_smul, prj_add,
      prj_self hw0, zero_add]
    have h1 := supn_add_le (prj w (z - p)) (τ • prj w e)
    rw [supn_smul, abs_of_nonneg hτ] at h1
    have h2 : supn (prj w e) ≤ 2 * ‖e‖ := (supn_le _).trans (norm_prj_le hw0 e)
    have h3 : supn (prj w (z - p)) / cz n δ + τ * (2 * ‖e‖ / cz n δ) =
        (supn (prj w (z - p)) + τ * (2 * ‖e‖)) / cz n δ := by ring
    rw [h3]
    exact div_le_div_of_nonneg_right
      (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hτ))) hc0.le
  have hk : 2 * ‖e‖ / cz n δ + ‖e‖ / δ ≤ 1 := by
    have h4 : 2 * ‖e‖ / cz n δ + ‖e‖ / δ = ((4 * ((n : ℝ) + 1) + 1) * ‖e‖) / δ := by
      unfold cz; field_simp; ring
    rw [h4, div_le_one hδ]; exact he
  have hab := abs_le.mp hHe
  have hm : τ * (2 * ‖e‖ / cz n δ) ≤ τ * (1 + Hf w e) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ
  have hm2 : τ * (4 / 5) ≤ τ * (1 + Hf w e) := mul_le_mul_of_nonneg_left (by linarith) hτ
  have hm3 : τ * (1 + Hf w e) ≤ τ * 2 := mul_le_mul_of_nonneg_left (by linarith) hτ
  refine ⟨by rw [hH]; linarith, by rw [hH]; linarith, by rw [hH]; linarith⟩

/-- the bite at the frontier point `x` with axis `w` -/
def biteSet (w x : E n) (δ ε₀ : ℝ) : Set (E n) :=
  {z | crs w (x - ε₀ • w) (cz n δ) z < hgt w (x - ε₀ • w) z ∧
    hgt w (x - ε₀ • w) z < 2 * (3 * ε₀)}

lemma mem_biteSet (w x : E n) (δ ε₀ : ℝ) (z : E n) : z ∈ biteSet w x δ ε₀ ↔
    (crs w (x - ε₀ • w) (cz n δ) z < hgt w (x - ε₀ • w) z ∧
      hgt w (x - ε₀ • w) z < 2 * (3 * ε₀)) := Iff.rfl

lemma biteSet_isOpen (w x : E n) (δ ε₀ : ℝ) : IsOpen (biteSet w x δ ε₀) :=
  (isOpen_lt (crs_continuous _ _ _) (hgt_continuous _ _)).inter
    (isOpen_lt (hgt_continuous _ _) continuous_const)

lemma mem_biteSet_self {w x : E n} (hw : w ≠ 0) (δ : ℝ) {ε₀ : ℝ} (hε : 0 < ε₀) :
    x ∈ biteSet w x δ ε₀ := by
  have h1 : hgt w (x - ε₀ • w) x = ε₀ := by
    unfold hgt; rw [sub_sub_cancel, map_smul, Hf_self hw, smul_eq_mul, mul_one]
  have h2 : crs w (x - ε₀ • w) (cz n δ) x = 0 := by
    unfold crs; rw [sub_sub_cancel, prj_smul, prj_self hw, smul_zero]
    simp [supn]
  rw [mem_biteSet, h1, h2]
  exact ⟨hε, by linarith⟩

/-- the interaction of two bites: a point `z'` of the bite `j` near `x_k` cannot be moved along
a direction close to `w_k` to a point of `closure Ω` that is outside the bite `j` (or far). -/
lemma pair_false {Ω : Set (E n)} {δ r ε₀ ε₁ : ℝ} {xj wj xk wk : E n}
    (Gj : Geo Ω δ r xj wj) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε₀) (hr : 100 * ε₀ ≤ r)
    (hε₁ : ε₁ = δ / (10 * ((n : ℝ) + 1)))
    (hclose : dist xj xk ≤ 21 * ε₀ → ‖wk - wj‖ ≤ ε₁)
    {z' : E n} (hz'j : z' ∈ biteSet wj xj δ ε₀) (hz'k : ‖z' - xk‖ ≤ 13 * ε₀)
    {t : ℝ} {u : E n} (ht0 : 0 ≤ t) (ht : t ≤ 16 * ε₀) (hu : ‖u‖ ≤ ε₁)
    (hz : z' + t • (wk - u) ∈ closure Ω)
    (hfar : 3 * ε₀ ≤ t ∨ z' + t • (wk - u) ∉ biteSet wj xj δ ε₀) : False := by
  rw [mem_biteSet] at hz'j
  obtain ⟨hc', hh'⟩ := hz'j
  have hc0 := crs_nonneg wj (xj - ε₀ • wj) (cz_pos n hδ) z'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hreg := region (x := xj) (ε₀ := ε₀) hδ Gj.whi z'
  have habs : |hgt wj (xj - ε₀ • wj) z' - ε₀| ≤ 5 * ε₀ := by
    rw [abs_le]; constructor <;> linarith
  have hprod : δ / 2 * crs wj (xj - ε₀ • wj) (cz n δ) z' ≤ 1 / 2 * (6 * ε₀) :=
    mul_le_mul (by linarith) (by linarith) hc0 (by norm_num)
  have hd : dist xj xk ≤ 21 * ε₀ := by
    calc dist xj xk ≤ dist xj z' + dist z' xk := dist_triangle _ _ _
      _ = ‖z' - xj‖ + ‖z' - xk‖ := by rw [dist_comm, dist_eq_norm, dist_eq_norm]
      _ ≤ 21 * ε₀ := by linarith
  have hw := hclose hd
  have he2 : ‖wk - u - wj‖ ≤ 2 * ε₁ := by
    calc ‖wk - u - wj‖ = ‖(wk - wj) - u‖ := by congr 1; abel
      _ ≤ ‖wk - wj‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ 2 * ε₁ := by linarith
  have he : (4 * ((n : ℝ) + 1) + 1) * ‖wk - u - wj‖ ≤ δ := by
    have h5 : (4 * ((n : ℝ) + 1) + 1) * ‖wk - u - wj‖ ≤ (5 * ((n : ℝ) + 1)) * (2 * ε₁) :=
      mul_le_mul (by linarith) he2 (norm_nonneg _) (by positivity)
    have h6 : (5 * ((n : ℝ) + 1)) * (2 * ε₁) = δ := by
      rw [hε₁]
      first
        | (field_simp; done)
        | (field_simp; ring)
    linarith
  have hze : z' + t • (wk - u) = z' + t • (wj + (wk - u - wj)) := by congr 2; abel
  rw [hze] at hz hfar
  obtain ⟨hA, hB, hC⟩ := cone_incl hδ Gj.wlo (xj - ε₀ • wj) z' (wk - u - wj) ht0 he
  have hcone : crs wj (xj - ε₀ • wj) (cz n δ) (z' + t • (wj + (wk - u - wj))) <
      hgt wj (xj - ε₀ • wj) (z' + t • (wj + (wk - u - wj))) := by linarith
  have h2 : 2 * ε₀ ≤ hgt wj (xj - ε₀ • wj) (z' + t • (wj + (wk - u - wj))) := by
    rcases hfar with h | h
    · linarith
    · rw [mem_biteSet] at h
      by_contra hlt
      exact h ⟨hcone, by linarith⟩
  exact top_gen Gj hδ hz hcone hε h2 (by linarith)

/-- the algebra of the downward cone condition of `bite_step` -/
lemma cone_alg (w z z' : E n) (a a' ε₁ : ℝ) (hε₁ : 0 < ε₁)
    (hL : a' + 1 / ε₁ * ‖(z' - a' • w) - (z - a • w)‖ ≤ a) :
    (z' = z) ∨ (0 < a - a' ∧ ∃ u : E n, ‖u‖ ≤ ε₁ ∧
      z' = z + ((-(a - a')) • w + (a - a') • u) ∧ z' + (a - a') • (w - u) = z) := by
  have hYn : ‖(z' - a' • w) - (z - a • w)‖ ≤ ε₁ * (a - a') := by
    have h3 : 1 / ε₁ * ‖(z' - a' • w) - (z - a • w)‖ ≤ a - a' := by linarith
    rwa [one_div, inv_mul_le_iff₀ hε₁] at h3
  have hY0 := norm_nonneg ((z' - a' • w) - (z - a • w))
  have ht0 : 0 ≤ a - a' := by
    by_contra hneg
    have : a - a' < 0 := not_le.mp hneg
    nlinarith
  rcases ht0.eq_or_lt with ht | ht
  · left
    have hY : (z' - a' • w) - (z - a • w) = 0 := by
      rw [← norm_le_zero_iff]; rw [← ht, mul_zero] at hYn; exact hYn
    have h4 : a' = a := by linarith
    rw [h4, sub_eq_zero] at hY
    exact sub_left_inj.mp hY
  · right
    refine ⟨ht, (a - a')⁻¹ • ((z' - a' • w) - (z - a • w)), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht, inv_mul_le_iff₀ ht]
      linarith
    · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; module
    · rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; module

/-- **One bite can be removed** from `closure Ω` minus the previous bites. -/
theorem bite_step_k {Ω : Set (E n)} (hb : Bornology.IsBounded Ω) {δ r ε₀ ε₁ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε₀) (hr : 100 * ε₀ ≤ r)
    (hε₁ : ε₁ = δ / (10 * ((n : ℝ) + 1)))
    (x w : ℕ → E n) (k : ℕ) (hG : ∀ j ≤ k, Geo Ω δ r (x j) (w j)) (hxk : x k ∈ closure Ω)
    (hclose : ∀ j < k, dist (x j) (x k) ≤ 21 * ε₀ → ‖w k - w j‖ ≤ ε₁) :
    Nonempty (↥(closure Ω \ ⋃ j ∈ Finset.range k, biteSet (w j) (x j) δ ε₀) ≃ₜ
      ↥((closure Ω \ ⋃ j ∈ Finset.range k, biteSet (w j) (x j) δ ε₀) \
        biteSet (w k) (x k) δ ε₀)) := by
  have Gk := hG k le_rfl
  have hw0 : w k ≠ 0 := by
    intro h; have := Gk.wlo; rw [h, norm_zero] at this; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hε₁pos : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁δ : ε₁ < δ := by
    rw [hε₁, div_lt_iff₀ (by positivity)]; nlinarith
  have hB : IsCompact (closure Ω \ ⋃ j ∈ Finset.range k, biteSet (w j) (x j) δ ε₀) :=
    hb.isCompact_closure.diff (isOpen_biUnion (fun j _ => biteSet_isOpen _ _ _ _))
  have hsize : ∀ z : E n, crs (w k) (x k - ε₀ • w k) (cz n δ) z < 3 * ε₀ →
      -10 * ε₀ ≤ hgt (w k) (x k - ε₀ • w k) z → hgt (w k) (x k - ε₀ • w k) z ≤ 6 * ε₀ →
      ‖z - x k‖ ≤ 13 * ε₀ := by
    intro z hc h1 h2
    have hreg := region (x := x k) (ε₀ := ε₀) hδ Gk.whi z
    have hc0 := crs_nonneg (w k) (x k - ε₀ • w k) (cz_pos n hδ) z
    have habs : |hgt (w k) (x k - ε₀ • w k) z - ε₀| ≤ 11 * ε₀ := by
      rw [abs_le]; constructor <;> linarith
    have hprod : δ / 2 * crs (w k) (x k - ε₀ • w k) (cz n δ) z ≤ 1 / 2 * (3 * ε₀) :=
      mul_le_mul (by linarith) hc.le hc0 (by norm_num)
    linarith
  refine bite_step hB (w k) (hgt (w k) (x k - ε₀ • w k)) (crs (w k) (x k - ε₀ • w k) (cz n δ))
    (hgt_continuous _ _) (hgt_add_smul hw0 _) (crs_continuous _ _ _)
    (crs_add_smul hw0 _ _) (crs_nonneg _ _ (cz_pos n hδ)) (-10 * ε₀) (3 * ε₀) (1 / ε₁)
    (by linarith) (by linarith) (by positivity) ?_ ?_ ?_
  · -- deep points
    intro z hc h1 h2
    have hzΩ : z ∈ Ω := inn_gen (ε₀ := ε₀) Gk hδ hxk (by linarith) (by linarith)
    refine ⟨subset_closure hzΩ, ?_⟩
    intro hmem
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hmem
    have hjk : j < k := Finset.mem_range.mp hj
    have hz3 : z + (3 * ε₀) • (w k - 0) ∈ closure Ω := by
      rw [sub_zero]
      apply subset_closure
      refine inn_gen (ε₀ := ε₀) Gk hδ hxk ?_ ?_
      · rw [crs_add_smul hw0, hgt_add_smul hw0]; linarith
      · rw [hgt_add_smul hw0]; linarith
    exact pair_false (hG j hjk.le) hδ hδ1 hε hr hε₁ (hclose j hjk) hzj
      (hsize z hc h1 (by linarith)) (by linarith) (by linarith)
      (by rw [norm_zero]; exact hε₁pos.le) hz3 (Or.inl le_rfl)
  · -- downward cones
    intro z hcz hzB h2 z' hcz' h1' hL
    have hc : crs (w k) (x k - ε₀ • w k) (cz n δ) z < 3 * ε₀ := hcz
    have hc' : crs (w k) (x k - ε₀ • w k) (cz n δ) z' < 3 * ε₀ := hcz'
    rcases cone_alg (w k) z z' _ _ ε₁ hε₁pos hL with hzz | ⟨ht, u, hun, hz'eq, hzeq⟩
    · rw [hzz]; exact hzB
    · have hzs := hsize z hc (by linarith) (by linarith)
      have hz's := hsize z' hc' h1' (by linarith)
      have hz'Ω : z' ∈ Ω := by
        rw [hz'eq]
        exact Gk.inn z _ _ hzB.1 ht (lt_of_le_of_lt hun hε₁δ) (by rw [dist_eq_norm]; linarith)
      refine ⟨subset_closure hz'Ω, ?_⟩
      intro hmem
      obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hmem
      have hjk : j < k := Finset.mem_range.mp hj
      have hznj : z ∉ biteSet (w j) (x j) δ ε₀ :=
        fun h => hzB.2 (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩)
      exact pair_false (hG j hjk.le) hδ hδ1 hε hr hε₁ (hclose j hjk) hzj hz's ht.le
        (by linarith) hun (by rw [hzeq]; exact hzB.1) (Or.inr (by rw [hzeq]; exact hznj))
  · -- top
    intro z hzB h1 h2 hc
    exact top_gen Gk hδ hzB.1 hc hε (by linarith) (by linarith)

/-- the coordinate functionals of the projection along `w` -/
noncomputable def Pk (w : E n) (k : Fin (n + 1)) : E n →L[ℝ] ℝ :=
  EuclideanSpace.proj k - w k • Hf w

lemma Pk_apply (w y : E n) (k : Fin (n + 1)) : Pk w k y = (prj w y) k := by
  simp [Pk, prj, mul_comm]

/-- a truncated polyhedral cone is cut out by finitely many strict affine inequalities -/
lemma cone_functionals (w p : E n) {δ : ℝ} (hδ : 0 < δ) (η : ℝ) :
    ∃ (φ : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit → E n →L[ℝ] ℝ)
      (β : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit → ℝ),
      {z : E n | crs w p (cz n δ) z < hgt w p z ∧ hgt w p z < η} =
        {y : E n | ∀ i, φ i y - β i < 0} := by
  have hc0 := cz_pos n hδ
  have e1 : ∀ k z, (Pk w k - cz n δ • Hf w) z - (Pk w k - cz n δ • Hf w) p =
      (prj w (z - p)) k - cz n δ * hgt w p z := by
    intro k z
    unfold hgt
    rw [← map_sub, sub_apply, smul_apply, Pk_apply,
      smul_eq_mul]
  have e2 : ∀ k z, (-Pk w k - cz n δ • Hf w) z - (-Pk w k - cz n δ • Hf w) p =
      -(prj w (z - p)) k - cz n δ * hgt w p z := by
    intro k z
    unfold hgt
    rw [← map_sub, sub_apply, neg_apply,
      smul_apply, Pk_apply, smul_eq_mul]
  have e3 : ∀ z, Hf w z - (Hf w p + η) = hgt w p z - η := by
    intro z; unfold hgt; rw [map_sub]; ring
  refine ⟨Sum.elim (fun k => Pk w k - cz n δ • Hf w)
      (Sum.elim (fun k => -Pk w k - cz n δ • Hf w) (fun _ => Hf w)),
    Sum.elim (fun k => (Pk w k - cz n δ • Hf w) p)
      (Sum.elim (fun k => (-Pk w k - cz n δ • Hf w) p) (fun _ => Hf w p + η)), ?_⟩
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have hh : 0 < hgt w p z := lt_of_le_of_lt (crs_nonneg w p hc0 z) h1
    have h3 : supn (prj w (z - p)) < cz n δ * hgt w p z := by
      have h4 := h1
      unfold crs at h4
      rwa [div_lt_iff₀ hc0, mul_comm] at h4
    rw [supn_lt_iff _ (mul_pos hc0 hh)] at h3
    intro i
    rcases i with k | k | u
    · show (Pk w k - cz n δ • Hf w) z - (Pk w k - cz n δ • Hf w) p < 0
      rw [e1]; have := abs_lt.mp (h3 k); linarith
    · show (-Pk w k - cz n δ • Hf w) z - (-Pk w k - cz n δ • Hf w) p < 0
      rw [e2]; have := abs_lt.mp (h3 k); linarith
    · show Hf w z - (Hf w p + η) < 0
      rw [e3]; linarith
  · intro h
    have ha : ∀ k, (prj w (z - p)) k - cz n δ * hgt w p z < 0 := fun k => by
      rw [← e1]; exact h (Sum.inl k)
    have hb : ∀ k, -(prj w (z - p)) k - cz n δ * hgt w p z < 0 := fun k => by
      rw [← e2]; exact h (Sum.inr (Sum.inl k))
    have hc : hgt w p z - η < 0 := by
      rw [← e3]; exact h (Sum.inr (Sum.inr ()))
    have h5 : 0 < cz n δ * hgt w p z := by linarith [ha 0, hb 0]
    refine ⟨?_, by linarith⟩
    unfold crs
    rw [div_lt_iff₀ hc0, mul_comm, supn_lt_iff _ h5]
    intro k
    rw [abs_lt]
    constructor <;> linarith [ha k, hb k]

/-- **The theorem, in every dimension.** -/
theorem main_all (n : ℕ) (Ω : Set (E n)) (hb : Bornology.IsBounded Ω)
    (hΩ : OMA.S_mo_197950.IsLipschitzDomain Ω) :
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧ Nonempty (K.space ≃ₜ closure Ω) := by
  obtain ⟨v, σ, δ₀, r, hσ, hv, hv1, hδ₀, hr, hpos, hP⟩ := exists_direction_field hb hΩ
  have hΩo : IsOpen Ω := hΩ.1
  have hδ : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
  have hδ1 : min δ₀ 1 ≤ 1 := min_le_right _ _
  have hδδ₀ : min δ₀ 1 ≤ δ₀ := min_le_left _ _
  generalize min δ₀ 1 = δ at hδ hδ1 hδδ₀
  have hFc : IsCompact (frontier Ω) := isCompact_frontier_of_bounded hb
  have hFσ : ∀ x ∈ frontier Ω, 0 < σ x :=
    fun x hx => hpos x x hx (by rw [dist_self]; exact hr)
  have hGeo : ∀ x ∈ frontier Ω, Geo Ω δ r x (v x) := by
    intro x hx
    have hxΩ : x ∉ Ω := by rw [hΩo.frontier_eq] at hx; exact hx.2
    have hxc : x ∈ closure Ω := frontier_subset_closure hx
    have hσx := hFσ x hx
    refine ⟨?_, hv1 x hσx, ?_, ?_⟩
    · by_contra hlt
      have h := (hP x x (v x) (r / 2) (by linarith) hσx
        (lt_of_lt_of_le (not_le.mp hlt) hδδ₀) (by rw [dist_self]; linarith)).1 hxc
      rw [neg_smul, neg_add_cancel, add_zero] at h
      exact hxΩ h
    · intro t u ht hu hrt
      exact (hP x x u t ht hσx (lt_of_lt_of_le hu hδδ₀) (by rw [dist_self]; linarith)).2 hxΩ
    · intro y t u hy ht hu hrt
      exact (hP x y u t ht hσx (lt_of_lt_of_le hu hδδ₀) hrt).1 hy
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = δ / (10 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hε₁pos : 0 < ε₁ := by rw [hε₁]; positivity
  have hvF : ContinuousOn v (frontier Ω) := hv.mono (fun x hx => hFσ x hx)
  obtain ⟨ρ₀, hρ₀, hρ⟩ := Metric.uniformContinuousOn_iff.mp
    (hFc.uniformContinuousOn_of_continuous hvF) ε₁ hε₁pos
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min ρ₀ r / 100 := ⟨_, rfl⟩
  have hmin : 0 < min ρ₀ r := lt_min hρ₀ hr
  have hε : 0 < ε₀ := by rw [hε₀]; positivity
  have hεr : 100 * ε₀ ≤ r := by rw [hε₀]; have := min_le_right ρ₀ r; linarith
  have hερ : 100 * ε₀ ≤ ρ₀ := by rw [hε₀]; have := min_le_left ρ₀ r; linarith
  have hv0 : ∀ x ∈ frontier Ω, v x ≠ 0 := by
    intro x hx h
    have := (hGeo x hx).wlo
    rw [h, norm_zero] at this; linarith
  obtain ⟨t, hts, hcov⟩ := hFc.elim_nhds_subcover (fun x => biteSet (v x) x δ ε₀)
    (fun x hx => (biteSet_isOpen _ _ _ _).mem_nhds (mem_biteSet_self (hv0 x hx) δ hε))
  -- enumeration of the finitely many frontier points
  obtain ⟨M, x, hxF, hxcov⟩ : ∃ (M : ℕ) (x : ℕ → E n), (∀ k < M, x k ∈ frontier Ω) ∧
      frontier Ω ⊆ ⋃ j ∈ Finset.range M, biteSet (v (x j)) (x j) δ ε₀ := by
    refine ⟨t.toList.length,
      fun k => if h : k < t.toList.length then t.toList[k] else 0, ?_, ?_⟩
    · intro k hk
      show (if h : k < t.toList.length then t.toList[k] else 0) ∈ frontier Ω
      rw [dif_pos hk]
      exact hts _ (Finset.mem_toList.mp (List.getElem_mem hk))
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp (hcov hy)
      obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hc)
      have hxk : (if h : k < t.toList.length then t.toList[k] else 0) = c := by
        rw [dif_pos hk]; exact hkc
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
      show y ∈ biteSet (v (if h : k < t.toList.length then t.toList[k] else 0))
        (if h : k < t.toList.length then t.toList[k] else 0) δ ε₀
      rw [hxk]; exact hyc
  -- the functionals of all the bites
  have hfun : ∀ k : ℕ, ∃ (φ : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit → E n →L[ℝ] ℝ)
      (β : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit → ℝ),
      biteSet (v (x k)) (x k) δ ε₀ = {y : E n | ∀ i, φ i y - β i < 0} :=
    fun k => cone_functionals (v (x k)) (x k - ε₀ • v (x k)) hδ (2 * (3 * ε₀))
  choose φf βf hφ using hfun
  refine main_of_bite_family (ι := Fin M × (Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit)) hb hΩo
    (fun i => φf i.1 i.2) (fun i => βf i.1 i.2) (fun k => biteSet (v (x k)) (x k) δ ε₀) M
    ?_ ?_ hxcov ?_
  · intro k _
    exact biteSet_isOpen _ _ _ _
  · intro k hk
    have hset : biteSet (v (x k)) (x k) δ ε₀ = {y : E n | ∀ i ∈
        {i : Fin M × (Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit) | (i.1 : ℕ) = k},
        (fun i : Fin M × (Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit) => φf i.1 i.2) i y -
          (fun i : Fin M × (Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit) => βf i.1 i.2) i < 0} := by
      rw [hφ k]
      ext y
      constructor
      · intro h i hi
        have hi' : (i.1 : ℕ) = k := hi
        show φf i.1 i.2 y - βf i.1 i.2 < 0
        rw [hi']; exact h i.2
      · intro h i
        exact h (⟨k, hk⟩, i) rfl
    show ∀ a b : E n, _ → a ∈ biteSet (v (x k)) (x k) δ ε₀ → b ∈ biteSet (v (x k)) (x k) δ ε₀
    rw [hset]
    exact bite_saturated _ _ _
  · intro k hk
    exact bite_step_k hb hδ hδ1 hε hεr hε₁ x (fun j => v (x j)) k
      (fun j hj => hGeo (x j) (hxF j (lt_of_le_of_lt hj hk)))
      (frontier_subset_closure (hxF k hk))
      (fun j hj hd => by
        have h1 := hρ (x k) (hxF k hk) (x j) (hxF j (hj.trans hk))
          (by rw [dist_comm]; linarith)
        rw [dist_eq_norm] at h1
        exact h1.le)

end bitegeom

end MO197950

/-- The statement: the closure of a bounded Lipschitz domain is homeomorphic to the space of a
finite simplicial complex. -/
theorem OMA.solution : type_of% @OMA.S_mo_197950.main :=
  fun n Ω hb hΩ => MO197950.main_all n Ω hb hΩ

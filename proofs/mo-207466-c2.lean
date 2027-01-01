import OMAStatements.S_mo_207466_c2
import Mathlib

namespace MO207466C2
open OMA.S_mo_207466_c2

section radial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positively homogeneous, Lipschitz, comparable with the norm. -/
structure Rad (p : E → ℝ) (a b : ℝ) : Prop where
  hom : ∀ (t : ℝ) (x : E), 0 ≤ t → p (t • x) = t * p x
  lip : ∀ x y, |p x - p y| ≤ a * ‖x - y‖
  le : ∀ x, p x ≤ a * ‖x‖
  ge : ∀ x, ‖x‖ ≤ b * p x

/-- The radial map `x ↦ (p x / q x) x`. -/
noncomputable def R (p q : E → ℝ) (x : E) : E := (p x / q x) • x

theorem Rad.pos {p : E → ℝ} {a b : ℝ} (h : Rad p a b) (hb : 0 < b) {x : E} (hx : x ≠ 0) : 0 < p x := by
  have := h.ge x
  have h2 := norm_pos_iff.2 hx
  by_contra hc
  nlinarith [mul_nonneg hb.le (neg_nonneg.2 (not_lt.1 hc))]

theorem Rad.zero {p : E → ℝ} {a b : ℝ} (h : Rad p a b) : p 0 = 0 := by
  have := h.hom 0 0 le_rfl
  simpa using this

theorem R_lip {p q : E → ℝ} {a b a' b' : ℝ} (hp : Rad p a b) (hq : Rad q a' b') (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') (x y : E) :
    ‖R p q x - R p q y‖ ≤ (a * b' + a * b' * b' * a' + a * b') * ‖x - y‖ := by
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · subst hx; simp
    have q0 := hq.pos hb' hx
    have p0 := hp.pos hb hx
    have h1 : ‖R p q x‖ ≤ (a * b') * ‖x‖ := by
      rw [R, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ q0]
      calc p x * ‖x‖ ≤ (a * ‖x‖) * (b' * q x) := by
            gcongr
            · exact hp.le x
            · exact hq.ge x
        _ = _ := by ring
    have : R p q 0 = 0 := by simp [R]
    rw [this, sub_zero, sub_zero]
    refine h1.trans ?_
    gcongr
    have : 0 ≤ a * b' * b' * a' + a * b' := by positivity
    linarith
  by_cases hx : x = 0
  · subst hx
    have q0 := hq.pos hb' hy
    have p0 := hp.pos hb hy
    have h1 : ‖R p q y‖ ≤ (a * b') * ‖y‖ := by
      rw [R, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ q0]
      calc p y * ‖y‖ ≤ (a * ‖y‖) * (b' * q y) := by
            gcongr
            · exact hp.le y
            · exact hq.ge y
        _ = _ := by ring
    have : R p q 0 = 0 := by simp [R]
    rw [this, zero_sub, zero_sub, norm_neg, norm_neg]
    refine h1.trans ?_
    gcongr
    have : 0 ≤ a * b' * b' * a' + a * b' := by positivity
    linarith
  have qx := hq.pos hb' hx
  have qy := hq.pos hb' hy
  have px := hp.pos hb hx
  have e : R p q x - R p q y = (p x / q x) • (x - y) + (p x * (q y - q x) / (q x * q y)) • y
      + ((p x - p y) / q y) • y := by
    simp only [R, smul_sub]
    have : p y / q y = p x / q x - p x * (q y - q x) / (q x * q y) - (p x - p y) / q y := by
      field_simp; ring
    rw [this]; module
  have k1 : p x / q x ≤ a * b' := by
    rw [div_le_iff₀ qx]
    calc p x ≤ a * ‖x‖ := hp.le x
      _ ≤ a * (b' * q x) := by gcongr; exact hq.ge x
      _ = _ := by ring
  have k2 : ‖y‖ / q y ≤ b' := by rw [div_le_iff₀ qy]; exact hq.ge y
  have t1 : ‖(p x / q x) • (x - y)‖ ≤ a * b' * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
  have t2 : ‖(p x * (q y - q x) / (q x * q y)) • y‖ ≤ a * b' * b' * a' * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos px, abs_of_pos (mul_pos qx qy)]
    have l := hq.lip y x
    rw [norm_sub_rev] at l
    calc p x * |q y - q x| / (q x * q y) * ‖y‖ = (p x / q x) * (‖y‖ / q y) * |q y - q x| := by
          field_simp
      _ ≤ (a * b') * b' * (a' * ‖x - y‖) := by gcongr
      _ = _ := by ring
  have t3 : ‖((p x - p y) / q y) • y‖ ≤ a * b' * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos qy]
    calc |p x - p y| / q y * ‖y‖ = |p x - p y| * (‖y‖ / q y) := by field_simp
      _ ≤ (a * ‖x - y‖) * b' := by gcongr; exact hp.lip x y
      _ = _ := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith

theorem q_R {p q : E → ℝ} {a b a' b' : ℝ} (hp : Rad p a b) (hq : Rad q a' b') (hb : 0 < b) (hb' : 0 < b')
    (x : E) : q (R p q x) = p x := by
  by_cases hx : x = 0
  · subst hx; simp [R, hp.zero, hq.zero]
  have q0 := hq.pos hb' hx
  have p0 := hp.pos hb hx
  rw [R, hq.hom _ _ (by positivity)]
  field_simp

theorem R_R {p q : E → ℝ} {a b a' b' : ℝ} (hp : Rad p a b) (hq : Rad q a' b') (hb : 0 < b) (hb' : 0 < b')
    (x : E) : R q p (R p q x) = x := by
  by_cases hx : x = 0
  · subst hx; simp [R]
  have q0 := hq.pos hb' hx
  have p0 := hp.pos hb hx
  have h1 : p (R p q x) = p x / q x * p x := by rw [R, hp.hom _ _ (by positivity)]
  rw [show R q p (R p q x) = (q (R p q x) / p (R p q x)) • R p q x from rfl, q_R hp hq hb hb', h1, R,
    smul_smul]
  have : p x / (p x / q x * p x) * (p x / q x) = 1 := by field_simp
  rw [this, one_smul]

theorem rad_norm : Rad (fun x : E => ‖x‖) 1 1 where
  hom t x ht := by rw [norm_smul, Real.norm_of_nonneg ht]
  lip x y := by rw [one_mul]; exact abs_norm_sub_norm_le x y
  le x := by simp
  ge x := by simp

/-- The gauge of a bounded set that is star-shaped with respect to a ball around `0`. -/
theorem rad_gauge {s : Set E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hb : Metric.ball (0 : E) r ⊆ s)
    (hs : s ⊆ Metric.closedBall 0 ρ) (hst : ∀ y ∈ Metric.ball (0 : E) r, StarConvex ℝ y s) :
    Rad (gauge s) r⁻¹ ρ := by
  have hab : Absorbent ℝ s := absorbent_nhds_zero (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hb)
  have hle : ∀ x, gauge s x ≤ r⁻¹ * ‖x‖ := fun x => by
    have := mul_gauge_le_norm (x := x) hb
    rw [inv_mul_eq_div, le_div_iff₀ hr]; linarith
  have key : ∀ y z, gauge s (y + z) ≤ gauge s y + r⁻¹ * ‖z‖ := by
    intro y z
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨a, ha, ha', u, hu, rfl⟩ := exists_lt_of_gauge_lt hab (lt_add_of_pos_right (gauge s y) (half_pos hε))
    set b := r⁻¹ * ‖z‖ + ε / 4 with hbdef
    have b0 : 0 < b := by positivity
    have hw : b⁻¹ • z ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_lt_iff₀ b0, hbdef]
      have : r * (r⁻¹ * ‖z‖ + ε / 4) = ‖z‖ + r * ε / 4 := by field_simp
      rw [this]
      have : 0 < r * ε / 4 := by positivity
      linarith
    have hm := hst _ hw hu (a := b / (a + b)) (b := a / (a + b)) (by positivity) (by positivity)
      (by field_simp; ring)
    have : gauge s (a • u + z) ≤ a + b := by
      refine gauge_le_of_mem (by positivity) ⟨_, hm, ?_⟩
      simp only [smul_add, smul_smul]
      have e1 : (a + b) * (b / (a + b) * b⁻¹) = 1 := by field_simp
      have e2 : (a + b) * (a / (a + b)) = a := by field_simp
      rw [← mul_assoc] at e1
      simp only [← mul_assoc] at *
      rw [e1, e2, one_smul, add_comm]
    simp only at *
    linarith
  refine ⟨fun t x ht => ?_, fun x y => ?_, hle, fun x => ?_⟩
  · rw [gauge_smul_of_nonneg ht, smul_eq_mul]
  · rw [abs_sub_le_iff]
    constructor
    · have := key y (x - y)
      rw [add_sub_cancel] at this; linarith
    · have := key x (y - x)
      rw [add_sub_cancel, norm_sub_rev] at this; linarith
  · have := le_gauge_of_subset_closedBall (x := x) hab hρ.le hs
    rw [div_le_iff₀ hρ] at this; linarith

end radial

theorem star_case {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hbd : Bornology.IsBounded Ω) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hst : ∀ y ∈ Metric.ball c r, StarConvex ℝ y Ω) : BiLipToBall Ω := by
  obtain ⟨z, hz⟩ := hne
  let s : Set (EuclideanSpace ℝ (Fin n)) := (fun x => c + x) ⁻¹' Ω
  have hso : IsOpen s := ho.preimage (by fun_prop)
  have hst' : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, StarConvex ℝ y s := by
    intro y hy x hx a b ha hb hab
    have h1 : c + y ∈ Metric.ball c r := by simpa using hy
    have := hst _ h1 hx ha hb hab
    show c + (a • y + b • x) ∈ Ω
    convert this using 1
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hz' : z - c ∈ s := by show c + (z - c) ∈ Ω; simpa using hz
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ s := fun y hy => by
    have := hst' y hy hz' (a := 1) (b := 0) zero_le_one le_rfl (by norm_num)
    simpa using this
  obtain ⟨ρ0, hρ0⟩ := hbd.subset_closedBall c
  have hsub : s ⊆ Metric.closedBall 0 (max ρ0 1) := fun x hx => by
    have := hρ0 (show c + x ∈ Ω from hx)
    simp only [Metric.mem_closedBall, dist_self_add_left, dist_zero_right] at this ⊢
    exact this.trans (le_max_left _ _)
  have hρ : (0 : ℝ) < max ρ0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ρ := max ρ0 1
  have hg := rad_gauge hr hρ hball hsub hst'
  have hn := rad_norm (E := EuclideanSpace ℝ (Fin n))
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hmem : ∀ x, x ∈ s ↔ gauge s x < 1 := fun x => by
    refine ⟨fun h => gauge_lt_one_of_mem_of_isOpen hso h, fun h => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_openSegment_of_gauge_lt_one
      (absorbent_nhds_zero (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball)) h
    exact (hst' 0 (Metric.mem_ball_self hr)).openSegment_subset hy hxy
  let F := R (gauge s) (fun x => ‖x‖)
  let G := R (fun x => ‖x‖) (gauge s)
  have hFn : ∀ x, ‖F x‖ = gauge s x := q_R hg hn hρ one_pos
  have hGF : ∀ x, G (F x) = x := R_R hg hn hρ one_pos
  have hFG : ∀ x, F (G x) = x := R_R hn hg one_pos hρ
  have hGn : ∀ x, gauge s (G x) = ‖x‖ := q_R hn hg one_pos hρ
  have lF := R_lip hg hn hri hρ one_pos one_pos
  have lG := R_lip hn hg one_pos one_pos hri hρ
  set K1 := r⁻¹ * 1 + r⁻¹ * 1 * 1 * 1 + r⁻¹ * 1
  set K2 := 1 * ρ + 1 * ρ * ρ * r⁻¹ + 1 * ρ
  have hK1 : 0 < K1 := by positivity
  have hK2 : 0 < K2 := by positivity
  refine ⟨fun x => ⟨F (x.1 - c), ?_⟩, K1 + K2, by positivity, ?_, ?_⟩
  · rw [mem_ball_zero_iff, hFn, ← hmem]
    show c + (x.1 - c) ∈ Ω
    simpa using x.2
  · rintro ⟨y, hy⟩
    refine ⟨⟨c + G y, ?_⟩, ?_⟩
    · show G y ∈ s
      rw [hmem, hGn]; simpa using hy
    · apply Subtype.ext
      simp [hFG]
  · intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := lF (x.1 - c) (y.1 - c)
    have h2 := lG (F (x.1 - c)) (F (y.1 - c))
    change ‖G (F _) - G (F _)‖ ≤ _ at h2
    rw [hGF, hGF] at h2
    rw [sub_sub_sub_cancel_right] at h1 h2
    constructor
    · rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      refine h2.trans ?_
      rw [mul_comm]
      gcongr; linarith
    · refine h1.trans ?_
      gcongr; linarith

theorem convex_case {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hbd : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) : BiLipToBall Ω := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho z hz
  exact star_case Ω ho ⟨z, hz⟩ hbd z r hr fun y hy => hc.starConvex (h hy)

theorem bdd {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (h : BiLipToBall Ω) : Bornology.IsBounded Ω := by
  obtain ⟨f, K, hK, -, hf⟩ := h
  refine Metric.isBounded_iff.2 ⟨K * 2, fun x hx y hy => ?_⟩
  have h1 := (hf ⟨x, hx⟩ ⟨y, hy⟩).1
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hK, Subtype.dist_eq, Subtype.dist_eq] at h1
  have h2 : dist (f ⟨x, hx⟩).1 (f ⟨y, hy⟩).1 ≤ 2 := by
    have a := (f ⟨x, hx⟩).2
    have b := (f ⟨y, hy⟩).2
    rw [Metric.mem_ball] at a b
    have := dist_triangle_right (f ⟨x, hx⟩).1 (f ⟨y, hy⟩).1 0
    linarith
  simp only at h1
  nlinarith

theorem cube_open (n : ℕ) : IsOpen (cube n) := by
  have : cube n = ⋂ i, {x : EuclideanSpace ℝ (Fin n) | |x i| < 1} := by ext; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem cube_convex (n : ℕ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_lt.1 (hx i)
  have h2 := abs_lt.1 (hy i)
  have e : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [e, abs_lt]
  have := (convex_Ioo (-1 : ℝ) 1) h1 h2 ha hb hab
  simpa using this

theorem cube_bdd (n : ℕ) : Bornology.IsBounded (cube n) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(∑ _i : Fin n, 1), fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  gcongr with i
  have := hx i
  rw [Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) this.le

theorem cube_not_C1 (n : ℕ) (hn : 2 ≤ n) : ¬ HasC1Boundary (cube n) := by
  intro H
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => 1
  have hci : ∀ i, c i = 1 := fun i => rfl
  have i0 : Fin n := ⟨0, by omega⟩
  have hc : c ∉ cube n := fun h => by simpa [hci] using h i0
  have hcl : c ∈ closure (cube n) := by
    have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]; simp
    have := map_mem_closure (f := fun s : ℝ => s • c) (t := cube n) (by fun_prop) h1 (fun s hs i => by
      have : (s • c) i = s := by simp [hci]
      rw [this, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    simpa using this
  have hfr : c ∈ frontier (cube n) := by
    rw [(cube_open n).frontier_eq]; exact ⟨hcl, hc⟩
  obtain ⟨N, g, hN, hcN, hg, hg0, hD, hiff⟩ := H c hfr
  have hd : DifferentiableAt ℝ g c := (hg.contDiffAt (hN.mem_nhds hcN)).differentiableAt (by simp)
  -- along directions with a nonnegative coordinate `g` does not increase
  have key : ∀ v : EuclideanSpace ℝ (Fin n), (∃ i, 0 ≤ v i) → fderiv ℝ g c v ≤ 0 := by
    rintro v ⟨i, hi⟩
    have h1 : HasDerivAt (fun t : ℝ => c + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
    have h2 : HasDerivAt (fun t : ℝ => g (c + t • v)) (fderiv ℝ g c v) 0 := by
      have h3 : HasFDerivAt g (fderiv ℝ g c) (c + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h1
    have h4 := h2.hasDerivWithinAt (s := Set.Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h4
    refine le_of_tendsto h4 ?_
    have hev : ∀ᶠ t : ℝ in nhds 0, c + t • v ∈ N := by
      have : Filter.Tendsto (fun t : ℝ => c + t • v) (nhds 0) (nhds c) := by
        simpa using h1.continuousAt.tendsto
      exact this.eventually (hN.mem_nhds hcN)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have : ¬ (0 < g (c + t • v)) := fun h => by
      have := abs_lt.1 ((hiff _ ht).2 h i)
      have e : (c + t • v) i = 1 + t * v i := by simp [hci]
      rw [e] at this
      nlinarith [mul_nonneg ht0'.le hi, this.2]
    rw [slope_def_field]
    simp only [zero_smul, add_zero, hg0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 this) ht0'.le
  apply hD
  have hb : ∀ i, fderiv ℝ g c (EuclideanSpace.single i 1) = 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    have h1 := key (EuclideanSpace.single i 1) ⟨j, by simp [hj]⟩
    have h2 := key (-EuclideanSpace.single i 1) ⟨j, by simp [hj]⟩
    rw [map_neg] at h2
    linarith
  ext v
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp [hb]

end MO207466C2

open OMA.S_mo_207466_c2 MO207466C2 in
theorem OMA.solution : type_of% @OMA.S_mo_207466_c2.main := by
  intro n
  refine ⟨fun Ω ho hne hbd ⟨c, r, hr, h⟩ => star_case Ω ho hne hbd c r hr h,
    fun Ω ho hne hbd hc => convex_case Ω ho hne hbd hc, fun Ω h => bdd Ω h, fun hn => ⟨?_, cube_not_C1 n hn⟩⟩
  exact convex_case _ (cube_open n) ⟨0, fun i => by simp⟩ (cube_bdd n) (cube_convex n)

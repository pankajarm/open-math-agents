import OMAStatements.S_mo_361983_c2
import Mathlib

namespace P361983
open Set Filter Topology OMA.S_mo_361983_c2

/-- solutions of `c u'' = (V - E) u` on the closed interval -/
structure Sol (c : ℝ) (V : ℝ → ℝ) (a b E : ℝ) (u : ℝ → ℝ) : Prop where
  d1 : ∀ t, HasDerivAt u (deriv u t) t
  d2 : ∀ t, HasDerivAt (deriv u) (deriv (deriv u) t) t
  eq : ∀ t ∈ Icc a b, c * deriv (deriv u) t = (V t - E) * u t

variable {c : ℝ} {V : ℝ → ℝ} {a b E F : ℝ} {u v : ℝ → ℝ}

lemma Sol.cont (h : Sol c V a b E u) : Continuous u :=
  continuous_iff_continuousAt.2 fun t => (h.d1 t).continuousAt

lemma sol_of (hab : a < b) (hV : ContinuousOn V (Icc a b)) (h : Eigenfunction c V a b E u) :
    Sol c V a b E u := by
  obtain ⟨hu, -, -, -, he⟩ := h
  have h1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv u) := by
    have : ContDiff ℝ (1 + 1) u := by simpa [one_add_one_eq_two] using hu
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have h3 : Continuous (deriv (deriv u)) := h2.continuous_deriv le_rfl
  refine ⟨fun t => (h1 t).hasDerivAt, fun t => (h2.differentiable (by norm_num) t).hasDerivAt, ?_⟩
  have : EqOn (fun t => c * deriv (deriv u) t) (fun t => (V t - E) * u t) (Icc a b) := by
    refine EqOn.of_subset_closure (s := Ioo a b) (fun t ht => ?_) ?_ ?_ Ioo_subset_Icc_self ?_
    · have := he t ht
      show c * deriv (deriv u) t = (V t - E) * u t
      linarith
    · exact (continuous_const.mul h3).continuousOn
    · exact (hV.sub continuousOn_const).mul hu.continuous.continuousOn
    · rw [closure_Ioo hab.ne]
  exact this

/-- a solution with zero Cauchy data vanishes -/
lemma unique (hc : 0 < c) (hV : ContinuousOn V (Icc a b)) (h : Sol c V a b E u) {x : ℝ}
    (hx : x ∈ Icc a b) (h0 : u x = 0) (h1 : deriv u x = 0) : ∀ t ∈ Icc a b, u t = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hV.sub (continuousOn_const (c := E))).div_const c)
  let K := 1 + M
  let W : ℝ → ℝ := fun t => u t ^ 2 + deriv u t ^ 2
  have hW : ∀ t, HasDerivAt W (2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t) t := by
    intro t
    have := ((h.d1 t).pow 2).add ((h.d2 t).pow 2)
    exact this.congr_deriv (by push_cast; ring)
  have hb : ∀ t ∈ Icc a b, |2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t| ≤ K * W t := by
    intro t ht
    have h2 : deriv (deriv u) t = (V t - E) / c * u t := by
      have := h.eq t ht
      field_simp
      linarith
    have h3 := hM t ht
    rw [Real.norm_eq_abs] at h3
    have h4 : 2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t =
        (1 + (V t - E) / c) * (2 * u t * deriv u t) := by rw [h2]; ring
    rw [h4, abs_mul]
    have h5 : |1 + (V t - E) / c| ≤ K := (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl h3)
    have h6 : |2 * u t * deriv u t| ≤ W t := by
      rw [abs_le]
      constructor <;> simp only [W] <;> nlinarith [sq_nonneg (u t + deriv u t), sq_nonneg (u t - deriv u t)]
    exact mul_le_mul h5 h6 (abs_nonneg _) ((abs_nonneg _).trans h5)
  have hW0 : W x = 0 := by simp [W, h0, h1]
  have hexp : ∀ s t : ℝ, HasDerivAt (fun t => Real.exp (s * t)) (s * Real.exp (s * t)) t := by
    intro s t
    have := ((hasDerivAt_id t).const_mul s).exp
    simpa [mul_comm] using this
  have hder : ∀ s t : ℝ, HasDerivAt (fun t => W t * Real.exp (s * t))
      ((2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t + s * W t) * Real.exp (s * t)) t := by
    intro s t
    exact ((hW t).mul (hexp s t)).congr_deriv (by ring)
  have key : ∀ t ∈ Icc a b, W t ≤ 0 := by
    intro t ht
    rcases le_total x t with hxt | hxt
    · have hanti : AntitoneOn (fun t => W t * Real.exp (-K * t)) (Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun s _ => (hder _ s).continuousAt.continuousWithinAt)
          (fun s _ => (hder _ s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [(hder _ s).deriv]
        have := (abs_le.1 (hb s (interior_subset hs))).2
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      have := hanti hx ht hxt
      simp only [hW0, zero_mul] at this
      exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
    · have hmono : MonotoneOn (fun t => W t * Real.exp (K * t)) (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s _ => (hder _ s).continuousAt.continuousWithinAt)
          (fun s _ => (hder _ s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [(hder _ s).deriv]
        have := (abs_le.1 (hb s (interior_subset hs))).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have := hmono ht hx hxt
      simp only [hW0, zero_mul] at this
      exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
  intro t ht
  have := key t ht
  have h2 : u t ^ 2 ≤ 0 := by
    have h3 := sq_nonneg (deriv u t)
    simp only [W] at this
    linarith
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))

lemma simple (hc : 0 < c) (hab : a < b) (hV : ContinuousOn V (Icc a b)) (h : Eigenfunction c V a b E u) :
    ∀ x ∈ Icc a b, u x = 0 → deriv u x ≠ 0 := by
  intro x hx h0 h1
  obtain ⟨y, hy, hne⟩ := h.2.2.2.1
  exact hne (unique hc hV (sol_of hab hV h) hx h0 h1 y (Ioo_subset_Icc_self hy))

lemma zeros_finite (hc : 0 < c) (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (h : Eigenfunction c V a b E u) : {x ∈ Icc a b | u x = 0}.Finite := by
  by_contra hinf
  have hs := sol_of hab hV h
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (fun t ht => ht.1)
  have hcl : IsClosed {t : ℝ | u t = 0} := isClosed_eq hs.cont continuous_const
  have h0 : u x = 0 := by
    have h1 : AccPt x (𝓟 {t : ℝ | u t = 0}) := hacc.mono (principal_mono.2 fun t ht => ht.2)
    have := h1.clusterPt
    have h2 := mem_closure_iff_clusterPt.2 this
    rw [hcl.closure_eq] at h2
    exact h2
  have h2 := (hs.d1 x).eventually_ne (c := 0) (simple hc hab hV h x hx h0)
  rw [accPt_iff_frequently_nhdsNE] at hacc
  obtain ⟨t, ht, ht'⟩ := (hacc.and_eventually h2).exists
  exact ht' ht.2

/-- Sturm comparison, positive case -/
lemma sturm_pos (hc : 0 < c) (hu : Sol c V a b E u) (hv : Sol c V a b F v) (hEF : E < F) {x y : ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hx : u x = 0) (hy : u y = 0)
    (hup : ∀ t ∈ Ioo x y, 0 < u t) (hvp : ∀ t ∈ Ioo x y, 0 < v t) : False := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
  have hder : ∀ t, HasDerivAt (fun t => deriv u t * v t - u t * deriv v t)
      (deriv (deriv u) t * v t - u t * deriv (deriv v) t) t := by
    intro t
    exact (((hu.d2 t).mul (hv.d1 t)).sub ((hu.d1 t).mul (hv.d2 t))).congr_deriv (by ring)
  have hmono : StrictMonoOn (fun t => deriv u t * v t - u t * deriv v t) (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t).deriv]
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have h1 := hu.eq t ht'
    have h2 := hv.eq t ht'
    have h3 : c * (deriv (deriv u) t * v t - u t * deriv (deriv v) t) = (F - E) * (u t * v t) := by
      linear_combination v t * h1 - u t * h2
    have h4 : 0 < (F - E) * (u t * v t) :=
      mul_pos (sub_pos.2 hEF) (mul_pos (hup t ht) (hvp t ht))
    rw [← h3] at h4
    exact pos_of_mul_pos_right h4 hc.le
  have h1 := hmono (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
  simp only [hx, hy, zero_mul, sub_zero] at h1
  have hcl : Icc x y ⊆ {t | 0 ≤ v t} := by
    rw [← closure_Ioo hxy.ne]
    exact closure_minimal (fun t ht => (hvp t ht).le) (isClosed_le continuous_const hv.cont)
  have hvx : 0 ≤ v x := hcl (left_mem_Icc.2 hxy.le)
  have hvy : 0 ≤ v y := hcl (right_mem_Icc.2 hxy.le)
  have hux : 0 ≤ deriv u x := by
    have h := (hu.d1 x).hasDerivWithinAt (s := Ioi x)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
    refine ge_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsGT hxy] with t ht
    rw [slope_def_field, hx, sub_zero]
    exact div_nonneg (hup t ht).le (sub_nonneg.2 ht.1.le)
  have huy : deriv u y ≤ 0 := by
    have h := (hu.d1 y).hasDerivWithinAt (s := Iio y)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
    refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT hxy] with t ht
    rw [slope_def_field, hy, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hup t ht).le (sub_nonpos.2 ht.2.le)
  have h2 := mul_nonneg hux hvx
  have h3 := mul_nonpos_of_nonpos_of_nonneg huy hvy
  linarith

lemma Sol.neg (h : Sol c V a b E u) : Sol c V a b E (fun t => -u t) := by
  have h1 : deriv (fun t => -u t) = fun t => -deriv u t := funext fun t => (h.d1 t).neg.deriv
  have h2 : deriv (deriv fun t => -u t) = fun t => -deriv (deriv u) t := by
    rw [h1]; exact funext fun t => (h.d2 t).neg.deriv
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [h1]; exact (h.d1 t).neg
  · rw [h2, h1]; exact (h.d2 t).neg
  · rw [h2]; have := h.eq t ht; linarith

lemma sign (hu : Continuous u) {x y : ℝ} (h : ∀ t ∈ Ioo x y, u t ≠ 0) :
    (∀ t ∈ Ioo x y, 0 < u t) ∨ ∀ t ∈ Ioo x y, 0 < -u t := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩ := hc
  obtain ⟨z, hz, hz'⟩ := isPreconnected_Ioo.intermediate_value hs ht hu.continuousOn
    (show (0 : ℝ) ∈ Icc (u s) (u t) from ⟨hs', by linarith⟩)
  exact h z hz hz'

lemma sturm (hc : 0 < c) (hu : Sol c V a b E u) (hv : Sol c V a b F v) (hEF : E < F) {x y : ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hx : u x = 0) (hy : u y = 0)
    (hup : ∀ t ∈ Ioo x y, u t ≠ 0) : ∃ t ∈ Ioo x y, v t = 0 := by
  by_contra hne
  push Not at hne
  rcases sign hu.cont hup with h1 | h1 <;> rcases sign hv.cont hne with h2 | h2
  · exact sturm_pos hc hu hv hEF hax hxy hyb hx hy h1 h2
  · exact sturm_pos hc hu hv.neg hEF hax hxy hyb hx hy h1 h2
  · exact sturm_pos hc hu.neg hv hEF hax hxy hyb (by simp [hx]) (by simp [hy]) h1 h2
  · exact sturm_pos hc hu.neg hv.neg hEF hax hxy hyb (by simp [hx]) (by simp [hy]) h1 h2

lemma nodes_finite (hc : 0 < c) (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (h : Eigenfunction c V a b E u) : (nodes a b u).Finite :=
  (zeros_finite hc hab hV h).subset fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩

lemma increase (hc : 0 < c) (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (hu : Eigenfunction c V a b E u) (hv : Eigenfunction c V a b F v) (hEF : E < F) :
    (nodes a b u).ncard < (nodes a b v).ncard := by
  have hfin := zeros_finite hc hab hV hu
  have key : ∀ z ∈ insert a (nodes a b u), ∃ t ∈ nodes a b v, z < t ∧ ∀ s, z < s → s ≤ t → u s ≠ 0 := by
    intro z hz
    have hz' : a ≤ z ∧ z < b ∧ u z = 0 := by
      rcases hz with rfl | hz
      · exact ⟨le_rfl, hab, hu.2.1⟩
      · exact ⟨hz.1.1.le, hz.1.2, hz.2⟩
    obtain ⟨h1, h2, h3⟩ := hz'
    have hN : {x ∈ Icc a b | u x = 0 ∧ z < x}.Finite := hfin.subset fun x hx => ⟨hx.1, hx.2.1⟩
    obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ id hN ⟨b, right_mem_Icc.2 hab.le, hu.2.2.1, h2⟩
    have hgap : ∀ t ∈ Ioo z y, u t ≠ 0 := fun t ht h0 =>
      absurd (hmin t ⟨⟨h1.trans ht.1.le, ht.2.le.trans hy.1.2⟩, h0, ht.1⟩) (not_le.2 ht.2)
    obtain ⟨t, ht, hvt⟩ := sturm hc (sol_of hab hV hu) (sol_of hab hV hv) hEF h1 hy.2.2 hy.1.2 h3
      hy.2.1 hgap
    exact ⟨t, ⟨⟨h1.trans_lt ht.1, ht.2.trans_le hy.1.2⟩, hvt⟩, ht.1,
      fun s hs hst => hgap s ⟨hs, hst.trans_lt ht.2⟩⟩
  choose! f hf hlt hno using key
  have hzero : ∀ z ∈ insert a (nodes a b u), u z = 0 := by
    rintro z (rfl | hz)
    · exact hu.2.1
    · exact hz.2
  have hinj : InjOn f (insert a (nodes a b u)) := by
    intro z hz w hw he
    rcases lt_trichotomy z w with h | h | h
    · exact absurd (hzero w hw) (hno z hz w h (he ▸ (hlt w hw).le))
    · exact h
    · exact absurd (hzero z hz) (hno w hw z h (he ▸ (hlt z hz).le))
  have hle := ncard_le_ncard_of_injOn f hf hinj (nodes_finite hc hab hV hv)
  have ha : a ∉ nodes a b u := fun h => lt_irrefl a h.1.1
  rw [ncard_insert_of_notMem ha (nodes_finite hc hab hV hu)] at hle
  omega

lemma lower_bound (hc : 0 < c) (hab : a < b) (hV : ContinuousOn V (Icc a b)) :
    ∀ (n : ℕ) (S : Finset ℝ) (E : ℝ) (u : ℝ → ℝ), S.card = n → Eigenfunction c V a b E u →
      (∀ F ∈ S, F ∈ lower c V a b E) → S.card ≤ (nodes a b u).ncard := by
  intro n
  induction n with
  | zero => intro S E u h _ _; omega
  | succ n ih =>
    intro S E u hS hu hl
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hF, v, hv⟩ := hl _ (S.max'_mem hne)
    have h1 := ih (S.erase (S.max' hne)) (S.max' hne) v
      (by rw [Finset.card_erase_of_mem (S.max'_mem hne)]; omega) hv (fun G hG =>
        ⟨S.lt_max'_of_mem_erase_max' hne hG, (hl G (Finset.mem_of_mem_erase hG)).2⟩)
    have h2 := increase hc hab hV hv hu hF
    rw [Finset.card_erase_of_mem (S.max'_mem hne)] at h1
    omega

lemma lower_fin (hc : 0 < c) (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (hu : Eigenfunction c V a b E u) :
    (lower c V a b E).Finite ∧ (lower c V a b E).ncard ≤ (nodes a b u).ncard := by
  have hfin : (lower c V a b E).Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((nodes a b u).ncard + 1)
    have := lower_bound hc hab hV _ S E u rfl hu (fun F hF => hS hF)
    omega
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card _ hfin]
  exact lower_bound hc hab hV _ _ E u rfl hu (fun F hF => hfin.mem_toFinset.1 hF)

/-! ### the box -/

lemma sin_d1 (A w a : ℝ) (t : ℝ) :
    HasDerivAt (fun t => A * Real.sin (w * (t - a))) (A * w * Real.cos (w * (t - a))) t := by
  have h1 : HasDerivAt (fun t => w * (t - a)) w t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul w
  exact ((h1.sin).const_mul A).congr_deriv (by ring)

lemma sin_d2 (A w a : ℝ) (t : ℝ) :
    HasDerivAt (fun t => A * w * Real.cos (w * (t - a))) (-(w ^ 2) * (A * Real.sin (w * (t - a)))) t := by
  have h1 : HasDerivAt (fun t => w * (t - a)) w t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul w
  exact ((h1.cos).const_mul (A * w)).congr_deriv (by ring)

lemma sin_deriv (A w a : ℝ) : deriv (fun t => A * Real.sin (w * (t - a))) =
    fun t => A * w * Real.cos (w * (t - a)) := funext fun t => (sin_d1 A w a t).deriv

lemma sin_deriv2 (A w a : ℝ) : deriv (deriv fun t => A * Real.sin (w * (t - a))) =
    fun t => -(w ^ 2) * (A * Real.sin (w * (t - a))) := by
  rw [sin_deriv]; exact funext fun t => (sin_d2 A w a t).deriv

/-- zeros of the box functions -/
lemma sin_zero (hab : a < b) (n : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) :
    Real.sin ((n + 1) * Real.pi / (b - a) * (t - a)) = 0 ↔
      ∃ j : ℕ, j < n ∧ t = a + (j + 1) * (b - a) / (n + 1) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hpi := Real.pi_pos
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (m : ℝ) * (b - a) = (n + 1) * (t - a) := by
      field_simp at hm
      linarith
    have h2 : (0 : ℝ) < m := by
      have : 0 < (m : ℝ) * (b - a) := by rw [h1]; exact mul_pos hn (sub_pos.2 ht.1)
      exact pos_of_mul_pos_left this hL.le
    have h3 : (m : ℝ) < n + 1 := by
      have : (m : ℝ) * (b - a) < (n + 1) * (b - a) := by
        rw [h1]; exact mul_lt_mul_of_pos_left (by linarith [ht.2]) hn
      exact lt_of_mul_lt_mul_right this hL.le
    have h2' : 0 < m := by exact_mod_cast h2
    have h3' : m < n + 1 := by exact_mod_cast h3
    refine ⟨(m - 1).toNat, by omega, ?_⟩
    have h4 : (((m - 1).toNat : ℕ) : ℝ) = m - 1 := by
      have : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [h4]
    field_simp
    linarith
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, ?_⟩
    push_cast
    field_simp
    ring

lemma sin_eig (hab : a < b) (v₀ : ℝ) (n : ℕ) :
    Eigenfunction c (fun _ => v₀) a b (v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2)
      (fun t => 1 * Real.sin ((n + 1) * Real.pi / (b - a) * (t - a))) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by fun_prop, by simp, ?_, ?_, ?_⟩
  · have : (n + 1) * Real.pi / (b - a) * (b - a) = ((n + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp
    simp only [this, Real.sin_nat_mul_pi, mul_zero]
  · have hpos : 0 < (b - a) / (2 * (n + 1)) := by positivity
    have hlt : (b - a) / (2 * (n + 1)) < b - a := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨a + (b - a) / (2 * (n + 1)), ⟨by linarith, by linarith⟩, ?_⟩
    have : (n + 1) * Real.pi / (b - a) * (a + (b - a) / (2 * (n + 1)) - a) = Real.pi / 2 := by
      field_simp; ring
    simp only [this, Real.sin_pi_div_two]
    norm_num
  · intro x _
    rw [sin_deriv2]
    ring

/-- every eigenfunction of the box is a multiple of one of the sine functions -/
lemma box_class (hc : 0 < c) (hab : a < b) {v₀ : ℝ} (h : Eigenfunction c (fun _ => v₀) a b E u) :
    ∃ n : ℕ, E = v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2 ∧
      ∃ A, A ≠ 0 ∧ ∀ t ∈ Icc a b, u t = A * Real.sin ((n + 1) * Real.pi / (b - a) * (t - a)) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hV : ContinuousOn (fun _ : ℝ => v₀) (Icc a b) := continuousOn_const
  have hpi := Real.pi_pos
  have hE : v₀ < E := by
    by_contra hE
    push Not at hE
    have h0 := sin_eig (c := c) hab v₀ 0
    have h1 : E < v₀ + c * (((0 : ℕ) + 1) * Real.pi / (b - a)) ^ 2 := by
      have : 0 < c * (((0 : ℕ) + 1) * Real.pi / (b - a)) ^ 2 := by positivity
      linarith
    have h2 := increase hc hab hV h h0 h1
    have h3 : nodes a b (fun t => 1 * Real.sin (((0 : ℕ) + 1) * Real.pi / (b - a) * (t - a))) = ∅ := by
      ext t
      constructor
      · rintro ⟨ht, h0⟩
        beta_reduce at h0
        rw [one_mul, sin_zero hab 0 t ht] at h0
        obtain ⟨j, hj, -⟩ := h0
        omega
      · intro h; exact h.elim
    rw [h3, ncard_empty] at h2
    omega
  have hs := sol_of hab hV h
  let w := Real.sqrt ((E - v₀) / c)
  have hk : 0 < (E - v₀) / c := div_pos (sub_pos.2 hE) hc
  have hw : 0 < w := Real.sqrt_pos.2 hk
  have hw2 : c * w ^ 2 = E - v₀ := by
    rw [Real.sq_sqrt hk.le]; field_simp
  let A := deriv u a / w
  have hD : ∀ t ∈ Icc a b, u t - A * Real.sin (w * (t - a)) = 0 := by
    have hd1 : deriv (fun t => u t - A * Real.sin (w * (t - a))) =
        fun t => deriv u t - A * w * Real.cos (w * (t - a)) :=
      funext fun t => ((hs.d1 t).sub (sin_d1 A w a t)).deriv
    have hd2 : deriv (deriv fun t => u t - A * Real.sin (w * (t - a))) =
        fun t => deriv (deriv u) t - -(w ^ 2) * (A * Real.sin (w * (t - a))) := by
      rw [hd1]; exact funext fun t => ((hs.d2 t).sub (sin_d2 A w a t)).deriv
    have hsol : Sol c (fun _ => v₀) a b E (fun t => u t - A * Real.sin (w * (t - a))) := by
      refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
      · rw [hd1]; exact (hs.d1 t).sub (sin_d1 A w a t)
      · rw [hd2, hd1]; exact (hs.d2 t).sub (sin_d2 A w a t)
      · rw [hd2]
        have := hs.eq t ht
        linear_combination this + (A * Real.sin (w * (t - a))) * hw2
    refine unique hc hV hsol (left_mem_Icc.2 hab.le) ?_ ?_
    · simp [h.2.1]
    · rw [hd1]
      have : A * w = deriv u a := div_mul_cancel₀ _ hw.ne'
      simp [this]
  have hA : A ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hne⟩ := h.2.2.2.1
    have := hD y (Ioo_subset_Icc_self hy)
    rw [h0, zero_mul, sub_zero] at this
    exact hne this
  have hsin : Real.sin (w * (b - a)) = 0 := by
    have := hD b (right_mem_Icc.2 hab.le)
    rw [h.2.2.1, zero_sub, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hA
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
  have hm0 : 0 < m := by
    have : 0 < (m : ℝ) * Real.pi := by rw [hm]; exact mul_pos hw hL
    exact_mod_cast pos_of_mul_pos_left this hpi.le
  have h4 : (((m - 1).toNat : ℕ) : ℝ) = m - 1 := by
    have : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hww : ((((m - 1).toNat : ℕ) : ℝ) + 1) * Real.pi / (b - a) = w := by
    rw [h4, sub_add_cancel, hm]; field_simp
  refine ⟨(m - 1).toNat, by rw [hww]; linarith, A, hA, fun t ht => ?_⟩
  rw [hww]
  exact sub_eq_zero.1 (hD t ht)

lemma level_mono (hc : 0 < c) (hab : a < b) (v₀ : ℝ) :
    StrictMono fun n : ℕ => v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2 := by
  intro m n hmn
  have hL : 0 < b - a := sub_pos.2 hab
  have hpi := Real.pi_pos
  have h : (m : ℝ) < n := by exact_mod_cast hmn
  dsimp only
  gcongr

lemma box_nodes (hc : 0 < c) (hab : a < b) (v₀ : ℝ) (n : ℕ)
    (h : Eigenfunction c (fun _ => v₀) a b (v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2) u) :
    (nodes a b u).ncard = n := by
  obtain ⟨m, hm, A, hA, hu⟩ := box_class hc hab h
  obtain rfl : n = m := (level_mono hc hab v₀).injective hm
  have hL : 0 < b - a := sub_pos.2 hab
  have hn : (0 : ℝ) < n + 1 := by positivity
  let g : ℕ → ℝ := fun j => a + (j + 1) * (b - a) / (n + 1)
  have hg : Function.Injective g := by
    intro i j hij
    simp only [g] at hij
    field_simp at hij
    have : (i : ℝ) = j := by nlinarith
    exact_mod_cast this
  have : nodes a b u = g '' (Finset.range n : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨ht, h0⟩
      rw [hu t (Ioo_subset_Icc_self ht), mul_eq_zero, sin_zero hab n t ht] at h0
      obtain ⟨j, hj, rfl⟩ := h0.resolve_left hA
      exact ⟨j, by simpa using hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < n := by simpa using hj
      have hjr : (j : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ hj'
      have ht : g j ∈ Ioo a b := by
        have h1 : 0 < ((j : ℝ) + 1) * (b - a) / (n + 1) := by positivity
        have h2 : ((j : ℝ) + 1) * (b - a) / (n + 1) < b - a := by
          rw [div_lt_iff₀ hn]; nlinarith
        simp only [g]
        constructor <;> linarith
      refine ⟨ht, ?_⟩
      rw [hu _ (Ioo_subset_Icc_self ht), (sin_zero hab n _ ht).2 ⟨j, hj', rfl⟩, mul_zero]
  rw [this, ncard_image_of_injective _ hg, ncard_coe_finset, Finset.card_range]

lemma box_lower (hc : 0 < c) (hab : a < b) (v₀ : ℝ) (n : ℕ) :
    (lower c (fun _ => v₀) a b (v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2)).ncard = n := by
  have hm := level_mono hc hab v₀
  have : lower c (fun _ => v₀) a b (v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2) =
      (fun n : ℕ => v₀ + c * ((n + 1) * Real.pi / (b - a)) ^ 2) '' (Finset.range n : Set ℕ) := by
    ext F
    constructor
    · rintro ⟨hF, v, hv⟩
      obtain ⟨m, rfl, -⟩ := box_class hc hab hv
      exact ⟨m, by simpa using hm.lt_iff_lt.1 hF, rfl⟩
    · rintro ⟨m, hm', rfl⟩
      exact ⟨hm (by simpa using hm'), _, sin_eig hab v₀ m⟩
  rw [this, ncard_image_of_injective _ hm.injective, ncard_coe_finset, Finset.card_range]

end P361983

open P361983 OMA.S_mo_361983_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_361983_c2.main := by
  intro c a b hc hab
  refine ⟨fun V hV E u hu => ⟨simple hc hab hV hu, nodes_finite hc hab hV hu,
    fun F v hv hEF => increase hc hab hV hu hv hEF, lower_fin hc hab hV hu⟩, fun v₀ => ⟨fun E => ?_, ?_⟩⟩
  · constructor
    · rintro ⟨u, hu⟩
      obtain ⟨n, hn, -⟩ := box_class hc hab hu
      exact ⟨n, hn⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, sin_eig hab v₀ n⟩
  · intro n u hu
    exact ⟨box_nodes hc hab v₀ n hu, box_lower hc hab v₀ n⟩

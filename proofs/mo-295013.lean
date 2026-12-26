import OMAStatements.S_mo_295013

namespace MO295013Proof

open Set Filter Topology Complex Classical
open OMA.S_mo_295013

/-! ### 1. Isometry between `Plane` and `ℂ` -/

noncomputable def planeToC : Plane ≃ᵢ ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by
    ext i; fin_cases i <;> rfl
  right_inv z := Complex.ext rfl rfl
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [EuclideanSpace.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Fin.sum_univ_two, Real.dist_eq, Complex.sub_re, Complex.sub_im, sq_abs]
    congr 1; ring

lemma isBounded_image_planeToC {s : Set Plane} :
    Bornology.IsBounded (planeToC '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    have := planeToC.symm.isometry.lipschitz.isBounded_image h
    simpa [Set.image_image] using this
  · exact fun h => planeToC.isometry.lipschitz.isBounded_image h

lemma connectedComponentIn_image_planeToC (K : Set Plane) (z : Plane) :
    connectedComponentIn (planeToC '' K)ᶜ (planeToC z) =
      planeToC '' connectedComponentIn Kᶜ z := by
  have hcompl : (planeToC '' K)ᶜ = planeToC '' Kᶜ := by
    ext w
    constructor
    · intro hw
      refine ⟨planeToC.symm w, fun hk => hw ⟨planeToC.symm w, hk, planeToC.apply_symm_apply w⟩,
        planeToC.apply_symm_apply w⟩
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      exact hx (planeToC.injective hxy ▸ hy)
  rw [hcompl]
  by_cases hz : z ∈ Kᶜ
  · exact (planeToC.toHomeomorph.image_connectedComponentIn hz).symm
  · have h1 : planeToC z ∉ planeToC '' Kᶜ := fun ⟨y, hy, hyz⟩ => hz (planeToC.injective hyz ▸ hy)
    rw [connectedComponentIn_eq_empty h1, connectedComponentIn_eq_empty hz, Set.image_empty]

def interiorRegionC (K : Set ℂ) : Set ℂ :=
  {z | z ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ z)}

lemma planeToC_mem_interiorRegionC (K : Set Plane) (z : Plane) :
    planeToC z ∈ interiorRegionC (planeToC '' K) ↔ z ∈ interiorRegion K := by
  simp only [interiorRegionC, interiorRegion, Set.mem_setOf_eq,
    planeToC.injective.mem_set_image, connectedComponentIn_image_planeToC,
    isBounded_image_planeToC]

def IsArcC (A : Set ℂ) (a b : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
    γ 0 = a ∧ γ 1 = b ∧ A = γ '' Icc 0 1

lemma isArcC_of_isArc {A : Set Plane} {a b : Plane} (h : IsArc A a b) :
    IsArcC (planeToC '' A) (planeToC a) (planeToC b) := by
  rcases h with ⟨γ, hcont, hinj, h0, h1, rfl⟩
  refine ⟨planeToC ∘ γ, planeToC.continuous.comp_continuousOn hcont,
    planeToC.injective.injOn.comp hinj (mapsTo_image _ _),
    by simp [h0], by simp [h1], by rw [Set.image_comp]⟩

/-! ### 2. Continuous complex logarithm lifts and winding-number no-retraction -/

lemma div_mem_slitPlane_of_norm_sub_lt {w w0 : ℂ} (hw0 : w0 ≠ 0) (hlt : ‖w - w0‖ < ‖w0‖) :
    w / w0 ∈ slitPlane := by
  left
  have h1 : w / w0 = 1 + (w - w0) / w0 := by field_simp; ring
  rw [h1, Complex.add_re, Complex.one_re]
  have hbd : ‖(w - w0) / w0‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hw0)]; exact hlt
  have hre : -‖(w - w0) / w0‖ ≤ ((w - w0) / w0).re := by
    have := Complex.abs_re_le_norm ((w - w0) / w0)
    linarith [neg_abs_le ((w - w0) / w0).re]
  linarith

lemma continuousOn_log_div {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hgn : ∀ x ∈ s, g x ≠ 0) (hlt : ∀ x ∈ s, ‖f x - g x‖ < ‖g x‖) :
    ContinuousOn (fun x => Complex.log (f x / g x)) s := by
  intro x hx
  have hdiv : ContinuousWithinAt (fun y => f y / g y) s x :=
    (hf x hx).div (hg x hx) (hgn x hx)
  exact (continuousAt_clog (div_mem_slitPlane_of_norm_sub_lt (hgn x hx) (hlt x hx))).comp_continuousWithinAt
    (f := fun y => f y / g y) hdiv

lemma exists_continuousOn_log_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc a b) ∧ ∀ t ∈ Icc a b, Complex.exp (g t) = f t := by
  by_cases heq : a = b
  · subst heq
    refine ⟨fun _ => Complex.log (f a), continuousOn_const, fun t ht => ?_⟩
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta]
    exact Complex.exp_log (hne a ⟨le_rfl, le_rfl⟩)
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hne_Icc : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hf.norm
  have hm_pos : 0 < ‖f tm‖ := norm_pos_iff.mpr (hne tm htm)
  have huc : UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ‖f tm‖ hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : 0 < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
    linarith
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  let pt : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (N : ℝ))
  have hpt_mono : ∀ k, k ≤ N → pt k ≤ b := fun k hk => by
    dsimp [pt]
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hkr : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have h1 : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hkr (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hNr))
    rw [mul_div_cancel₀ _ (ne_of_gt hNr)] at h1
    linarith
  have hpt_ge : ∀ k, a ≤ pt k := fun k => by
    dsimp [pt]
    have h1 : 0 ≤ (k : ℝ) * ((b - a) / (N : ℝ)) := by positivity
    linarith
  have hpt_step : ∀ k, pt (k + 1) - pt k = (b - a) / (N : ℝ) := fun k => by
    dsimp [pt]; push_cast; ring
  have hpt_N : pt N = b := by
    dsimp [pt]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    rw [mul_div_cancel₀ _ hNr]; ring
  have hbuild : ∀ k ≤ N, ∃ g : ℝ → ℂ, ContinuousOn g (Icc a (pt k)) ∧
      ∀ t ∈ Icc a (pt k), Complex.exp (g t) = f t := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp0 : pt 0 = a := by simp [pt]
      rw [hp0]
      refine ⟨fun _ => Complex.log (f a), continuousOn_const, fun t ht => ?_⟩
      have hta : t = a := le_antisymm ht.2 ht.1
      rw [hta]
      exact Complex.exp_log (hne a ⟨le_rfl, hab⟩)
    | succ k ih =>
      intro hk
      obtain ⟨g, hg_cont, hg_exp⟩ := ih (Nat.le_of_succ_le hk)
      have hpk_mem : pt k ∈ Icc a b := ⟨hpt_ge k, hpt_mono k (Nat.le_of_succ_le hk)⟩
      have hpk_le : pt k ≤ pt (k + 1) := by
        have := hpt_step k; have : 0 ≤ (b - a) / (N : ℝ) := by positivity
        linarith
      let g2 : ℝ → ℂ := fun t => g (pt k) + Complex.log (f t / f (pt k))
      let G : ℝ → ℂ := fun t => if t ≤ pt k then g t else g2 t
      have hsub_seg : Icc (pt k) (pt (k + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hpt_ge k) (hpt_mono (k + 1) hk)
      have hdist_seg : ∀ t ∈ Icc (pt k) (pt (k + 1)), ‖f t - f (pt k)‖ < ‖f (pt k)‖ := by
        intro t ht
        have hdt : dist t (pt k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hpt_step k, hstep_lt]
        have hlt1 : dist (f t) (f (pt k)) < ‖f tm‖ := hδ t (hsub_seg ht) (pt k) hpk_mem hdt
        rw [dist_eq_norm] at hlt1
        have hle1 : ‖f tm‖ ≤ ‖f (pt k)‖ := hmin hpk_mem
        linarith
      have hg2_cont : ContinuousOn g2 (Icc (pt k) (pt (k + 1))) :=
        continuousOn_const.add (continuousOn_log_div (hf.mono hsub_seg) continuousOn_const
          (fun _ _ => hne _ hpk_mem) hdist_seg)
      have hg2_eq : g2 (pt k) = g (pt k) := by
        dsimp [g2]; rw [div_self (hne _ hpk_mem), Complex.log_one, add_zero]
      have hG_left : EqOn G g (Icc a (pt k)) := fun t ht => by
        dsimp [G]; rw [if_pos ht.2]
      have hG_right : EqOn G g2 (Icc (pt k) (pt (k + 1))) := fun t ht => by
        dsimp [G]
        by_cases hle : t ≤ pt k
        · have heqt : t = pt k := le_antisymm hle ht.1
          rw [if_pos hle, heqt, hg2_eq]
        · rw [if_neg hle]
      have hunion : Icc a (pt (k + 1)) = Icc a (pt k) ∪ Icc (pt k) (pt (k + 1)) :=
        (Icc_union_Icc_eq_Icc (hpt_ge k) hpk_le).symm
      have hG_cont : ContinuousOn G (Icc a (pt (k + 1))) := by
        rw [hunion]
        exact (hg_cont.congr hG_left).union_of_isClosed (hg2_cont.congr hG_right)
          isClosed_Icc isClosed_Icc
      refine ⟨G, hG_cont, fun t ht => ?_⟩
      by_cases hle : t ≤ pt k
      · rw [hG_left ⟨ht.1, hle⟩]; exact hg_exp t ⟨ht.1, hle⟩
      · have ht2 : t ∈ Icc (pt k) (pt (k + 1)) := ⟨le_of_not_ge hle, ht.2⟩
        rw [hG_right ht2]
        dsimp [g2]
        rw [Complex.exp_add, hg_exp (pt k) ⟨hpt_ge k, le_rfl⟩,
          Complex.exp_log (div_ne_zero (hne t (hsub_seg ht2)) (hne _ hpk_mem)),
          mul_div_cancel₀ _ (hne _ hpk_mem)]
  simpa [hpt_N] using hbuild N le_rfl

lemma exp_eq_exp_const_on_connected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsConnected s) {g1 g2 : X → ℂ} (h1 : ContinuousOn g1 s) (h2 : ContinuousOn g2 s)
    (heq : ∀ x ∈ s, Complex.exp (g1 x) = Complex.exp (g2 x)) :
    ∃ k : ℤ, ∀ x ∈ s, g1 x - g2 x = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  obtain ⟨x0, hx0⟩ := hs.nonempty
  obtain ⟨k0, hk0⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq x0 hx0)
  have hk0' : g1 x0 - g2 x0 = (k0 : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hk0
  refine ⟨k0, ?_⟩
  let c0 : ℂ := (k0 : ℂ) * (2 * Real.pi * Complex.I)
  let h : X → ℂ := fun x => g1 x - g2 x
  have hh_cont : ContinuousOn h s := h1.sub h2
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hgap : ∀ x ∈ s, h x ≠ c0 → 1 < ‖h x - c0‖ := by
    intro x hx hne
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq x hx)
    have hkx : h x = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [h]; linear_combination hk
    have hkne : k ≠ k0 := fun heqk => hne (by rw [hkx, heqk])
    have hdiff : h x - c0 = ((k - k0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hkx]; dsimp [c0]; push_cast; ring
    rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hint : (1 : ℝ) ≤ |((k - k0 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
    have h2 : (1 : ℝ) * (2 * Real.pi) ≤ |((k - k0 : ℤ) : ℝ)| * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hint (by positivity)
    linarith
  let U : Set X := {x | ‖h x - c0‖ < 1}
  let V : Set X := {x | 1 < ‖h x - c0‖}
  have hU_open : ∃ U' : Set X, IsOpen U' ∧ s ∩ U' = s ∩ U := by
    have hpre : IsOpen {x : s | ‖h x.1 - c0‖ < 1} :=
      isOpen_lt (hh_cont.restrict.sub continuous_const).norm continuous_const
    rw [isOpen_induced_iff] at hpre
    obtain ⟨U', hU'o, hU'e⟩ := hpre
    refine ⟨U', hU'o, ?_⟩
    ext x
    constructor
    · rintro ⟨hxs, hxU'⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val ⁻¹' U') := hxU'
      rw [hU'e] at this
      exact ⟨hxs, this⟩
    · rintro ⟨hxs, hxU⟩
      have : (⟨x, hxs⟩ : s) ∈ {y : s | ‖h y.1 - c0‖ < 1} := hxU
      rw [← hU'e] at this
      exact ⟨hxs, this⟩
  have hV_open : ∃ V' : Set X, IsOpen V' ∧ s ∩ V' = s ∩ V := by
    have hpre : IsOpen {x : s | 1 < ‖h x.1 - c0‖} :=
      isOpen_lt continuous_const (hh_cont.restrict.sub continuous_const).norm
    rw [isOpen_induced_iff] at hpre
    obtain ⟨V', hV'o, hV'e⟩ := hpre
    refine ⟨V', hV'o, ?_⟩
    ext x
    constructor
    · rintro ⟨hxs, hxV'⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val ⁻¹' V') := hxV'
      rw [hV'e] at this
      exact ⟨hxs, this⟩
    · rintro ⟨hxs, hxV⟩
      have : (⟨x, hxs⟩ : s) ∈ {y : s | 1 < ‖h y.1 - c0‖} := hxV
      rw [← hV'e] at this
      exact ⟨hxs, this⟩
  obtain ⟨U', hU'o, hU'e⟩ := hU_open
  obtain ⟨V', hV'o, hV'e⟩ := hV_open
  intro x hx
  by_contra hne
  have hsub : s ⊆ U' ∪ V' := by
    intro y hy
    by_cases hy0 : h y = c0
    · left
      have : y ∈ s ∩ U := ⟨hy, by simp [U, hy0]⟩
      rw [← hU'e] at this; exact this.2
    · right
      have : y ∈ s ∩ V := ⟨hy, hgap y hy hy0⟩
      rw [← hV'e] at this; exact this.2
  have hx0_in : x0 ∈ s ∩ U' := by
    rw [hU'e]; exact ⟨hx0, by simp [U, h, c0, hk0']⟩
  have hx_in : x ∈ s ∩ V' := by
    rw [hV'e]; exact ⟨hx, hgap x hx hne⟩
  obtain ⟨y, hy, hyU', hyV'⟩ := hs.isPreconnected U' V' hU'o hV'o hsub ⟨x0, hx0_in⟩ ⟨x, hx_in⟩
  have hyU : y ∈ U := (hU'e ▸ ⟨hy, hyU'⟩ : y ∈ s ∩ U).2
  have hyV : y ∈ V := (hV'e ▸ ⟨hy, hyV'⟩ : y ∈ s ∩ V).2
  dsimp [U, V] at hyU hyV
  linarith

lemma winding_eq_of_norm_sub_lt {f1 f2 : ℝ → ℂ} {g1 g2 : ℝ → ℂ}
    (hf1 : ContinuousOn f1 (Icc 0 1)) (hf2 : ContinuousOn f2 (Icc 0 1))
    (h1ne : ∀ t ∈ Icc 0 1, f1 t ≠ 0) (h2ne : ∀ t ∈ Icc 0 1, f2 t ≠ 0)
    (h1loop : f1 0 = f1 1) (h2loop : f2 0 = f2 1)
    (hg1 : ContinuousOn g1 (Icc 0 1)) (hg1e : ∀ t ∈ Icc 0 1, Complex.exp (g1 t) = f1 t)
    (hg2 : ContinuousOn g2 (Icc 0 1)) (hg2e : ∀ t ∈ Icc 0 1, Complex.exp (g2 t) = f2 t)
    (hlt : ∀ t ∈ Icc 0 1, ‖f2 t - f1 t‖ < ‖f1 t‖) :
    g2 1 - g2 0 = g1 1 - g1 0 := by
  let g3 : ℝ → ℂ := fun t => g1 t + Complex.log (f2 t / f1 t)
  have hg3_cont : ContinuousOn g3 (Icc 0 1) :=
    hg1.add (continuousOn_log_div hf2 hf1 h1ne hlt)
  have hg3_exp : ∀ t ∈ Icc 0 1, Complex.exp (g3 t) = f2 t := fun t ht => by
    dsimp [g3]
    rw [Complex.exp_add, hg1e t ht, Complex.exp_log (div_ne_zero (h2ne t ht) (h1ne t ht)),
      mul_div_cancel₀ _ (h1ne t ht)]
  obtain ⟨k, hk⟩ := exp_eq_exp_const_on_connected (isConnected_Icc zero_le_one) hg2 hg3_cont
    (fun t ht => by rw [hg2e t ht, hg3_exp t ht])
  have h0 := hk 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hk 1 ⟨zero_le_one, le_rfl⟩
  have hlog : Complex.log (f2 1 / f1 1) = Complex.log (f2 0 / f1 0) := by
    rw [h1loop, h2loop]
  dsimp [g3] at h0 h1
  linear_combination h1 - h0 + hlog

lemma no_nonvanishing_ext {F : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : ‖a‖ < R)
    (hF : Continuous F) (hne : ∀ w, F w ≠ 0) (hout : ∀ w, R ≤ ‖w‖ → F w = w - a) : False := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg a) hR
  let γ : ℝ → ℝ → ℂ := fun r t => F ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
  have hγ_cont : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) := by
    refine hF.comp ((Complex.continuous_ofReal.comp continuous_fst).mul ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hγ_cont_t : ∀ r, ContinuousOn (γ r) (Icc 0 1) := fun r =>
    (hγ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hγ_ne : ∀ r t, γ r t ≠ 0 := fun r t => hne _
  have hγ_loop : ∀ r, γ r 0 = γ r 1 := fun r => by
    dsimp [γ]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one,
      Complex.exp_two_pi_mul_I]
  let K : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, le_of_lt hR_pos⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨pm, hpm, hmin⟩ := hK_comp.exists_isMinOn hK_ne hγ_cont.norm.continuousOn
  have hm_pos : 0 < ‖γ pm.1 pm.2‖ := norm_pos_iff.mpr (hγ_ne pm.1 pm.2)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hγ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ‖γ pm.1 pm.2‖ hm_pos
  -- Choose continuous log g_r for each r ∈ [0, R]
  have hlog_ex : ∀ r, ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ ∀ t ∈ Icc 0 1, Complex.exp (g t) = γ r t :=
    fun r => exists_continuousOn_log_Icc zero_le_one (hγ_cont_t r) (fun t _ => hγ_ne r t)
  let wind : ℝ → ℂ := fun r => (Classical.choose (hlog_ex r)) 1 - (Classical.choose (hlog_ex r)) 0
  have hwind_eq : ∀ r, ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) →
      (∀ t ∈ Icc 0 1, Complex.exp (g t) = γ r t) → g 1 - g 0 = wind r := by
    intro r g hgc hge
    let g0 := Classical.choose (hlog_ex r)
    have hg0 := Classical.choose_spec (hlog_ex r)
    obtain ⟨k, hk⟩ := exp_eq_exp_const_on_connected (isConnected_Icc zero_le_one) hgc hg0.1
      (fun t ht => by rw [hge t ht, hg0.2 t ht])
    have h0 := hk 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hk 1 ⟨zero_le_one, le_rfl⟩
    dsimp [wind, g0]; linear_combination h1 - h0
  have hwind_close : ∀ r1 ∈ Icc 0 R, ∀ r2 ∈ Icc 0 R, |r2 - r1| < δ → wind r2 = wind r1 := by
    intro r1 hr1 r2 hr2 hlt
    have hg1 := Classical.choose_spec (hlog_ex r1)
    have hg2 := Classical.choose_spec (hlog_ex r2)
    refine winding_eq_of_norm_sub_lt (hγ_cont_t r1) (hγ_cont_t r2)
      (fun t _ => hγ_ne r1 t) (fun t _ => hγ_ne r2 t) (hγ_loop r1) (hγ_loop r2)
      hg1.1 hg1.2 hg2.1 hg2.2 (fun t ht => ?_)
    have hdp : dist (r2, t) (r1, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]; exact hlt
    have hd1 : dist (γ r2 t) (γ r1 t) < ‖γ pm.1 pm.2‖ :=
      hδ (r2, t) ⟨hr2, ht⟩ (r1, t) ⟨hr1, ht⟩ hdp
    rw [dist_eq_norm] at hd1
    have hle1 : ‖γ pm.1 pm.2‖ ≤ ‖γ r1 t‖ := hmin (show (r1, t) ∈ K from ⟨hr1, ht⟩)
    linarith
  -- Step from 0 to R in M steps of size < δ
  obtain ⟨M, hM⟩ := exists_nat_gt (R / δ)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    have : 0 < R / δ := div_pos hR_pos hδ_pos
    linarith
  have hstep : R / (M : ℝ) < δ := by
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_lt_iff₀ hMr]; linarith [(div_lt_iff₀ hδ_pos).mp hM]
  have hconst : ∀ k ≤ M, wind ((k : ℝ) * (R / (M : ℝ))) = wind 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hk1 : (k : ℝ) * (R / (M : ℝ)) ∈ Icc 0 R := by
        refine ⟨by positivity, ?_⟩
        have : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hk)
        calc (k : ℝ) * (R / (M : ℝ)) ≤ (M : ℝ) * (R / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = R := mul_div_cancel₀ R (ne_of_gt hMr)
      have hk2 : ((k + 1 : ℕ) : ℝ) * (R / (M : ℝ)) ∈ Icc 0 R := by
        refine ⟨by positivity, ?_⟩
        have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
        calc ((k + 1 : ℕ) : ℝ) * (R / (M : ℝ)) ≤ (M : ℝ) * (R / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = R := mul_div_cancel₀ R (ne_of_gt hMr)
      have hdiff : |((k + 1 : ℕ) : ℝ) * (R / (M : ℝ)) - (k : ℝ) * (R / (M : ℝ))| < δ := by
        have : ((k + 1 : ℕ) : ℝ) * (R / (M : ℝ)) - (k : ℝ) * (R / (M : ℝ)) = R / (M : ℝ) := by
          push_cast; ring
        rw [this, abs_of_pos (div_pos hR_pos hMr)]; exact hstep
      rw [hwind_close _ hk1 _ hk2 hdiff, ih (Nat.le_of_succ_le hk)]
  have hR_eq : (M : ℝ) * (R / (M : ℝ)) = R :=
    mul_div_cancel₀ R (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos))
  have h0R : wind R = wind 0 := by rw [← hR_eq]; exact hconst M le_rfl
  -- Compute wind 0 = 0
  have hwind0 : wind 0 = 0 := by
    have := hwind_eq 0 (fun _ => Complex.log (F 0)) continuousOn_const (fun t _ => by
      dsimp [γ]; simp [Complex.exp_log (hne 0)])
    simpa using this.symm
  -- Compute wind R = 2 * π * I
  have hwindR : wind R = 2 * Real.pi * Complex.I := by
    let f1 : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    let g1 : ℝ → ℂ := fun t => (Real.log R : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)
    have hf1_cont : ContinuousOn f1 (Icc 0 1) :=
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hg1_cont : ContinuousOn g1 (Icc 0 1) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hf1_norm : ∀ t, ‖f1 t‖ = R := fun t => by
      dsimp [f1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg1_exp : ∀ t ∈ Icc 0 1, Complex.exp (g1 t) = f1 t := fun t _ => by
      dsimp [g1, f1]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR_pos]
    have hγR_eq : ∀ t, γ R t = f1 t - a := fun t => hout (f1 t) (le_of_eq (hf1_norm t).symm)
    have hgR := Classical.choose_spec (hlog_ex R)
    have heq := winding_eq_of_norm_sub_lt hf1_cont (hγ_cont_t R)
      (fun t _ => by rw [← norm_pos_iff, hf1_norm]; exact hR_pos)
      (fun t _ => hγ_ne R t)
      (by dsimp [f1]; simp [Complex.exp_two_pi_mul_I])
      (hγ_loop R)
      hg1_cont hg1_exp hgR.1 hgR.2
      (fun t _ => by rw [hγR_eq t, sub_sub_cancel_left, norm_neg, hf1_norm]; exact hR)
    have hg1_diff : g1 1 - g1 0 = 2 * Real.pi * Complex.I := by
      dsimp [g1]; push_cast; ring
    exact heq.trans hg1_diff
  rw [hwindR, hwind0] at h0R
  have hpi0 : (2 * Real.pi : ℝ) = 0 := by
    have := congrArg Complex.im h0R
    simpa using this
  linarith [Real.pi_pos]

/-! ### 3. Borsuk characterization of `interiorRegionC` -/

def HasLog (K : Set ℂ) (z : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, Complex.exp (g w) = w - z

lemma exists_continuous_ext_complex {K : Set ℂ} (hK : IsClosed K) {g : ℂ → ℂ}
    (hg : ContinuousOn g K) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ w ∈ K, G w = g w := by
  let fre : C(K, ℝ) := ⟨fun w => (g w.1).re, Complex.continuous_re.comp hg.restrict⟩
  let fim : C(K, ℝ) := ⟨fun w => (g w.1).im, Complex.continuous_im.comp hg.restrict⟩
  obtain ⟨Gre, hGre⟩ := ContinuousMap.exists_restrict_eq hK fre
  obtain ⟨Gim, hGim⟩ := ContinuousMap.exists_restrict_eq hK fim
  refine ⟨fun w => ⟨Gre w, Gim w⟩, ?_, fun w hw => ?_⟩
  · exact ((Complex.continuous_ofReal.comp Gre.continuous).add
      ((Complex.continuous_ofReal.comp Gim.continuous).mul (continuous_const (y := Complex.I)))).congr
      (fun z => by apply Complex.ext <;> simp)
  · have h1 : Gre w = (g w).re := congrArg (fun f : C(K, ℝ) => f ⟨w, hw⟩) hGre
    have h2 : Gim w = (g w).im := congrArg (fun f : C(K, ℝ) => f ⟨w, hw⟩) hGim
    exact Complex.ext h1 h2

lemma isOpen_connectedComponentIn_of_isOpen {U : Set ℂ} (hU : IsOpen U) (z : ℂ) :
    IsOpen (connectedComponentIn U z) := by
  by_cases hz : z ∈ U
  · exact hU.connectedComponentIn
  · rw [connectedComponentIn_eq_empty hz]; exact isOpen_empty

lemma isPathConnected_of_isOpen_isConnected {U : Set ℂ} (hU : IsOpen U) (hconn : IsConnected U) :
    IsPathConnected U := by
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  refine ⟨x0, hx0, fun y hy => ?_⟩
  let A : Set ℂ := {x ∈ U | JoinedIn U x0 x}
  let B : Set ℂ := {x ∈ U | ¬ JoinedIn U x0 x}
  have hball_join : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∀ w ∈ Metric.ball x r, JoinedIn U x w := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨r, hr, hsub, fun w hw => ?_⟩
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • w ∈ Metric.ball x r := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : ((1 - t) • x + t • w) - x = t • (w - x) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hwx : ‖w - x‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      nlinarith [ht.2, norm_nonneg (w - x)]
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • w, by
        exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)⟩,
      by simp, by simp⟩, fun t => hsub (hseg t.1 ⟨t.2.1, t.2.2⟩)⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hxj⟩
    obtain ⟨r, hr, hsub, hjoin⟩ := hball_join x hxU
    exact ⟨r, hr, fun w hw => ⟨hsub hw, hxj.trans (hjoin w hw)⟩⟩
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hxn⟩
    obtain ⟨r, hr, hsub, hjoin⟩ := hball_join x hxU
    exact ⟨r, hr, fun w hw => ⟨hsub hw, fun hwj => hxn (hwj.trans (hjoin w hw).symm)⟩⟩
  by_contra hyn
  have hsub : U ⊆ A ∪ B := fun x hx => by
    by_cases h : JoinedIn U x0 x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨w, _, hwA, hwB⟩ := hconn.isPreconnected A B hA_open hB_open hsub
    ⟨x0, hx0, hx0, JoinedIn.refl hx0⟩ ⟨y, hy, hy, hyn⟩
  exact hwB.2 hwA.2

/-- Every compact `K ⊂ ℂ` has a unique unbounded connected component in `Kᶜ`. -/
def unboundedComp (K : Set ℂ) : Set ℂ :=
  {z | z ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)}

lemma exists_ball_superset_compact {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ K, ‖w‖ < R := by
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun w hw => ?_⟩
  have h1 : ‖w‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hw
  linarith [le_max_left C 0]

lemma isConnected_compl_closedBall {R : ℝ} (hR : 0 ≤ R) : IsConnected {w : ℂ | R < ‖w‖} := by
  let M : ℝ := R + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hMR : R < M := by dsimp [M]; linarith
  have hM_mem : (M : ℂ) ∈ {w : ℂ | R < ‖w‖} := by
    simp only [Set.mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]; exact hMR
  have hpath : IsPathConnected {w : ℂ | R < ‖w‖} := by
    refine ⟨(M : ℂ), hM_mem, fun w hw => ?_⟩
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hR hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hw_pos)
    let L : ℝ := max ‖w‖ M
    have hL_pos : 0 < L := lt_of_lt_of_le hM_pos (le_max_right _ _)
    have hLR : R < L := lt_of_lt_of_le hMR (le_max_right _ _)
    let u : ℂ := ((L / ‖w‖ : ℝ) : ℂ) * w
    have hu_norm : ‖u‖ = L := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hL_pos hw_pos),
        div_mul_cancel₀ _ (ne_of_gt hw_pos)]
    -- Path 1: (M : ℂ) to (L : ℂ) along positive real axis
    have hj1 : JoinedIn {z : ℂ | R < ‖z‖} (M : ℂ) (L : ℂ) := by
      let γ : unitInterval → ℂ := fun t => (((1 - (t : ℝ)) * M + (t : ℝ) * L : ℝ) : ℂ)
      refine ⟨⟨⟨γ, Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const))⟩,
        by simp [γ], by simp [γ]⟩, fun t => ?_⟩
      dsimp [γ]
      have hpos : R < (1 - (t : ℝ)) * M + (t : ℝ) * L := by
        nlinarith [t.2.1, t.2.2, le_max_right ‖w‖ M]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hR hpos)]
      exact hpos
    -- Path 2: (L : ℂ) to u along circle of radius L
    have hj2 : JoinedIn {z : ℂ | R < ‖z‖} (L : ℂ) u := by
      have hu_eq : (L : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = u := by
        dsimp [u]
        have hpol := Complex.norm_mul_exp_arg_mul_I w
        have h1 : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
          rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)), mul_comm]
          exact hpol
        rw [h1, Complex.ofReal_div]; ring
      let γ : unitInterval → ℂ := fun t => (L : ℂ) * Complex.exp ((((t : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I)
      refine ⟨⟨⟨γ, continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const))⟩,
        by simp [γ], by simp [γ, hu_eq]⟩, fun t => ?_⟩
      dsimp [γ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hLR
    -- Path 3: u to w radially
    have hj3 : JoinedIn {z : ℂ | R < ‖z‖} u w := by
      let γ : unitInterval → ℂ := fun t => ((((1 - (t : ℝ)) * (L / ‖w‖) + (t : ℝ) : ℝ) : ℂ)) * w
      refine ⟨⟨⟨γ, (Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val)).mul
          continuous_const⟩,
        by simp [γ, u], by simp [γ]⟩, fun t => ?_⟩
      dsimp [γ]
      have hratio : 1 ≤ L / ‖w‖ := (one_le_div hw_pos).mpr (le_max_left _ _)
      have hge : 1 ≤ (1 - (t : ℝ)) * (L / ‖w‖) + (t : ℝ) := by nlinarith [t.2.1, t.2.2]
      have hwR : R < ‖w‖ := hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [hwR, hge, hw_pos]
    exact (hj1.trans hj2).trans hj3
  exact hpath.isConnected

lemma unboundedComp_eq_connectedComponentIn {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) (hKR : ∀ w ∈ K, ‖w‖ < R) :
    unboundedComp K = connectedComponentIn Kᶜ ((R + 1 : ℝ) : ℂ) := by
  let q : ℂ := ((R + 1 : ℝ) : ℂ)
  have hsub : {w : ℂ | R < ‖w‖} ⊆ Kᶜ := fun w hw hwK => not_lt_of_ge (le_of_lt (hKR w hwK)) hw
  have hq_out : q ∈ {w : ℂ | R < ‖w‖} := by
    simp only [Set.mem_setOf_eq, q, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
    linarith
  have hq_mem : q ∈ Kᶜ := hsub hq_out
  have hout_sub : {w : ℂ | R < ‖w‖} ⊆ connectedComponentIn Kᶜ q :=
    (isConnected_compl_closedBall (le_of_lt hR)).isPreconnected.subset_connectedComponentIn hq_out hsub
  have hq_unb : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ q) := by
    intro hb
    obtain ⟨C, hC⟩ := hb.subset_closedBall (0 : ℂ)
    let w : ℂ := ((max R C + 1 : ℝ) : ℂ)
    have hw_norm : ‖w‖ = max R C + 1 := by
      dsimp [w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_left R C])]
    have hw_in : w ∈ connectedComponentIn Kᶜ q := hout_sub (by
      simp only [Set.mem_setOf_eq, hw_norm]; linarith [le_max_left R C])
    have hw_le : ‖w‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hw_in
    linarith [le_max_right R C]
  ext z
  constructor
  · rintro ⟨hzK, hzunb⟩
    have hex : ∃ w ∈ connectedComponentIn Kᶜ z, R < ‖w‖ := by
      by_contra hall
      push Not at hall
      apply hzunb
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨R, fun w hw => by simpa [Metric.mem_closedBall, dist_zero_right] using hall w hw⟩
    obtain ⟨w, hwz, hwR⟩ := hex
    have hwq : w ∈ connectedComponentIn Kᶜ q := hout_sub hwR
    have heq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ q :=
      (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwq).symm
    rw [← heq]
    exact mem_connectedComponentIn hzK
  · intro hz
    have hzK : z ∉ K := connectedComponentIn_subset Kᶜ q hz
    have heq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ q := (connectedComponentIn_eq hz).symm
    exact ⟨hzK, by rwa [heq]⟩

lemma isConnected_unboundedComp {K : Set ℂ} (hK : IsCompact K) :
    IsConnected (unboundedComp K) := by
  obtain ⟨R, hR, hKR⟩ := exists_ball_superset_compact hK
  rw [unboundedComp_eq_connectedComponentIn hK hR hKR]
  have hq_mem : ((R + 1 : ℝ) : ℂ) ∈ Kᶜ := fun h => by
    have := hKR _ h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  exact isConnected_connectedComponentIn_iff.mpr hq_mem

lemma isOpen_unboundedComp {K : Set ℂ} (hK : IsCompact K) :
    IsOpen (unboundedComp K) := by
  obtain ⟨R, hR, hKR⟩ := exists_ball_superset_compact hK
  rw [unboundedComp_eq_connectedComponentIn hK hR hKR]
  exact isOpen_connectedComponentIn_of_isOpen hK.isClosed.isOpen_compl _

lemma unboundedComp_nonempty_unbounded {K : Set ℂ} (hK : IsCompact K) :
    ¬ Bornology.IsBounded (unboundedComp K) := by
  obtain ⟨R, hR, hKR⟩ := exists_ball_superset_compact hK
  have hq : ((R + 1 : ℝ) : ℂ) ∈ unboundedComp K := by
    rw [unboundedComp_eq_connectedComponentIn hK hR hKR]
    refine mem_connectedComponentIn (fun h => ?_)
    have := hKR _ h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  have heq := unboundedComp_eq_connectedComponentIn hK hR hKR
  rw [heq]; exact hq.2

lemma unboundedComp_subset_of_disjoint {K1 K2 : Set ℂ} (hK1 : IsCompact K1) (hK2 : IsCompact K2)
    (hdisj : unboundedComp K2 ⊆ K1ᶜ) :
    unboundedComp K2 ⊆ unboundedComp K1 := by
  intro z hz
  have hconn := isConnected_unboundedComp hK2
  have hsub : unboundedComp K2 ⊆ connectedComponentIn K1ᶜ z :=
    hconn.isPreconnected.subset_connectedComponentIn hz hdisj
  refine ⟨hdisj hz, fun hb => ?_⟩
  exact unboundedComp_nonempty_unbounded hK2 (hb.subset hsub)

lemma hasLog_of_mem_unboundedComp {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hz : z ∈ unboundedComp K) : HasLog K z := by
  obtain ⟨R, hR, hKR⟩ := exists_ball_superset_compact hK
  -- First show HasLog K z holds for all z with R < ‖z‖
  have hfar : ∀ w : ℂ, R < ‖w‖ → HasLog K w := by
    intro w hw
    have hw_ne : -w ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith))
    refine ⟨fun x => Complex.log (-w) + Complex.log ((x - w) / (-w)),
      continuousOn_const.add (continuousOn_log_div (continuous_id.sub continuous_const).continuousOn
        continuousOn_const (fun _ _ => hw_ne) (fun x hx => ?_)), fun x hx => ?_⟩
    · have h1 : (x - w) - (-w) = x := by ring
      rw [h1, norm_neg]; exact lt_trans (hKR x hx) hw
    · have hne : x - w ≠ 0 := fun h => by
        have hx_eq : x = w := sub_eq_zero.mp h
        have := hKR x hx; rw [hx_eq] at this; linarith
      rw [Complex.exp_add, Complex.exp_log hw_ne, Complex.exp_log (div_ne_zero hne hw_ne),
        mul_div_cancel₀ _ hw_ne]
  -- Next show HasLog K is locally constant on Kᶜ
  have hlocal : ∀ z0 ∈ Kᶜ, ∃ r > 0, ∀ z1 ∈ Metric.ball z0 r, HasLog K z0 ↔ HasLog K z1 := by
    intro z0 hz0
    have hpos : ∃ r > 0, ∀ x ∈ K, r ≤ ‖x - z0‖ := by
      by_cases hKne : K.Nonempty
      · obtain ⟨xm, hxm, hmin⟩ := hK.exists_isMinOn hKne (continuous_id.sub continuous_const).norm.continuousOn
        have hne : xm - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hz0 (h ▸ hxm))
        exact ⟨‖xm - z0‖, norm_pos_iff.mpr hne, fun x hx => hmin hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
        exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
    obtain ⟨r, hr, hdist⟩ := hpos
    refine ⟨r / 2, by linarith, fun z1 hz1 => ?_⟩
    have hz10 : ‖z1 - z0‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz1
    constructor
    · rintro ⟨g, hg_cont, hg_exp⟩
      refine ⟨fun x => g x + Complex.log ((x - z1) / (x - z0)),
        hg_cont.add (continuousOn_log_div (continuous_id.sub continuous_const).continuousOn
          (continuous_id.sub continuous_const).continuousOn
          (fun x hx => sub_ne_zero.mpr (fun h => hz0 (h ▸ hx)))
          (fun x hx => by
            have h1 : (x - z1) - (x - z0) = -(z1 - z0) := by ring
            rw [h1, norm_neg]; linarith [hdist x hx])),
        fun x hx => ?_⟩
      have hx0 : x - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hz0 (h ▸ hx))
      have hx1 : x - z1 ≠ 0 := by
        intro h; have h1 : x - z0 = z1 - z0 := by linear_combination h
        have := hdist x hx; rw [h1] at this; linarith
      rw [Complex.exp_add, hg_exp x hx, Complex.exp_log (div_ne_zero hx1 hx0), mul_div_cancel₀ _ hx0]
    · rintro ⟨g, hg_cont, hg_exp⟩
      refine ⟨fun x => g x + Complex.log ((x - z0) / (x - z1)),
        hg_cont.add (continuousOn_log_div (continuous_id.sub continuous_const).continuousOn
          (continuous_id.sub continuous_const).continuousOn
          (fun x hx => by
            intro h; have h1 : x - z0 = z1 - z0 := by linear_combination h
            have := hdist x hx; rw [h1] at this; linarith)
          (fun x hx => by
            have h1 : (x - z0) - (x - z1) = z1 - z0 := by ring
            have htri : ‖x - z0‖ ≤ ‖x - z1‖ + ‖z1 - z0‖ := by
              have : x - z0 = (x - z1) + (z1 - z0) := by ring
              rw [this]; exact norm_add_le _ _
            rw [h1]; linarith [hdist x hx])),
        fun x hx => ?_⟩
      have hx0 : x - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hz0 (h ▸ hx))
      have hx1 : x - z1 ≠ 0 := by
        intro h; have h1 : x - z0 = z1 - z0 := by linear_combination h
        have := hdist x hx; rw [h1] at this; linarith
      rw [Complex.exp_add, hg_exp x hx, Complex.exp_log (div_ne_zero hx0 hx1), mul_div_cancel₀ _ hx1]
  let A : Set ℂ := {w ∈ Kᶜ | HasLog K w}
  let B : Set ℂ := {w ∈ Kᶜ | ¬ HasLog K w}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z0 ⟨hz0K, hz0L⟩
    obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z0 hz0K
    obtain ⟨r2, hr2, hiff⟩ := hlocal z0 hz0K
    refine ⟨min r1 r2, lt_min hr1 hr2, fun z1 hz1 => ?_⟩
    have h1 : z1 ∈ Metric.ball z0 r1 := Metric.ball_subset_ball (min_le_left _ _) hz1
    have h2 : z1 ∈ Metric.ball z0 r2 := Metric.ball_subset_ball (min_le_right _ _) hz1
    exact ⟨hsub1 h1, (hiff z1 h2).mp hz0L⟩
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro z0 ⟨hz0K, hz0L⟩
    obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z0 hz0K
    obtain ⟨r2, hr2, hiff⟩ := hlocal z0 hz0K
    refine ⟨min r1 r2, lt_min hr1 hr2, fun z1 hz1 => ?_⟩
    have h1 : z1 ∈ Metric.ball z0 r1 := Metric.ball_subset_ball (min_le_left _ _) hz1
    have h2 : z1 ∈ Metric.ball z0 r2 := Metric.ball_subset_ball (min_le_right _ _) hz1
    exact ⟨hsub1 h1, fun h => hz0L ((hiff z1 h2).mpr h)⟩
  let q : ℂ := ((R + 1 : ℝ) : ℂ)
  have hq_norm : R < ‖q‖ := by
    dsimp [q]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hq_in : q ∈ unboundedComp K := by
    rw [unboundedComp_eq_connectedComponentIn hK hR hKR]
    exact mem_connectedComponentIn (fun h => not_lt_of_ge (le_of_lt (hKR _ h)) hq_norm)
  by_contra hnot
  have hsub : unboundedComp K ⊆ A ∪ B := fun w hw => by
    by_cases h : HasLog K w
    · exact Or.inl ⟨hw.1, h⟩
    · exact Or.inr ⟨hw.1, h⟩
  obtain ⟨w, _, hwA, hwB⟩ := (isConnected_unboundedComp hK).isPreconnected A B hA_open hB_open hsub
    ⟨q, hq_in, hq_in.1, hfar q hq_norm⟩ ⟨z, hz, hz.1, hnot⟩
  exact hwB.2 hwA.2

lemma not_hasLog_of_mem_interiorRegionC {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hz : z ∈ interiorRegionC K) : ¬ HasLog K z := by
  rintro ⟨g, hg_cont, hg_exp⟩
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_continuous_ext_complex hK.isClosed hg_cont
  let U : Set ℂ := connectedComponentIn Kᶜ z
  have hU_open : IsOpen U := isOpen_connectedComponentIn_of_isOpen hK.isClosed.isOpen_compl z
  have hzU : z ∈ U := mem_connectedComponentIn hz.1
  have hfront : closure U \ U ⊆ K := by
    intro w ⟨hw_cl, hw_nU⟩
    by_contra hwK
    have hV_open : IsOpen (connectedComponentIn Kᶜ w) :=
      isOpen_connectedComponentIn_of_isOpen hK.isClosed.isOpen_compl w
    have hwV : w ∈ connectedComponentIn Kᶜ w := mem_connectedComponentIn hwK
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hw_cl _ hV_open hwV
    have heq : connectedComponentIn Kᶜ w = U :=
      (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyU).symm
    exact hw_nU (heq ▸ hwV)
  let F : ℂ → ℂ := fun w => if w ∈ U then Complex.exp (G w) else w - z
  have hF_cl : EqOn F (fun w => Complex.exp (G w)) (closure U) := fun w hw => by
    dsimp [F]
    by_cases hwU : w ∈ U
    · rw [if_pos hwU]
    · rw [if_neg hwU]
      have hwK : w ∈ K := hfront ⟨hw, hwU⟩
      rw [hG_eq w hwK, hg_exp w hwK]
  have hF_compl : EqOn F (fun w => w - z) Uᶜ := fun w hw => by
    dsimp [F]; rw [if_neg hw]
  have hF_cont : Continuous F := by
    rw [← continuousOn_univ]
    have hunion : (univ : Set ℂ) = closure U ∪ Uᶜ := by
      ext w; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
      by_cases hwU : w ∈ U
      · exact Or.inl (subset_closure hwU)
      · exact Or.inr hwU
    rw [hunion]
    exact ((Complex.continuous_exp.comp hG_cont).continuousOn.congr hF_cl).union_of_isClosed
      ((continuous_id.sub continuous_const).continuousOn.congr hF_compl)
      isClosed_closure hU_open.isClosed_compl
  have hF_ne : ∀ w, F w ≠ 0 := fun w => by
    dsimp [F]
    split_ifs with hwU
    · exact Complex.exp_ne_zero _
    · exact sub_ne_zero.mpr (fun h => hwU (h ▸ hzU))
  obtain ⟨C, hC⟩ := hz.2.subset_closedBall (0 : ℂ)
  let R : ℝ := max C ‖z‖ + 1
  have hRz : ‖z‖ < R := by dsimp [R]; linarith [le_max_right C ‖z‖]
  have hout : ∀ w, R ≤ ‖w‖ → F w = w - z := fun w hw => by
    dsimp [F]
    rw [if_neg]
    intro hwU
    have h1 : ‖w‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hwU
    linarith [le_max_left C ‖z‖]
  exact no_nonvanishing_ext hRz hF_cont hF_ne hout

lemma interiorRegionC_iff_not_hasLog {K : Set ℂ} (hK : IsCompact K) {z : ℂ} (hzK : z ∉ K) :
    z ∈ interiorRegionC K ↔ ¬ HasLog K z := by
  constructor
  · exact not_hasLog_of_mem_interiorRegionC hK
  · intro hnot
    by_contra hni
    have hzu : z ∈ unboundedComp K := ⟨hzK, fun hb => hni ⟨hzK, hb⟩⟩
    exact hnot (hasLog_of_mem_unboundedComp hK hzu)

/-! ### 4. Arcs, Janiszewski gluing, and boundary accessibility -/

lemma isArcC_isCompact {A : Set ℂ} {a b : ℂ} (h : IsArcC A a b) : IsCompact A := by
  rcases h with ⟨γ, hcont, _, _, _, rfl⟩
  exact isCompact_Icc.image_of_continuousOn hcont

lemma isArcC_isConnected {A : Set ℂ} {a b : ℂ} (h : IsArcC A a b) : IsConnected A := by
  rcases h with ⟨γ, hcont, _, _, _, rfl⟩
  exact (isConnected_Icc zero_le_one).image γ hcont

lemma isArcC_symm {A : Set ℂ} {a b : ℂ} (h : IsArcC A a b) : IsArcC A b a := by
  rcases h with ⟨γ, hcont, hinj, h0, h1, rfl⟩
  refine ⟨fun t => γ (1 - t), hcont.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩),
    fun t1 ht1 t2 ht2 heq => by
      have := hinj ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
        ⟨by linarith [ht2.2], by linarith [ht2.1]⟩ heq
      linarith,
    by simp [h1], by simp [h0], ?_⟩
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

lemma isArcC_concat {A B : Set ℂ} {a b c : ℂ}
    (hA : IsArcC A a b) (hB : IsArcC B b c) (hinter : A ∩ B = {b}) :
    IsArcC (A ∪ B) a c := by
  rcases hA with ⟨γ1, hc1, hi1, h10, h11, rfl⟩
  rcases hB with ⟨γ2, hc2, hi2, h20, h21, rfl⟩
  let γ : ℝ → ℂ := fun t => if t ≤ 1 / 2 then γ1 (2 * t) else γ2 (2 * t - 1)
  have hleft : EqOn γ (fun t => γ1 (2 * t)) (Icc 0 (1 / 2)) := fun t ht => by
    dsimp [γ]; rw [if_pos ht.2]
  have hright : EqOn γ (fun t => γ2 (2 * t - 1)) (Icc (1 / 2) 1) := fun t ht => by
    dsimp [γ]
    by_cases h : t ≤ 1 / 2
    · have ht' : t = 1 / 2 := le_antisymm h ht.1
      rw [if_pos h, ht']; norm_num [h11, h20]
    · rw [if_neg h]
  have hcont : ContinuousOn γ (Icc 0 1) := by
    have hu : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hu]
    refine ((hc1.comp ((continuous_const (y := (2 : ℝ))).mul continuous_id).continuousOn
      (fun t ht => by dsimp only [Pi.mul_apply, id_eq]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr hleft).union_of_isClosed
      ((hc2.comp (((continuous_const (y := (2 : ℝ))).mul continuous_id).sub (continuous_const (y := (1 : ℝ)))).continuousOn
        (fun t ht => by dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr hright)
      isClosed_Icc isClosed_Icc
  have hinj : InjOn γ (Icc 0 1) := by
    intro t1 ht1 t2 ht2 heq
    by_cases h1 : t1 ≤ 1 / 2 <;> by_cases h2 : t2 ≤ 1 / 2
    · rw [hleft ⟨ht1.1, h1⟩, hleft ⟨ht2.1, h2⟩] at heq
      have := hi1 ⟨by linarith [ht1.1], by linarith⟩ ⟨by linarith [ht2.1], by linarith⟩ heq
      linarith
    · rw [hleft ⟨ht1.1, h1⟩, hright ⟨le_of_not_ge h2, ht2.2⟩] at heq
      have hmem : γ1 (2 * t1) ∈ (γ1 '' Icc 0 1) ∩ (γ2 '' Icc 0 1) :=
        ⟨⟨2 * t1, ⟨by linarith [ht1.1], by linarith⟩, rfl⟩,
         ⟨2 * t2 - 1, ⟨by linarith [le_of_not_ge h2], by linarith [ht2.2]⟩, heq.symm⟩⟩
      rw [hinter, Set.mem_singleton_iff] at hmem
      have h2eq : 2 * t2 - 1 = 0 := hi2 ⟨by linarith [le_of_not_ge h2], by linarith [ht2.2]⟩
        ⟨le_rfl, zero_le_one⟩ (heq.symm.trans (hmem.trans h20.symm))
      linarith [not_le.mp h2]
    · rw [hright ⟨le_of_not_ge h1, ht1.2⟩, hleft ⟨ht2.1, h2⟩] at heq
      have hmem : γ1 (2 * t2) ∈ (γ1 '' Icc 0 1) ∩ (γ2 '' Icc 0 1) :=
        ⟨⟨2 * t2, ⟨by linarith [ht2.1], by linarith⟩, rfl⟩,
         ⟨2 * t1 - 1, ⟨by linarith [le_of_not_ge h1], by linarith [ht1.2]⟩, heq⟩⟩
      rw [hinter, Set.mem_singleton_iff] at hmem
      have h1eq : 2 * t1 - 1 = 0 := hi2 ⟨by linarith [le_of_not_ge h1], by linarith [ht1.2]⟩
        ⟨le_rfl, zero_le_one⟩ (heq.trans (hmem.trans h20.symm))
      linarith [not_le.mp h1]
    · rw [hright ⟨le_of_not_ge h1, ht1.2⟩, hright ⟨le_of_not_ge h2, ht2.2⟩] at heq
      have := hi2 ⟨by linarith [le_of_not_ge h1], by linarith [ht1.2]⟩
        ⟨by linarith [le_of_not_ge h2], by linarith [ht2.2]⟩ heq
      linarith
  refine ⟨γ, hcont, hinj, by dsimp [γ]; norm_num [h10], by dsimp [γ]; norm_num [h21], ?_⟩
  ext w
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [hleft ⟨by linarith [hs.1], by linarith [hs.2]⟩]; ring_nf
    · refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [hright ⟨by linarith [hs.1], by linarith [hs.2]⟩]; ring_nf
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ 1 / 2
    · left; rw [hleft ⟨ht.1, h⟩]; exact ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · right; rw [hright ⟨le_of_not_ge h, ht.2⟩]
      exact ⟨2 * t - 1, ⟨by linarith [le_of_not_ge h], by linarith [ht.2]⟩, rfl⟩

lemma isArcC_sub {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {s1 s2 : ℝ} (h0 : 0 ≤ s1) (hlt : s1 < s2) (h1 : s2 ≤ 1) :
    IsArcC (γ '' Icc s1 s2) (γ s1) (γ s2) := by
  let φ : ℝ → ℝ := fun t => s1 + t * (s2 - s1)
  have hφ_maps : MapsTo φ (Icc 0 1) (Icc s1 s2) := fun t ht => by
    dsimp [φ]; exact ⟨by nlinarith [ht.1, hlt], by nlinarith [ht.2, hlt]⟩
  refine ⟨γ ∘ φ, hcont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      (hφ_maps.mono_right (Icc_subset_Icc h0 h1)),
    fun t1 ht1 t2 ht2 heq => by
      have h := hinj (Icc_subset_Icc h0 h1 (hφ_maps ht1)) (Icc_subset_Icc h0 h1 (hφ_maps ht2)) heq
      dsimp [φ] at h; nlinarith,
    by simp [φ], by simp [φ], ?_⟩
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s - s1) / (s2 - s1), ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [hs.2])⟩, ?_⟩
    dsimp [φ]; rw [div_mul_cancel₀ _ (by linarith)]; ring_nf
  · rintro ⟨t, ht, rfl⟩
    exact ⟨φ t, hφ_maps ht, rfl⟩

lemma hasLog_of_isArcC {A : Set ℂ} {a b z : ℂ} (hA : IsArcC A a b) (hz : z ∉ A) :
    HasLog A z := by
  rcases hA with ⟨γ, hcont, hinj, _, _, rfl⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t - z ≠ 0 := fun t ht h =>
    hz ⟨t, ht, sub_eq_zero.mp h⟩
  obtain ⟨h, hh_cont, hh_exp⟩ := exists_continuousOn_log_Icc zero_le_one
    (hcont.sub continuousOn_const) hne
  let e : (Icc (0 : ℝ) 1) ≃ (γ '' Icc 0 1) :=
    Equiv.ofBijective (fun t => ⟨γ t.1, ⟨t.1, t.2, rfl⟩⟩)
      ⟨fun t1 t2 heq => Subtype.ext (hinj t1.2 t2.2 (congrArg Subtype.val heq)),
       fun ⟨w, t, ht, hw⟩ => ⟨⟨t, ht⟩, Subtype.ext hw⟩⟩
  have he_cont : Continuous e := by
    exact Continuous.subtype_mk hcont.restrict _
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hHomeo : (Icc (0 : ℝ) 1) ≃ₜ (γ '' Icc 0 1) := he_cont.homeoOfEquivCompactToT2
  let g : ℂ → ℂ := fun w => if hw : w ∈ γ '' Icc 0 1 then h (hHomeo.symm ⟨w, hw⟩).1 else 0
  have hg_cont : ContinuousOn g (γ '' Icc 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have hcomp : Continuous (fun w : (γ '' Icc 0 1) => h (hHomeo.symm w).1) :=
      hh_cont.restrict.comp hHomeo.symm.continuous
    refine hcomp.congr fun w => ?_
    dsimp [Set.restrict, g]; rw [dif_pos w.2]
  refine ⟨g, hg_cont, fun w hw => ?_⟩
  dsimp [g]; rw [dif_pos hw]
  have hsym := hHomeo.apply_symm_apply ⟨w, hw⟩
  have hval : γ (hHomeo.symm ⟨w, hw⟩).1 = w := congrArg Subtype.val hsym
  rw [hh_exp _ (hHomeo.symm ⟨w, hw⟩).2]
  dsimp only [Pi.sub_apply]
  rw [hval]

lemma janiszewski_hasLog {K1 K2 : Set ℂ} (hK1 : IsClosed K1) (hK2 : IsClosed K2)
    (hinter : IsConnected (K1 ∩ K2)) {z : ℂ} (h1 : HasLog K1 z) (h2 : HasLog K2 z) :
    HasLog (K1 ∪ K2) z := by
  rcases h1 with ⟨g1, hg1_cont, hg1_exp⟩
  rcases h2 with ⟨g2, hg2_cont, hg2_exp⟩
  obtain ⟨k, hk⟩ := exp_eq_exp_const_on_connected hinter
    (hg1_cont.mono inter_subset_left) (hg2_cont.mono inter_subset_right)
    (fun w hw => by rw [hg1_exp w hw.1, hg2_exp w hw.2])
  let g2' : ℂ → ℂ := fun w => g2 w + (k : ℂ) * (2 * Real.pi * Complex.I)
  have hg2'_cont : ContinuousOn g2' K2 := hg2_cont.add continuousOn_const
  have hg2'_exp : ∀ w ∈ K2, Complex.exp (g2' w) = w - z := fun w hw => by
    dsimp [g2']
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hg2_exp w hw]
  let g : ℂ → ℂ := fun w => if w ∈ K1 then g1 w else g2' w
  have hg_left : EqOn g g1 K1 := fun w hw => by dsimp [g]; rw [if_pos hw]
  have hg_right : EqOn g g2' K2 := fun w hw => by
    dsimp [g]
    by_cases hw1 : w ∈ K1
    · rw [if_pos hw1]; dsimp [g2']; linear_combination hk w ⟨hw1, hw⟩
    · rw [if_neg hw1]
  refine ⟨g, (hg1_cont.congr hg_left).union_of_isClosed (hg2'_cont.congr hg_right) hK1 hK2,
    fun w hw => ?_⟩
  rcases hw with hw1 | hw2
  · rw [hg_left hw1]; exact hg1_exp w hw1
  · rw [hg_right hw2]; exact hg2'_exp w hw2

lemma mem_closure_unboundedComp_of_two_arcs {T B : Set ℂ} {u v : ℂ}
    (hT : IsArcC T u v) (hB : IsArcC B u v) (hinter : T ∩ B = {u, v})
    {p : ℂ} (hp : p ∈ B \ {u, v}) :
    p ∈ closure (unboundedComp (T ∪ B)) := by
  rcases hB with ⟨γB, hγB_cont, hγB_inj, hγB0, hγB1, rfl⟩
  have hB_comp : IsCompact (γB '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγB_cont
  have hT_comp : IsCompact T := isArcC_isCompact hT
  have hC_comp : IsCompact (T ∪ γB '' Icc 0 1) := hT_comp.union hB_comp
  obtain ⟨⟨tp, htp, rfl⟩, hp_ne⟩ := hp
  have htp_pos : 0 < tp := lt_of_le_of_ne htp.1 (fun h => hp_ne (Or.inl (by rw [← h, hγB0])))
  have htp_lt1 : tp < 1 := lt_of_le_of_ne htp.2 (fun h => hp_ne (Or.inr (Set.mem_singleton_iff.mpr (by rw [h, hγB1]))))
  rw [Metric.mem_closure_iff]
  intro r hr
  -- Pick δ > 0 with [tp - δ, tp + δ] ⊆ (0, 1) and γB([tp - δ, tp + δ]) ⊆ ball (γB tp) r
  have hcont_at : ContinuousWithinAt γB (Icc 0 1) tp := hγB_cont tp htp
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont_at r hr
  let δ : ℝ := min (min (tp / 2) ((1 - tp) / 2)) (δ0 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hs1_pos : 0 < tp - δ := by
    have : δ ≤ tp / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hs2_lt1 : tp + δ < 1 := by
    have : δ ≤ (1 - tp) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hδ_lt0 : δ < δ0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let s1 : ℝ := tp - δ
  let s2 : ℝ := tp + δ
  let A' : Set ℂ := γB '' Icc s1 s2
  let B1 : Set ℂ := γB '' Icc 0 s1
  let B2 : Set ℂ := γB '' Icc s2 1
  have hA'_sub_ball : A' ⊆ Metric.ball (γB tp) r := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Metric.mem_ball]
    refine hδ0 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- Build B' = B1 ∪ T ∪ B2 as a single Jordan arc!
  have hB1_arc : IsArcC B1 u (γB s1) := by
    have := isArcC_sub hγB_cont hγB_inj le_rfl hs1_pos (by linarith)
    rwa [hγB0] at this
  have hB2_arc : IsArcC B2 (γB s2) v := by
    have := isArcC_sub hγB_cont hγB_inj (by linarith) hs2_lt1 le_rfl
    rwa [hγB1] at this
  have hB1_T : B1 ∩ T = {u} := by
    ext w
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hwT⟩
      have hmem : γB s ∈ T ∩ (γB '' Icc 0 1) := ⟨hwT, ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩⟩
      rw [hinter] at hmem
      rcases hmem with h | h
      · exact h
      · exfalso
        have : s = 1 := hγB_inj ⟨hs.1, by linarith [hs.2]⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hγB1.symm)
        linarith [hs.2]
    · intro hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
      refine ⟨⟨0, ⟨le_rfl, le_of_lt hs1_pos⟩, hγB0⟩, ?_⟩
      have hu : u ∈ T ∩ (γB '' Icc 0 1) := by rw [hinter]; left; rfl
      exact hu.1
  have hB1T_arc : IsArcC (B1 ∪ T) (γB s1) v := by
    rw [Set.union_comm]
    have h1 := isArcC_concat (isArcC_symm hB1_arc) hT hB1_T
    rwa [Set.union_comm] at h1
  have hB1T_B2 : (B1 ∪ T) ∩ B2 = {v} := by
    ext w
    constructor
    · rintro ⟨hw1 | hwT, ⟨s, hs, rfl⟩⟩
      · rcases hw1 with ⟨s', hs', heq⟩
        have := hγB_inj ⟨hs'.1, by linarith [hs'.2]⟩ ⟨by linarith [hs.1], hs.2⟩ heq
        linarith [hs'.2, hs.1]
      · have hmem : γB s ∈ T ∩ (γB '' Icc 0 1) := ⟨hwT, ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩⟩
        rw [hinter] at hmem
        rcases hmem with h | h
        · exfalso
          have : s = 0 := hγB_inj ⟨by linarith [hs.1], hs.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hγB0.symm)
          linarith [hs.1]
        · exact h
    · intro hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
      have hv : v ∈ T ∩ (γB '' Icc 0 1) := by rw [hinter]; right; rfl
      exact ⟨Or.inr hv.1, ⟨1, ⟨le_of_lt hs2_lt1, le_rfl⟩, hγB1⟩⟩
  let B' : Set ℂ := (B1 ∪ T) ∪ B2
  have hB'_arc : IsArcC B' (γB s1) (γB s2) :=
    isArcC_concat hB1T_arc (isArcC_symm hB2_arc) hB1T_B2
  have hB'_comp : IsCompact B' := isArcC_isCompact hB'_arc
  have hC_eq : T ∪ γB '' Icc 0 1 = A' ∪ B' := by
    ext w
    constructor
    · rintro (hwT | ⟨s, hs, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr hwT))
      · by_cases h1 : s ≤ s1
        · exact Or.inr (Or.inl (Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩))
        · by_cases h2 : s ≤ s2
          · exact Or.inl ⟨s, ⟨le_of_not_ge h1, h2⟩, rfl⟩
          · exact Or.inr (Or.inr ⟨s, ⟨le_of_not_ge h2, hs.2⟩, rfl⟩)
    · rintro (⟨s, hs, rfl⟩ | ((⟨s, hs, rfl⟩ | hwT) | ⟨s, hs, rfl⟩))
      · exact Or.inr ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
      · exact Or.inl hwT
      · exact Or.inr ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
  have hp_not_B' : γB tp ∉ B' := by
    rintro ((⟨s, hs, heq⟩ | hwT) | ⟨s, hs, heq⟩)
    · have := hγB_inj ⟨hs.1, by linarith [hs.2]⟩ htp heq; linarith [hs.2]
    · have hmem : γB tp ∈ T ∩ (γB '' Icc 0 1) := ⟨hwT, ⟨tp, htp, rfl⟩⟩
      rw [hinter] at hmem; exact hp_ne hmem
    · have := hγB_inj ⟨by linarith [hs.1], hs.2⟩ htp heq; linarith [hs.1]
  -- Since B' is a Jordan arc, B'ᶜ = unboundedComp B' is open and connected, hence path-connected!
  have hB'_compl_eq : B'ᶜ = unboundedComp B' := by
    ext w
    constructor
    · intro hw
      refine ⟨hw, fun hb => ?_⟩
      exact not_hasLog_of_mem_interiorRegionC hB'_comp ⟨hw, hb⟩ (hasLog_of_isArcC hB'_arc hw)
    · exact fun hw => hw.1
  have hB'_path : IsPathConnected B'ᶜ := by
    rw [hB'_compl_eq]
    exact isPathConnected_of_isOpen_isConnected (isOpen_unboundedComp hB'_comp)
      (isConnected_unboundedComp hB'_comp)
  obtain ⟨q, hq_unb⟩ := (isConnected_unboundedComp hC_comp).nonempty
  have hq_not_B' : q ∈ B'ᶜ := fun hqB' => hq_unb.1 (hC_eq ▸ Or.inr hqB')
  obtain ⟨α, hα_in⟩ := hB'_path.joinedIn (γB tp) hp_not_B' q hq_not_B'
  -- Let s0 = sSup {t : ℝ | t ∈ Icc 0 1 ∧ α ⟨t, _⟩ ∈ A'}
  let αR : ℝ → ℂ := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then α ⟨t, ht⟩ else q
  have hαR_cont : ContinuousOn αR (Icc 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact α.continuous.congr fun t => by dsimp [Set.restrict, αR]; rw [dif_pos t.2]
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | αR t ∈ A'}
  have hA'_comp : IsCompact A' := isCompact_Icc.image_of_continuousOn
    (hγB_cont.mono (Icc_subset_Icc (le_of_lt hs1_pos) (le_of_lt hs2_lt1)))
  have hS_closed : IsClosed S := by
    have hpre : IsClosed {t : Icc (0 : ℝ) 1 | α t ∈ A'} := hA'_comp.isClosed.preimage α.continuous
    have heq : S = Subtype.val '' {t : Icc (0 : ℝ) 1 | α t ∈ A'} := by
      ext t
      constructor
      · rintro ⟨ht, hmem⟩
        refine ⟨⟨t, ht⟩, ?_, rfl⟩
        dsimp [αR] at hmem; rw [dif_pos ht] at hmem; exact hmem
      · rintro ⟨⟨t, ht⟩, hmem, rfl⟩
        refine ⟨ht, ?_⟩; dsimp [αR]; rw [dif_pos ht]; exact hmem
    rw [heq]
    haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (isCompact_univ.of_isClosed_subset hpre (subset_univ _)).image
      continuous_subtype_val |>.isClosed
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    dsimp [αR]; rw [if_pos (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rw [α.source]
    exact ⟨tp, ⟨by linarith, by linarith⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let s0 : ℝ := sSup S
  have hs0_mem : s0 ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hs0_lt1 : s0 < 1 := by
    refine lt_of_le_of_ne hs0_mem.1.2 (fun h1 => ?_)
    have hqA' : αR 1 ∈ A' := h1 ▸ hs0_mem.2
    dsimp [αR] at hqA'; rw [if_pos (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)] at hqA'
    rw [α.target] at hqA'
    exact hq_unb.1 (hC_eq ▸ Or.inl hqA')
  -- On (s0, 1], αR avoids A' ∪ B' = C, and αR 1 = q ∈ unboundedComp C!
  have himg_compl : αR '' Ioc s0 1 ⊆ (T ∪ γB '' Icc 0 1)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hwC
    rw [hC_eq] at hwC
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs0_mem.1.1 (le_of_lt ht.1), ht.2⟩
    rcases hwC with hwA' | hwB'
    · have htS : t ∈ S := ⟨ht_Icc, hwA'⟩
      exact not_lt_of_ge (le_csSup hS_bdd htS) ht.1
    · dsimp [αR] at hwB'; rw [dif_pos ht_Icc] at hwB'
      exact hα_in ⟨t, ht_Icc⟩ hwB'
  have hq_in_img : q ∈ αR '' Ioc s0 1 := by
    refine ⟨1, ⟨hs0_lt1, le_rfl⟩, ?_⟩
    dsimp [αR]; rw [if_pos (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]; exact α.target
  have himg_conn : IsConnected (αR '' Ioc s0 1) :=
    (isConnected_Ioc hs0_lt1).image αR (hαR_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs0_mem.1.1)))
  have himg_sub_unb : αR '' Ioc s0 1 ⊆ unboundedComp (T ∪ γB '' Icc 0 1) := by
    obtain ⟨R, hR, hKR⟩ := exists_ball_superset_compact hC_comp
    have heq := unboundedComp_eq_connectedComponentIn hC_comp hR hKR
    rw [heq] at hq_unb ⊢
    have hcomp_eq : connectedComponentIn (T ∪ γB '' Icc 0 1)ᶜ q =
        connectedComponentIn (T ∪ γB '' Icc 0 1)ᶜ ((R + 1 : ℝ) : ℂ) :=
      (connectedComponentIn_eq hq_unb).symm
    rw [← hcomp_eq]
    exact himg_conn.isPreconnected.subset_connectedComponentIn hq_in_img himg_compl
  -- Pick t ∈ (s0, 1] so close to s0 that αR t ∈ ball (γB tp) r
  have hαs0_ball : αR s0 ∈ Metric.ball (γB tp) r := hA'_sub_ball hs0_mem.2
  have hcont_s0 : ContinuousWithinAt αR (Icc 0 1) s0 := hαR_cont s0 hs0_mem.1
  rw [Metric.continuousWithinAt_iff] at hcont_s0
  have hr' : 0 < r - dist (αR s0) (γB tp) := sub_pos.mpr (Metric.mem_ball.mp hαs0_ball)
  obtain ⟨η, hη_pos, hη⟩ := hcont_s0 (r - dist (αR s0) (γB tp)) hr'
  let t1 : ℝ := min 1 (s0 + η / 2)
  have ht1_gt : s0 < t1 := lt_min hs0_lt1 (by linarith)
  have ht1_le : t1 ≤ 1 := min_le_left _ _
  have ht1_Icc : t1 ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs0_mem.1.1 (le_of_lt ht1_gt), ht1_le⟩
  have ht1_dist : dist t1 s0 < η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
    have : t1 ≤ s0 + η / 2 := min_le_right _ _
    linarith
  have hαt1_close : dist (αR t1) (αR s0) < r - dist (αR s0) (γB tp) := hη ht1_Icc ht1_dist
  refine ⟨αR t1, himg_sub_unb ⟨t1, ⟨ht1_gt, ht1_le⟩, rfl⟩, ?_⟩
  rw [dist_comm]
  calc dist (αR t1) (γB tp) ≤ dist (αR t1) (αR s0) + dist (αR s0) (γB tp) := dist_triangle _ _ _
    _ < r := by linarith

/-! ### 5. Main theorem on `ℂ` and transport back to `Plane` -/

theorem mainC
    (v₁ v₂ v₃ v₄ : ℂ) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (A₁₂ A₂₃ A₃₄ A₄₁ A₁₃ : Set ℂ)
    (hA12 : IsArcC A₁₂ v₁ v₂) (hA23 : IsArcC A₂₃ v₂ v₃)
    (hA34 : IsArcC A₃₄ v₃ v₄) (hA41 : IsArcC A₄₁ v₄ v₁)
    (hA13 : IsArcC A₁₃ v₁ v₃)
    (hi12 : A₁₂ ∩ A₂₃ = {v₂}) (hi23 : A₂₃ ∩ A₃₄ = {v₃})
    (hi34 : A₃₄ ∩ A₄₁ = {v₄}) (hi41 : A₄₁ ∩ A₁₂ = {v₁})
    (hd13 : A₁₂ ∩ A₃₄ = ∅) (hd24 : A₂₃ ∩ A₄₁ = ∅)
    (hA13_int : A₁₃ \ {v₁, v₃} ⊆ interiorRegionC (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁)) :
    interiorRegionC (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) =
      interiorRegionC (A₁₂ ∪ A₂₃ ∪ A₁₃) ∪ (A₁₃ \ {v₁, v₃}) ∪
        interiorRegionC (A₁₃ ∪ A₃₄ ∪ A₄₁) := by
  let T : Set ℂ := A₁₂ ∪ A₂₃
  let B : Set ℂ := A₃₄ ∪ A₄₁
  let C : Set ℂ := A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁
  let C1 : Set ℂ := A₁₂ ∪ A₂₃ ∪ A₁₃
  let C2 : Set ℂ := A₁₃ ∪ A₃₄ ∪ A₄₁
  have hT_arc : IsArcC T v₁ v₃ := isArcC_concat hA12 hA23 hi12
  have hB_arc' : IsArcC B v₃ v₁ := isArcC_concat hA34 hA41 hi34
  have hB_arc : IsArcC B v₁ v₃ := isArcC_symm hB_arc'
  have hC_eq : C = T ∪ B := by simp only [C, T, B, Set.union_assoc]
  have hC1_eq : C1 = T ∪ A₁₃ := rfl
  have hC2_eq : C2 = A₁₃ ∪ B := by simp only [C2, B, Set.union_assoc]
  have hT_comp : IsCompact T := isArcC_isCompact hT_arc
  have hB_comp : IsCompact B := isArcC_isCompact hB_arc
  have hA13_comp : IsCompact A₁₃ := isArcC_isCompact hA13
  have hC_comp : IsCompact C := by rw [hC_eq]; exact hT_comp.union hB_comp
  have hC1_comp : IsCompact C1 := hT_comp.union hA13_comp
  have hC2_comp : IsCompact C2 := by rw [hC2_eq]; exact hA13_comp.union hB_comp
  have hTB_inter : T ∩ B = {v₁, v₃} := by
    ext w
    constructor
    · rintro ⟨hw12 | hw23, hw34 | hw41⟩
      · exfalso; have : w ∈ (∅ : Set ℂ) := hd13 ▸ ⟨hw12, hw34⟩; exact this
      · left; have : w ∈ ({v₁} : Set ℂ) := hi41 ▸ ⟨hw41, hw12⟩; exact this
      · right; have : w ∈ ({v₃} : Set ℂ) := hi23 ▸ ⟨hw23, hw34⟩; exact this
      · exfalso; have : w ∈ (∅ : Set ℂ) := hd24 ▸ ⟨hw23, hw41⟩; exact this
    · rintro (hw | hw)
      · rw [hw]
        have h1 : v₁ ∈ A₄₁ ∩ A₁₂ := by rw [hi41]; rfl
        exact ⟨Or.inl h1.2, Or.inr h1.1⟩
      · rw [Set.mem_singleton_iff] at hw; rw [hw]
        have h3 : v₃ ∈ A₂₃ ∩ A₃₄ := by rw [hi23]; rfl
        exact ⟨Or.inr h3.1, Or.inl h3.2⟩
  have hv1_A13 : v₁ ∈ A₁₃ := by
    rcases hA13 with ⟨γ, _, _, h0, _, rfl⟩; exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hv3_A13 : v₃ ∈ A₁₃ := by
    rcases hA13 with ⟨γ, _, _, _, h1, rfl⟩; exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hC12_inter : C1 ∩ C2 = A₁₃ := by
    ext w
    constructor
    · intro ⟨hw1, hw2⟩
      rw [hC2_eq] at hw2
      rcases hw1 with hwT | hw13
      · rcases hw2 with hw13' | hwB
        · exact hw13'
        · have : w ∈ T ∩ B := ⟨hwT, hwB⟩
          rw [hTB_inter] at this
          rcases this with hw | hw
          · rw [hw]; exact hv1_A13
          · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hv3_A13
      · exact hw13
    · intro hw; exact ⟨Or.inr hw, by rw [hC2_eq]; exact Or.inl hw⟩
  -- Unbounded component inclusions: unboundedComp C ⊆ unboundedComp C1 and unboundedComp C2
  have hunb_sub_C1 : unboundedComp C ⊆ unboundedComp C1 := by
    refine unboundedComp_subset_of_disjoint hC1_comp hC_comp (fun w hw hwC1 => ?_)
    rcases hwC1 with hwT | hw13
    · exact hw.1 (by show w ∈ C; rw [hC_eq]; exact Or.inl hwT)
    · by_cases h13e : w ∈ ({v₁, v₃} : Set ℂ)
      · have hTB : w ∈ T ∩ B := hTB_inter.symm ▸ h13e
        exact hw.1 (by show w ∈ C; rw [hC_eq]; exact Or.inl hTB.1)
      · exact hw.2 (hA13_int ⟨hw13, h13e⟩).2
  have hunb_sub_C2 : unboundedComp C ⊆ unboundedComp C2 := by
    refine unboundedComp_subset_of_disjoint hC2_comp hC_comp (fun w hw hwC2 => ?_)
    rw [hC2_eq] at hwC2
    rcases hwC2 with hw13 | hwB
    · by_cases h13e : w ∈ ({v₁, v₃} : Set ℂ)
      · have hTB : w ∈ T ∩ B := hTB_inter.symm ▸ h13e
        exact hw.1 (by show w ∈ C; rw [hC_eq]; exact Or.inl hTB.1)
      · exact hw.2 (hA13_int ⟨hw13, h13e⟩).2
    · exact hw.1 (by show w ∈ C; rw [hC_eq]; exact Or.inr hwB)
  ext z
  constructor
  · -- (⊆): z ∈ Int(C) → z ∈ Int(C1) ∪ (A13 \ {v1, v3}) ∪ Int(C2)
    intro hzC
    by_cases hz13 : z ∈ A₁₃
    · left; right
      refine ⟨hz13, fun h => hzC.1 ?_⟩
      have hTB : z ∈ T ∩ B := hTB_inter.symm ▸ h
      show z ∈ C; rw [hC_eq]; exact Or.inl hTB.1
    · have hzC1 : z ∉ C1 := fun h => by
        rcases h with hT | h13
        · exact hzC.1 (by show z ∈ C; rw [hC_eq]; exact Or.inl hT)
        · exact hz13 h13
      have hzC2 : z ∉ C2 := fun h => by
        rw [hC2_eq] at h
        rcases h with h13 | hB
        · exact hz13 h13
        · exact hzC.1 (by show z ∈ C; rw [hC_eq]; exact Or.inr hB)
      by_contra hneither
      have hnot1 : z ∉ interiorRegionC C1 := fun h => hneither (Or.inl (Or.inl h))
      have hnot2 : z ∉ interiorRegionC C2 := fun h => hneither (Or.inr h)
      have hL1 : HasLog C1 z := by
        by_contra h; exact hnot1 ((interiorRegionC_iff_not_hasLog hC1_comp hzC1).mpr h)
      have hL2 : HasLog C2 z := by
        by_contra h; exact hnot2 ((interiorRegionC_iff_not_hasLog hC2_comp hzC2).mpr h)
      have hL12 : HasLog (C1 ∪ C2) z :=
        janiszewski_hasLog hC1_comp.isClosed hC2_comp.isClosed
          (hC12_inter ▸ isArcC_isConnected hA13) hL1 hL2
      have hLC : HasLog C z := by
        rcases hL12 with ⟨g, hg_cont, hg_exp⟩
        have hsub : C ⊆ C1 ∪ C2 := by
          rw [hC_eq, hC1_eq, hC2_eq]
          rintro w (hwT | hwB)
          · exact Or.inl (Or.inl hwT)
          · exact Or.inr (Or.inr hwB)
        exact ⟨g, hg_cont.mono hsub, fun w hw => hg_exp w (hsub hw)⟩
      exact (interiorRegionC_iff_not_hasLog hC_comp hzC.1).mp hzC hLC
  · -- (⊇): z ∈ Int(C1) ∪ (A13 \ {v1, v3}) ∪ Int(C2) → z ∈ Int(C)
    rintro ((hz1 | hz13) | hz2)
    · -- z ∈ Int(C1)
      have hz_not_unb : z ∉ unboundedComp C := fun h => (hunb_sub_C1 h).2 hz1.2
      have hz_not_C : z ∉ C := by
        intro hzC
        rw [hC_eq] at hzC
        rcases hzC with hzT | hzB
        · exact hz1.1 (Or.inl hzT)
        · have hzB_in : z ∈ B \ {v₁, v₃} := ⟨hzB, fun h => by
            have hTB : z ∈ T ∩ B := hTB_inter.symm ▸ h
            exact hz1.1 (Or.inl hTB.1)⟩
          have hz_clC : z ∈ closure (unboundedComp C) := by
            rw [hC_eq]
            exact mem_closure_unboundedComp_of_two_arcs hT_arc hB_arc hTB_inter hzB_in
          have hz_cl1 : z ∈ closure (unboundedComp C1) := closure_mono hunb_sub_C1 hz_clC
          have hcomp_open : IsOpen (connectedComponentIn C1ᶜ z) :=
            isOpen_connectedComponentIn_of_isOpen hC1_comp.isClosed.isOpen_compl z
          obtain ⟨y, hy_comp, hy_unb⟩ := mem_closure_iff.mp hz_cl1 _ hcomp_open
            (mem_connectedComponentIn hz1.1)
          have heq : connectedComponentIn C1ᶜ y = connectedComponentIn C1ᶜ z :=
            (connectedComponentIn_eq hy_comp).symm
          exact hy_unb.2 (heq ▸ hz1.2)
      by_contra hni
      exact hz_not_unb ⟨hz_not_C, fun hb => hni ⟨hz_not_C, hb⟩⟩
    · exact hA13_int hz13
    · -- z ∈ Int(C2) (completely symmetric to Int(C1)!)
      have hz_not_unb : z ∉ unboundedComp C := fun h => (hunb_sub_C2 h).2 hz2.2
      have hz_not_C : z ∉ C := by
        intro hzC
        rw [hC_eq] at hzC
        rcases hzC with hzT | hzB
        · have hzT_in : z ∈ T \ {v₁, v₃} := ⟨hzT, fun h => by
            have hTB : z ∈ T ∩ B := hTB_inter.symm ▸ h
            exact hz2.1 (by show z ∈ C2; rw [hC2_eq]; exact Or.inr hTB.2)⟩
          have hBT_inter : B ∩ T = {v₁, v₃} := by rw [Set.inter_comm]; exact hTB_inter
          have hz_clC : z ∈ closure (unboundedComp C) := by
            rw [hC_eq, Set.union_comm]
            exact mem_closure_unboundedComp_of_two_arcs hB_arc hT_arc hBT_inter hzT_in
          have hz_cl2 : z ∈ closure (unboundedComp C2) := closure_mono hunb_sub_C2 hz_clC
          have hcomp_open : IsOpen (connectedComponentIn C2ᶜ z) :=
            isOpen_connectedComponentIn_of_isOpen hC2_comp.isClosed.isOpen_compl z
          obtain ⟨y, hy_comp, hy_unb⟩ := mem_closure_iff.mp hz_cl2 _ hcomp_open
            (mem_connectedComponentIn hz2.1)
          have heq : connectedComponentIn C2ᶜ y = connectedComponentIn C2ᶜ z :=
            (connectedComponentIn_eq hy_comp).symm
          exact hy_unb.2 (heq ▸ hz2.2)
        · exact hz2.1 (by show z ∈ C2; rw [hC2_eq]; exact Or.inr hzB)
      by_contra hni
      exact hz_not_unb ⟨hz_not_C, fun hb => hni ⟨hz_not_C, hb⟩⟩

end MO295013Proof

theorem OMA.solution : type_of% @OMA.S_mo_295013.main := by
  intro v₁ v₂ v₃ v₄ h12 h13 h14 h23 h24 h34 A₁₂ A₂₃ A₃₄ A₄₁ A₁₃
    hA12 hA23 hA34 hA41 hA13 hi12 hi23 hi34 hi41 hd13 hd24 hA13_int
  open MO295013Proof in
  have hmain := mainC (planeToC v₁) (planeToC v₂) (planeToC v₃) (planeToC v₄)
    (fun h => h12 (planeToC.injective h)) (fun h => h13 (planeToC.injective h))
    (fun h => h14 (planeToC.injective h)) (fun h => h23 (planeToC.injective h))
    (fun h => h24 (planeToC.injective h)) (fun h => h34 (planeToC.injective h))
    (planeToC '' A₁₂) (planeToC '' A₂₃) (planeToC '' A₃₄) (planeToC '' A₄₁) (planeToC '' A₁₃)
    (isArcC_of_isArc hA12) (isArcC_of_isArc hA23) (isArcC_of_isArc hA34)
    (isArcC_of_isArc hA41) (isArcC_of_isArc hA13)
    (by rw [← Set.image_inter planeToC.injective, hi12, Set.image_singleton])
    (by rw [← Set.image_inter planeToC.injective, hi23, Set.image_singleton])
    (by rw [← Set.image_inter planeToC.injective, hi34, Set.image_singleton])
    (by rw [← Set.image_inter planeToC.injective, hi41, Set.image_singleton])
    (by rw [← Set.image_inter planeToC.injective, hd13, Set.image_empty])
    (by rw [← Set.image_inter planeToC.injective, hd24, Set.image_empty])
    (by
      rintro _ ⟨⟨z, hz13, rfl⟩, hne⟩
      have hz_in : z ∈ A₁₃ \ {v₁, v₃} := ⟨hz13, fun h => by
        rcases h with rfl | rfl <;> exact hne (by simp)⟩
      have hmem := hA13_int hz_in
      rw [← planeToC_mem_interiorRegionC] at hmem
      simpa only [Set.image_union] using hmem)
  ext z
  have hz_iff : z ∈ OMA.S_mo_295013.interiorRegion (A₁₂ ∪ A₂₃ ∪ A₃₄ ∪ A₄₁) ↔
      planeToC z ∈ interiorRegionC (planeToC '' A₁₂ ∪ planeToC '' A₂₃ ∪ planeToC '' A₃₄ ∪ planeToC '' A₄₁) := by
    rw [← planeToC_mem_interiorRegionC]; simp only [Set.image_union]
  rw [hz_iff, hmain]
  simp only [Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff,
    planeToC.injective.mem_set_image, planeToC.injective.eq_iff, ← Set.image_union,
    planeToC_mem_interiorRegionC]


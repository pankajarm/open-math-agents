import OMAStatements.S_mo_285706
import Mathlib
-- Credit: @pankajarm

open Filter Set

namespace OMA.X183w1C
open OMA.S_mo_285706

theorem M_scale {M : ℝ → ℝ} (hM : IsOrliczFunction M) {l s : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    M (l * s) ≤ l * M s := by
  have := hM.convex.2 (mem_univ s) (mem_univ 0) hl0 (sub_nonneg.mpr hl1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hM.zero] at this
  exact this

theorem M_mono {M : ℝ → ℝ} (hM : IsOrliczFunction M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    M a ≤ M b := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
  · have : a = 0 := by linarith
    subst this; rw [← hb]
  · have h := M_scale hM (div_nonneg ha hb.le) ((div_le_one hb).mpr hab) (s := b)
    rw [div_mul_cancel₀ _ hb.ne'] at h
    calc M a ≤ a / b * M b := h
      _ ≤ 1 * M b := by
        apply mul_le_mul_of_nonneg_right ((div_le_one hb).mpr hab) (hM.nonneg b)
      _ = M b := one_mul _

theorem M_strict {M : ℝ → ℝ} (hM : IsOrliczFunction M) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    M a < M b := by
  have hb : 0 < b := ha.trans_lt hab
  have h := M_scale hM (div_nonneg ha hb.le) ((div_le_one hb).mpr hab.le) (s := b)
  rw [div_mul_cancel₀ _ hb.ne'] at h
  calc M a ≤ a / b * M b := h
    _ < 1 * M b := by
      apply mul_lt_mul_of_pos_right ((div_lt_one hb).mpr hab) (hM.pos b hb)
    _ = M b := one_mul _

theorem M_cont {M : ℝ → ℝ} (hM : IsOrliczFunction M) : Continuous M :=
  continuousOn_univ.mp (hM.convex.continuousOn isOpen_univ)

theorem M_abs {M : ℝ → ℝ} (hM : IsOrliczFunction M) (t : ℝ) : M |t| = M t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact hM.even t

theorem exists_T {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, 0 ≤ t → M t ≤ 1 → t ≤ T := by
  obtain ⟨T, hT⟩ := (hM.tendsto_atTop.eventually (eventually_gt_atTop 1)).exists_forall_of_atTop
  refine ⟨max T 1, by positivity, fun t ht h1 => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hT t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt))
  linarith

/-- Luxemburg sum. -/
noncomputable def LS (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  ∑ k : Fin n, M (|x k| / ρ)

theorem LS_anti {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (h : ρ ≤ ρ') : LS M x ρ' ≤ LS M x ρ := by
  apply Finset.sum_le_sum
  intro k _
  apply M_mono hM (div_nonneg (abs_nonneg _) (hρ.trans_le h).le)
  exact div_le_div_of_nonneg_left (abs_nonneg _) hρ h

theorem lux_nonneg (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ luxemburgNorm M x := by
  apply Real.sInf_nonneg
  intro r hr; exact hr.1.le

theorem lux_le {M : ℝ → ℝ} {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : LS M x ρ ≤ 1) : luxemburgNorm M x ≤ ρ := by
  apply csInf_le ⟨0, fun r hr => hr.1.le⟩
  exact ⟨hρ, h⟩

theorem lux_set_nonempty {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) :
    ∃ ρ, 0 < ρ ∧ LS M x ρ ≤ 1 := by
  set S := ∑ k : Fin n, M (|x k|)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun k _ => hM.nonneg _)
  refine ⟨max 1 S, by positivity, ?_⟩
  have hl0 : 0 ≤ 1 / max 1 S := by positivity
  have hl1 : 1 / max 1 S ≤ 1 := by
    rw [div_le_one (by positivity)]; exact le_max_left _ _
  calc LS M x (max 1 S) = ∑ k : Fin n, M (1 / max 1 S * |x k|) := by
        unfold LS; congr 1; ext k; congr 1; ring
    _ ≤ ∑ k : Fin n, 1 / max 1 S * M (|x k|) :=
        Finset.sum_le_sum (fun k _ => M_scale hM hl0 hl1)
    _ = 1 / max 1 S * S := by rw [Finset.mul_sum]
    _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact le_max_right _ _

theorem LS_le_of_gt {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ}
    (h : luxemburgNorm M x < ρ) : LS M x ρ ≤ 1 := by
  obtain ⟨r0, hr0, hr0'⟩ := lux_set_nonempty hM x
  have hne : ({ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1}).Nonempty := ⟨r0, hr0, hr0'⟩
  obtain ⟨r, ⟨hr, hr1⟩, hrρ⟩ := exists_lt_of_csInf_lt hne h
  exact (LS_anti hM x hr hrρ.le).trans hr1

theorem LS_cont {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : ContinuousAt (LS M x) ρ := by
  unfold LS
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro k _
  exact (M_cont hM).continuousAt.comp (continuousAt_const.div continuousAt_id hρ.ne')

theorem LS_le {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (h : luxemburgNorm M x ≤ ρ) : LS M x ρ ≤ 1 := by
  rcases lt_or_eq_of_le h with h | h
  · exact LS_le_of_gt hM x h
  · have hc := LS_cont hM x hρ
    have : ∀ᶠ r in nhdsWithin ρ (Ioi ρ), LS M x r ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact LS_le_of_gt hM x (h ▸ hr)
    exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) this

theorem LS_ge {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ)
    (hρ : 0 < luxemburgNorm M x) : 1 ≤ LS M x (luxemburgNorm M x) := by
  have hc := LS_cont hM x hρ
  have hev : ∀ᶠ r in nhdsWithin (luxemburgNorm M x) (Ioo 0 (luxemburgNorm M x)), 1 ≤ LS M x r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    by_contra hlt
    push Not at hlt
    have := lux_le x hr.1 hlt.le
    linarith [hr.2]
  have : (nhdsWithin (luxemburgNorm M x) (Ioo 0 (luxemburgNorm M x))).NeBot :=
    right_nhdsWithin_Ioo_neBot hρ
  exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev

theorem lux_pos {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) (k : Fin n)
    (hk : x k ≠ 0) : 0 < luxemburgNorm M x := by
  obtain ⟨T, hT, hTt⟩ := exists_T hM
  obtain ⟨r0, hr0, hr0'⟩ := lux_set_nonempty hM x
  have hb : ∀ r ∈ {ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1}, |x k| / T ≤ r := by
    rintro r ⟨hr, hr1⟩
    have h1 : M (|x k| / r) ≤ 1 := by
      refine le_trans ?_ hr1
      exact Finset.single_le_sum (f := fun k => M (|x k| / r)) (fun i _ => hM.nonneg _)
        (Finset.mem_univ k)
    have := hTt _ (by positivity) h1
    rw [div_le_iff₀ hr] at this
    rw [div_le_iff₀ hT]; linarith
  have hne : ({ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1}).Nonempty := ⟨r0, hr0, hr0'⟩
  have := le_csInf hne hb
  exact lt_of_lt_of_le (div_pos (abs_pos.mpr hk) hT) this

theorem lux_zero {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ)
    (h : luxemburgNorm M x = 0) : ∀ k, x k = 0 := by
  intro k
  by_contra hk
  have := lux_pos hM x k hk
  linarith

theorem cvx_scale {φ : ℝ → ℝ} (hφc : ConvexOn ℝ (Ici 0) φ) (hφ0 : φ 0 = 0) {c w : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 0 ≤ w) : φ (c * w) ≤ c * φ w := by
  have := hφc.2 (mem_Ici.mpr hw) (mem_Ici.mpr le_rfl) hc0 (sub_nonneg.mpr hc1) (by ring)
  simpa [hφ0] using this

theorem ccv_scale {ψ : ℝ → ℝ} (hψc : ConcaveOn ℝ (Ici 0) ψ) (hψ0 : ψ 0 = 0) {c w : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 0 ≤ w) : c * ψ w ≤ ψ (c * w) := by
  have := hψc.2 (mem_Ici.mpr hw) (mem_Ici.mpr le_rfl) hc0 (sub_nonneg.mpr hc1) (by ring)
  simpa [hψ0] using this

/-- `M (u ^ r)` is monotone and positive. -/
theorem Fr_mono {M : ℝ → ℝ} (hM : IsOrliczFunction M) {r : ℝ} (hr : 0 < r) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : M (a ^ r) ≤ M (b ^ r) :=
  M_mono hM (Real.rpow_nonneg ha _) (Real.rpow_le_rpow ha hab hr.le)

theorem Fr_pos {M : ℝ → ℝ} (hM : IsOrliczFunction M) {r : ℝ} (hr : 0 < r) {a : ℝ}
    (ha : 0 < a) : 0 < M (a ^ r) :=
  hM.pos _ (Real.rpow_pos_of_pos ha _)

theorem ext_convex {M : ℝ → ℝ} (hM : IsOrliczFunction M) {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφc : ConvexOn ℝ (Ici 0) φ) (hφ0 : φ 0 = 0)
    (heq : EquivNearZero (fun u => M (u ^ r)) φ) (U : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u ∈ Icc (0 : ℝ) U, M (u ^ r) ≤ A * φ u ∧ φ u ≤ A * M (u ^ r) := by
  obtain ⟨A, u0, hA, hu0, h⟩ := heq
  have hA0 : 0 < A := by linarith
  have hFu0 : 0 < M (u0 ^ r) := Fr_pos hM hr hu0
  have hφu0 : 0 < φ u0 := by
    have := (h u0 ⟨hu0.le, le_rfl⟩).2
    nlinarith
  refine ⟨max A (max (M (U ^ r) / φ u0) (max (φ u0) (φ U) / M (u0 ^ r))), le_max_of_le_left hA,
    fun u hu => ?_⟩
  rcases le_or_gt u u0 with hle | hgt
  · obtain ⟨h1, h2⟩ := h u ⟨hu.1, hle⟩
    constructor
    · calc M (u ^ r) ≤ A * φ u := h2
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _)
          nlinarith [inv_pos.mpr hA0, hM.nonneg (u ^ r)]
    · have : φ u ≤ A * M (u ^ r) := by
        have := mul_le_mul_of_nonneg_left h1 hA0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg _))
  · have hu' : 0 < u := hu0.trans hgt
    -- lower bound on φ u
    have hφu : φ u0 ≤ φ u := by
      have := cvx_scale hφc hφ0 (c := u0 / u) (w := u) (div_nonneg hu0.le hu'.le)
        ((div_le_one hu').mpr hgt.le) hu'.le
      rw [div_mul_cancel₀ _ hu'.ne'] at this
      have h3 : u0 / u * φ u ≤ φ u := by
        have : 0 ≤ φ u := by
          by_contra hneg; push Not at hneg
          have : u0 / u * φ u < 0 := mul_neg_of_pos_of_neg (div_pos hu0 hu') hneg
          linarith
        exact mul_le_of_le_one_left this ((div_le_one hu').mpr hgt.le)
      linarith
    have hφup : φ u ≤ max (φ u0) (φ U) := by
      apply hφc.le_on_segment (mem_Ici.mpr hu0.le) (mem_Ici.mpr (hu0.le.trans (hgt.le.trans hu.2)))
      rw [segment_eq_Icc (hgt.le.trans hu.2)]
      exact ⟨hgt.le, hu.2⟩
    have hFu : M (u ^ r) ≤ M (U ^ r) := Fr_mono hM hr hu'.le hu.2
    have hFu1 : M (u0 ^ r) ≤ M (u ^ r) := Fr_mono hM hr hu0.le hgt.le
    constructor
    · calc M (u ^ r) ≤ M (U ^ r) := hFu
        _ = M (U ^ r) / φ u0 * φ u0 := by field_simp
        _ ≤ M (U ^ r) / φ u0 * φ u := by
          apply mul_le_mul_of_nonneg_left hφu
          exact div_nonneg (hM.nonneg _) hφu0.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right
          · exact le_max_of_le_right (le_max_left _ _)
          · linarith
    · calc φ u ≤ max (φ u0) (φ U) := hφup
        _ = max (φ u0) (φ U) / M (u0 ^ r) * M (u0 ^ r) := by field_simp
        _ ≤ max (φ u0) (φ U) / M (u0 ^ r) * M (u ^ r) := by
          apply mul_le_mul_of_nonneg_left hFu1
          exact div_nonneg (le_max_of_le_left hφu0.le) (hM.nonneg _)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right
          · exact le_max_of_le_right (le_max_right _ _)
          · exact hM.nonneg _

theorem ext_concave {M : ℝ → ℝ} (hM : IsOrliczFunction M) {r : ℝ} (hr : 0 < r) {ψ : ℝ → ℝ}
    (hψc : ConcaveOn ℝ (Ici 0) ψ) (hψ0 : ψ 0 = 0) (hψn : ∀ u, 0 ≤ u → 0 ≤ ψ u)
    (heq : EquivNearZero (fun u => M (u ^ r)) ψ) (U : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u ∈ Icc (0 : ℝ) U, M (u ^ r) ≤ A * ψ u ∧ ψ u ≤ A * M (u ^ r) := by
  obtain ⟨A, u0, hA, hu0, h⟩ := heq
  have hA0 : 0 < A := by linarith
  have hFu0 : 0 < M (u0 ^ r) := Fr_pos hM hr hu0
  have hψu0 : 0 < ψ u0 := by
    have := (h u0 ⟨hu0.le, le_rfl⟩).2
    nlinarith
  refine ⟨max A (max (2 * M (U ^ r) / ψ u0) (U * ψ u0 / (u0 * M (u0 ^ r)))),
    le_max_of_le_left hA, fun u hu => ?_⟩
  rcases le_or_gt u u0 with hle | hgt
  · obtain ⟨h1, h2⟩ := h u ⟨hu.1, hle⟩
    constructor
    · calc M (u ^ r) ≤ A * ψ u := h2
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _) (hψn u hu.1)
    · have : ψ u ≤ A * M (u ^ r) := by
        have := mul_le_mul_of_nonneg_left h1 hA0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg _))
  · have hu' : 0 < u := hu0.trans hgt
    have hUu : u ≤ U := hu.2
    have hU : 0 < U := hu'.trans_le hUu
    have hψup : ψ u ≤ u / u0 * ψ u0 := by
      have := ccv_scale hψc hψ0 (c := u0 / u) (w := u) (div_nonneg hu0.le hu'.le)
        ((div_le_one hu').mpr hgt.le) hu'.le
      rw [div_mul_cancel₀ _ hu'.ne'] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hu0]
      rw [div_mul_eq_mul_div, div_le_iff₀ hu'] at this
      linarith
    have hψlow : ψ u0 / 2 ≤ ψ u := by
      set l := (2 * U - u) / (2 * U - u0)
      have hden : 0 < 2 * U - u0 := by linarith
      have hl0 : 0 ≤ l := div_nonneg (by linarith) hden.le
      have hl1 : 0 ≤ 1 - l := by
        rw [sub_nonneg, div_le_one hden]; linarith
      have hl2 : 1 / 2 ≤ l := by
        rw [le_div_iff₀ hden]; linarith
      have hc := hψc.2 (mem_Ici.mpr hu0.le) (mem_Ici.mpr (by linarith : (0:ℝ) ≤ 2 * U)) hl0 hl1
        (by ring)
      have he : l • u0 + (1 - l) • (2 * U) = u := by
        simp only [smul_eq_mul, l]; field_simp; ring
      rw [he] at hc
      simp only [smul_eq_mul] at hc
      have := hψn (2 * U) (by linarith)
      nlinarith
    have hFu : M (u ^ r) ≤ M (U ^ r) := Fr_mono hM hr hu'.le hUu
    have hFu1 : M (u0 ^ r) ≤ M (u ^ r) := Fr_mono hM hr hu0.le hgt.le
    constructor
    · calc M (u ^ r) ≤ M (U ^ r) := hFu
        _ = 2 * M (U ^ r) / ψ u0 * (ψ u0 / 2) := by field_simp
        _ ≤ 2 * M (U ^ r) / ψ u0 * ψ u := by
          apply mul_le_mul_of_nonneg_left hψlow
          exact div_nonneg (by linarith [hM.nonneg (U ^ r)]) hψu0.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right
          · exact le_max_of_le_right (le_max_left _ _)
          · linarith
    · calc ψ u ≤ u / u0 * ψ u0 := hψup
        _ ≤ U / u0 * ψ u0 := by
          apply mul_le_mul_of_nonneg_right _ hψu0.le
          exact div_le_div_of_nonneg_right hUu hu0.le
        _ = U * ψ u0 / (u0 * M (u0 ^ r)) * M (u0 ^ r) := by field_simp
        _ ≤ U * ψ u0 / (u0 * M (u0 ^ r)) * M (u ^ r) := by
          apply mul_le_mul_of_nonneg_left hFu1
          positivity
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right
          · exact le_max_of_le_right (le_max_right _ _)
          · exact hM.nonneg _

theorem lux_le_zero {M : ℝ → ℝ} {n : ℕ} (x : Fin n → ℝ) (h : ∀ ε, 0 < ε → LS M x ε ≤ 1) :
    luxemburgNorm M x ≤ 0 := by
  by_contra hc
  push Not at hc
  have := lux_le x (half_pos hc) (h _ (half_pos hc))
  linarith

theorem pconv_of {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ}
    (hφc : ConvexOn ℝ (Ici 0) φ) (hφ0 : φ 0 = 0)
    (heq : EquivNearZero (fun u => M (u ^ (1 / p))) φ) : IsPConvex M p := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1 / p := by positivity
  obtain ⟨T, hT, hTt⟩ := exists_T hM
  obtain ⟨A, hA, hAeq⟩ := ext_convex hM hr hφc hφ0 heq (T ^ p)
  have hA0 : 0 < A := by linarith
  refine ⟨(A ^ 2) ^ (1 / p), by positivity, fun m n x => ?_⟩
  set ρ : Fin m → ℝ := fun j => luxemburgNorm M (x j) with hρdef
  set R := ∑ j, ρ j ^ p with hRdef
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => lux_nonneg M (x j)
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hρ0 j) _)
  have hroot : ∀ s, 0 ≤ s → M ((s ^ p) ^ (1 / p)) = M s := by
    intro s hs; rw [one_div, Real.rpow_rpow_inv hs hp0.ne']
  set y : Fin n → ℝ := fun k => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p) with hydef
  have hy0 : ∀ k, 0 ≤ y k := fun k => Real.rpow_nonneg
    (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  show luxemburgNorm M y ≤ (A ^ 2) ^ (1 / p) * R ^ (1 / p)
  rcases eq_or_lt_of_le hR0 with hR | hR
  · have hall : ∀ j, ρ j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Real.rpow_nonneg (hρ0 j) p)).mp hR.symm j (Finset.mem_univ j)
      exact (Real.rpow_eq_zero (hρ0 j) hp0.ne').mp this
    have hx0 : ∀ j k, x j k = 0 := fun j k => lux_zero hM (x j) (hall j) k
    rw [← hR, Real.zero_rpow hr.ne', mul_zero]
    apply lux_le_zero
    intro ε hε
    unfold LS
    have : ∀ k, y k = 0 := by
      intro k
      simp only [hydef, hx0, abs_zero, Real.zero_rpow hp0.ne', Finset.sum_const_zero]
      exact Real.zero_rpow hr.ne'
    simp [this, hM.zero]
  · apply lux_le _ (by positivity)
    set a : Fin m → Fin n → ℝ := fun j k => |x j k| ^ p with hadef
    set v : Fin m → Fin n → ℝ := fun j k => a j k / ρ j ^ p with hvdef
    set w : Fin m → ℝ := fun j => ρ j ^ p / R with hwdef
    have hw0 : ∀ j, 0 ≤ w j := fun j => div_nonneg (Real.rpow_nonneg (hρ0 j) _) hR.le
    have hw1 : ∑ j, w j = 1 := by
      simp only [hwdef]; rw [← Finset.sum_div, div_self hR.ne']
    have ha0 : ∀ j k, 0 ≤ a j k := fun j k => Real.rpow_nonneg (abs_nonneg _) _
    have hLS : ∀ j, 0 < ρ j → LS M (x j) (ρ j) ≤ 1 := fun j hj => LS_le hM (x j) hj le_rfl
    have hv : ∀ j k, 0 < ρ j → M (v j k ^ (1 / p)) = M (|x j k| / ρ j) := by
      intro j k hj
      simp only [hvdef, hadef]
      rw [← Real.div_rpow (abs_nonneg _) (hρ0 j)]
      exact hroot _ (div_nonneg (abs_nonneg _) (hρ0 j))
    have hvr : ∀ j k, v j k ∈ Icc (0 : ℝ) (T ^ p) := by
      intro j k
      rcases eq_or_lt_of_le (hρ0 j) with hj | hj
      · simp only [hvdef, ← hj, Real.zero_rpow hp0.ne', div_zero]
        exact ⟨le_rfl, Real.rpow_nonneg hT.le _⟩
      · refine ⟨div_nonneg (ha0 j k) (Real.rpow_nonneg (hρ0 j) _), ?_⟩
        have h1 : M (|x j k| / ρ j) ≤ 1 := by
          refine le_trans ?_ (hLS j hj)
          exact Finset.single_le_sum (f := fun k => M (|x j k| / ρ j)) (fun i _ => hM.nonneg _)
            (Finset.mem_univ k)
        have h2 := hTt _ (div_nonneg (abs_nonneg _) (hρ0 j)) h1
        simp only [hvdef, hadef]
        rw [← Real.div_rpow (abs_nonneg _) (hρ0 j)]
        exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (hρ0 j)) h2 hp0.le
    set W : Fin n → ℝ := fun k => ∑ j, w j * v j k with hWdef
    have hWr : ∀ k, W k ∈ Icc (0 : ℝ) (T ^ p) := by
      intro k
      refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hw0 j) (hvr j k).1), ?_⟩
      calc W k ≤ ∑ j, w j * T ^ p :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hvr j k).2 (hw0 j))
        _ = T ^ p := by rw [← Finset.sum_mul, hw1, one_mul]
    have hWa : ∀ k, W k = (∑ j, a j k) / R := by
      intro k
      simp only [hWdef, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rcases eq_or_lt_of_le (hρ0 j) with hj | hj
      · have hx : x j k = 0 := lux_zero hM (x j) hj.symm k
        simp [hwdef, hvdef, hadef, ← hj, hx, Real.zero_rpow hp0.ne']
      · have : 0 < ρ j ^ p := Real.rpow_pos_of_pos hj _
        simp only [hwdef, hvdef]
        field_simp
    have hyk : ∀ k, |y k| / ((A ^ 2) ^ (1 / p) * R ^ (1 / p)) = (1 / A ^ 2 * W k) ^ (1 / p) := by
      intro k
      rw [abs_of_nonneg (hy0 k), hWa k, ← Real.mul_rpow (by positivity) hR0]
      simp only [hydef]
      rw [← Real.div_rpow (Finset.sum_nonneg (fun j _ => ha0 j k)) (by positivity)]
      congr 1
      field_simp
    have hA2 : 1 / A ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hzr : ∀ k, 1 / A ^ 2 * W k ∈ Icc (0 : ℝ) (T ^ p) := by
      intro k
      refine ⟨mul_nonneg (by positivity) (hWr k).1, ?_⟩
      calc 1 / A ^ 2 * W k ≤ 1 * W k :=
            mul_le_mul_of_nonneg_right hA2 (hWr k).1
        _ = W k := one_mul _
        _ ≤ T ^ p := (hWr k).2
    have hkey : ∀ k, M (|y k| / ((A ^ 2) ^ (1 / p) * R ^ (1 / p))) ≤
        ∑ j, w j * M (v j k ^ (1 / p)) := by
      intro k
      rw [hyk k]
      calc M ((1 / A ^ 2 * W k) ^ (1 / p)) ≤ A * φ (1 / A ^ 2 * W k) := (hAeq _ (hzr k)).1
        _ ≤ A * (1 / A ^ 2 * φ (W k)) := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          exact cvx_scale hφc hφ0 (by positivity) hA2 (hWr k).1
        _ ≤ A * (1 / A ^ 2 * ∑ j, w j * φ (v j k)) := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := hφc.map_sum_le (t := Finset.univ) (w := w) (p := fun j => v j k)
            (fun j _ => hw0 j) hw1 (fun j _ => mem_Ici.mpr (hvr j k).1)
          simpa [smul_eq_mul] using this
        _ ≤ A * (1 / A ^ 2 * ∑ j, w j * (A * M (v j k ^ (1 / p)))) := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hAeq _ (hvr j k)).2 (hw0 j)
        _ = ∑ j, w j * M (v j k ^ (1 / p)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          field_simp
    unfold LS
    calc ∑ k, M (|y k| / ((A ^ 2) ^ (1 / p) * R ^ (1 / p)))
        ≤ ∑ k, ∑ j, w j * M (v j k ^ (1 / p)) := Finset.sum_le_sum (fun k _ => hkey k)
      _ = ∑ j, w j * ∑ k, M (v j k ^ (1 / p)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ ≤ ∑ j, w j := by
          apply Finset.sum_le_sum
          intro j _
          rcases eq_or_lt_of_le (hρ0 j) with hj | hj
          · simp [hwdef, ← hj, Real.zero_rpow hp0.ne']
          · have : ∑ k, M (v j k ^ (1 / p)) ≤ 1 := by
              have := hLS j hj
              unfold LS at this
              rwa [Finset.sum_congr rfl (fun k _ => hv j k hj)]
            exact mul_le_of_le_one_right (hw0 j) this
      _ = 1 := hw1

theorem qconc_of {M : ℝ → ℝ} (hM : IsOrliczFunction M) {ψ : ℝ → ℝ}
    (hψc : ConcaveOn ℝ (Ici 0) ψ) (hψ0 : ψ 0 = 0) (hψn : ∀ u, 0 ≤ u → 0 ≤ ψ u)
    (heq : EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ) : IsQConcave M 2 := by
  have hp0 : (0 : ℝ) < 2 := by norm_num
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨T, hT, hTt⟩ := exists_T hM
  obtain ⟨A, hA, hAeq⟩ := ext_concave hM hr hψc hψ0 hψn heq (T ^ (2 : ℝ))
  have hA0 : 0 < A := by linarith
  refine ⟨A ^ 2, by positivity, fun m n x => ?_⟩
  set t : Fin m → ℝ := fun j => luxemburgNorm M (x j) with htdef
  set Q := ∑ j, t j ^ (2 : ℝ) with hQdef
  have ht0 : ∀ j, 0 ≤ t j := fun j => lux_nonneg M (x j)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (ht0 j) _)
  have hroot : ∀ s, 0 ≤ s → M ((s ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) = M s := by
    intro s hs; rw [one_div, Real.rpow_rpow_inv hs hp0.ne']
  set y : Fin n → ℝ := fun k => (∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) with hydef
  have hy0 : ∀ k, 0 ≤ y k := fun k => Real.rpow_nonneg
    (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  set R := luxemburgNorm M y with hRdef
  have hR0 : 0 ≤ R := lux_nonneg M y
  show Q ^ (1 / 2 : ℝ) ≤ A ^ 2 * R
  rcases eq_or_lt_of_le hQ0 with hQ | hQ
  · rw [← hQ, Real.zero_rpow hr.ne']; positivity
  set Tt := Q ^ (1 / 2 : ℝ) with hTtdef
  have hTt0 : 0 < Tt := Real.rpow_pos_of_pos hQ _
  by_contra hcon
  push Not at hcon
  set a : Fin m → Fin n → ℝ := fun j k => |x j k| ^ (2 : ℝ) with hadef
  set v : Fin m → Fin n → ℝ := fun j k => a j k / t j ^ (2 : ℝ) with hvdef
  set μ : Fin m → ℝ := fun j => t j ^ (2 : ℝ) / Q with hμdef
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => div_nonneg (Real.rpow_nonneg (ht0 j) _) hQ.le
  have hμ1 : ∑ j, μ j = 1 := by
    simp only [hμdef]; rw [← Finset.sum_div, div_self hQ.ne']
  have ha0 : ∀ j k, 0 ≤ a j k := fun j k => Real.rpow_nonneg (abs_nonneg _) _
  have hLS : ∀ j, 0 < t j → LS M (x j) (t j) ≤ 1 := fun j hj => LS_le hM (x j) hj le_rfl
  have hv : ∀ j k, 0 < t j → M (v j k ^ (1 / 2 : ℝ)) = M (|x j k| / t j) := by
    intro j k hj
    simp only [hvdef, hadef]
    rw [← Real.div_rpow (abs_nonneg _) (ht0 j)]
    exact hroot _ (div_nonneg (abs_nonneg _) (ht0 j))
  have hvr : ∀ j k, v j k ∈ Icc (0 : ℝ) (T ^ (2 : ℝ)) := by
    intro j k
    rcases eq_or_lt_of_le (ht0 j) with hj | hj
    · simp only [hvdef, ← hj, Real.zero_rpow hp0.ne', div_zero]
      exact ⟨le_rfl, Real.rpow_nonneg hT.le _⟩
    · refine ⟨div_nonneg (ha0 j k) (Real.rpow_nonneg (ht0 j) _), ?_⟩
      have h1 : M (|x j k| / t j) ≤ 1 := by
        refine le_trans ?_ (hLS j hj)
        exact Finset.single_le_sum (f := fun k => M (|x j k| / t j)) (fun i _ => hM.nonneg _)
          (Finset.mem_univ k)
      have h2 := hTt _ (div_nonneg (abs_nonneg _) (ht0 j)) h1
      simp only [hvdef, hadef]
      rw [← Real.div_rpow (abs_nonneg _) (ht0 j)]
      exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (ht0 j)) h2 hp0.le
  set Z : Fin n → ℝ := fun k => ∑ j, μ j * v j k with hZdef
  have hZr : ∀ k, Z k ∈ Icc (0 : ℝ) (T ^ (2 : ℝ)) := by
    intro k
    refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hμ0 j) (hvr j k).1), ?_⟩
    calc Z k ≤ ∑ j, μ j * T ^ (2 : ℝ) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hvr j k).2 (hμ0 j))
      _ = T ^ (2 : ℝ) := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hZa : ∀ k, Z k = (∑ j, a j k) / Q := by
    intro k
    simp only [hZdef, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rcases eq_or_lt_of_le (ht0 j) with hj | hj
    · have hx : x j k = 0 := lux_zero hM (x j) hj.symm k
      simp [hμdef, hvdef, hadef, ← hj, hx, Real.zero_rpow hp0.ne']
    · have : 0 < t j ^ (2 : ℝ) := Real.rpow_pos_of_pos hj _
      simp only [hμdef, hvdef]
      field_simp
  have hZy : ∀ k, Z k ^ (1 / 2 : ℝ) = |y k| / Tt := by
    intro k
    rw [abs_of_nonneg (hy0 k), hZa k, Real.div_rpow (Finset.sum_nonneg (fun j _ => ha0 j k)) hQ.le]
  -- key chain
  have hchain : 1 ≤ A ^ 2 * ∑ k, M (|y k| / Tt) := by
    have step1 : ∀ j, μ j ≤ μ j * ∑ k, M (v j k ^ (1 / 2 : ℝ)) := by
      intro j
      rcases eq_or_lt_of_le (ht0 j) with hj | hj
      · simp [hμdef, ← hj, Real.zero_rpow hp0.ne']
      · have h1 := LS_ge hM (x j) hj
        have : 1 ≤ ∑ k, M (v j k ^ (1 / 2 : ℝ)) := by
          unfold LS at h1
          rwa [Finset.sum_congr rfl (fun k _ => hv j k hj)]
        exact le_mul_of_one_le_right (hμ0 j) this
    calc (1 : ℝ) = ∑ j, μ j := hμ1.symm
      _ ≤ ∑ j, μ j * ∑ k, M (v j k ^ (1 / 2 : ℝ)) := Finset.sum_le_sum (fun j _ => step1 j)
      _ ≤ ∑ j, μ j * ∑ k, A * ψ (v j k) := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (hμ0 j)
          exact Finset.sum_le_sum (fun k _ => (hAeq _ (hvr j k)).1)
      _ = A * ∑ k, ∑ j, μ j * ψ (v j k) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro j _
          ring
      _ ≤ A * ∑ k, ψ (Z k) := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          apply Finset.sum_le_sum; intro k _
          have := hψc.le_map_sum (t := Finset.univ) (w := μ) (p := fun j => v j k)
            (fun j _ => hμ0 j) hμ1 (fun j _ => mem_Ici.mpr (hvr j k).1)
          simpa [smul_eq_mul] using this
      _ ≤ A * ∑ k, A * M (Z k ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          exact Finset.sum_le_sum (fun k _ => (hAeq _ (hZr k)).2)
      _ = A ^ 2 * ∑ k, M (|y k| / Tt) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [hZy k]; ring
  rcases eq_or_lt_of_le hR0 with hR | hR
  · have hy : ∀ k, y k = 0 := lux_zero hM y hR.symm
    simp [hy, hM.zero] at hchain
    linarith
  · set c := R / Tt
    have hc0 : 0 ≤ c := div_nonneg hR0 hTt0.le
    have hcA : A ^ 2 * c < 1 := by
      simp only [c]; rw [mul_div_assoc', div_lt_one hTt0]; exact hcon
    have hc1 : c ≤ 1 := by
      have : 1 ≤ A ^ 2 := by nlinarith
      nlinarith
    have hsum : ∑ k, M (|y k| / Tt) ≤ c := by
      calc ∑ k, M (|y k| / Tt) = ∑ k, M (c * (|y k| / R)) := by
            apply Finset.sum_congr rfl; intro k _
            congr 1; simp only [c]; field_simp
        _ ≤ ∑ k, c * M (|y k| / R) := Finset.sum_le_sum (fun k _ => M_scale hM hc0 hc1)
        _ = c * LS M y R := by rw [LS, Finset.mul_sum]
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (LS_le hM y hR le_rfl) hc0
        _ = c := mul_one c
    have : A ^ 2 * ∑ k, M (|y k| / Tt) ≤ A ^ 2 * c :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith

/-- Block vectors: `m` disjoint blocks of size `n` with value `t`. -/
noncomputable def blk (m n : ℕ) (t : ℝ) : Fin m → Fin (m * n) → ℝ :=
  fun j k => if (finProdFinEquiv.symm k).1 = j then t else 0

theorem blk_LS {M : ℝ → ℝ} (hM : IsOrliczFunction M) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) (j : Fin m)
    (ρ : ℝ) : LS M (blk m n t j) ρ = n * M (t / ρ) := by
  unfold LS blk
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp [abs_of_nonneg ht]
  · intro b _ hb; simp [hb, hM.zero]
  · simp

theorem blk_y {p : ℝ} (hp : 0 < p) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Fin (m * n)) :
    (∑ j : Fin m, |blk m n t j k| ^ p) ^ (1 / p) = t := by
  unfold blk
  have e : ∀ x : Fin m, |(if (finProdFinEquiv.symm k).1 = x then t else 0)| ^ p =
      if (finProdFinEquiv.symm k).1 = x then |t| ^ p else 0 := by
    intro x; split_ifs <;> simp [Real.zero_rpow hp.ne']
  simp_rw [e]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, abs_of_nonneg ht]
  rw [one_div, Real.rpow_rpow_inv ht hp.ne']

theorem lux_congr {M : ℝ → ℝ} {n : ℕ} (x x' : Fin n → ℝ) (h : ∀ ρ, LS M x ρ = LS M x' ρ) :
    luxemburgNorm M x = luxemburgNorm M x' := by
  unfold luxemburgNorm
  congr 1
  ext ρ
  have := h ρ
  unfold LS at this
  simp only [Set.mem_ofPred_eq, this]

theorem up_bound {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p)
    (hcv : IsPConvex M p) : ∃ K : ℝ, 0 < K ∧ ∀ t, 0 ≤ t → M t ≤ 1 → ∀ l, 0 ≤ l → l ≤ 1 →
      M (l * t) ≤ K * l ^ p * M t := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hcv⟩ := hcv
  set C' := max C 1 with hC'def
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  refine ⟨4 * C' ^ p, by positivity, fun t ht hMt l hl0 hl1 => ?_⟩
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst ht0; simp [hM.zero]
  rcases eq_or_lt_of_le hl0 with hl | hl
  · subst hl; simp [hM.zero, Real.zero_rpow hp0.ne']
  have hMt0 : 0 < M t := hM.pos t ht0
  have hCl : (C' * l) ^ p = C' ^ p * l ^ p := Real.mul_rpow hC'0.le hl0
  by_cases hbig : 1 ≤ C' * l
  · have h1 : 1 ≤ (C' * l) ^ p := Real.one_le_rpow hbig hp0.le
    calc M (l * t) ≤ M t := M_mono hM (mul_nonneg hl0 ht) (by nlinarith)
      _ ≤ (C' * l) ^ p * M t := le_mul_of_one_le_left hMt0.le h1
      _ ≤ 4 * C' ^ p * l ^ p * M t := by
        rw [hCl]
        have : 0 ≤ C' ^ p * l ^ p := by positivity
        nlinarith
  push Not at hbig
  have hCl0 : 0 < C' * l := by positivity
  have hClp : 0 < (C' * l) ^ p := Real.rpow_pos_of_pos hCl0 _
  have hClp1 : (C' * l) ^ p < 1 := Real.rpow_lt_one hCl0.le hbig hp0
  set x := 1 / (C' * l) ^ p with hxdef
  have hx1 : 1 < x := by rw [hxdef, lt_div_iff₀ hClp]; linarith
  set m := ⌊x⌋₊ with hmdef
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1.le)
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x ≤ 2 * m := by
    have := Nat.lt_floor_add_one x
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  set y := 1 / M t with hydef
  have hy1 : 1 ≤ y := by rw [hydef, le_div_iff₀ hMt0]; linarith
  set n := ⌊y⌋₊ with hndef
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy1)
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y ≤ 2 * n := by
    have := Nat.lt_floor_add_one y
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have key := hcv m (m * n) (blk m n t)
  have hxj : ∀ j, luxemburgNorm M (blk m n t j) ≤ 1 := by
    intro j
    apply lux_le _ one_pos
    rw [blk_LS hM m n ht, div_one]
    calc (n : ℝ) * M t ≤ y * M t := mul_le_mul_of_nonneg_right hny hMt0.le
      _ = 1 := by rw [hydef]; field_simp
  have hsum : (∑ j : Fin m, luxemburgNorm M (blk m n t j) ^ p) ^ (1 / p) ≤ (m : ℝ) ^ (1 / p) := by
    apply Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (lux_nonneg _ _) _))
      _ (by positivity)
    calc ∑ j : Fin m, luxemburgNorm M (blk m n t j) ^ p ≤ ∑ j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => Real.rpow_le_one (lux_nonneg _ _) (hxj j) hp0.le)
      _ = m := by simp
  set ρ1 := C' * (m : ℝ) ^ (1 / p) with hρ1def
  have hρ10 : 0 < ρ1 := by positivity
  have hY : luxemburgNorm M (fun k => (∑ j : Fin m, |blk m n t j k| ^ p) ^ (1 / p)) ≤ ρ1 := by
    refine key.trans ?_
    calc C * (∑ j : Fin m, luxemburgNorm M (blk m n t j) ^ p) ^ (1 / p) ≤
        C * (m : ℝ) ^ (1 / p) := mul_le_mul_of_nonneg_left hsum hC.le
      _ ≤ ρ1 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hLSY := LS_le hM _ hρ10 hY
  have hLSY' : (m : ℝ) * n * M (t / ρ1) ≤ 1 := by
    unfold LS at hLSY
    simp only [blk_y hp0 m n ht, abs_of_nonneg ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hLSY
    push_cast at hLSY
    exact hLSY
  have hlρ : l * ρ1 ≤ 1 := by
    have h1 : (m : ℝ) ^ (1 / p) ≤ x ^ (1 / p) := Real.rpow_le_rpow hm0.le hmx (by positivity)
    have h2 : x ^ (1 / p) = 1 / (C' * l) := by
      rw [hxdef, Real.div_rpow zero_le_one hClp.le, Real.one_rpow, one_div (p), Real.rpow_rpow_inv
        hCl0.le hp0.ne']
    rw [h2] at h1
    calc l * ρ1 = l * C' * (m : ℝ) ^ (1 / p) := by rw [hρ1def]; ring
      _ ≤ l * C' * (1 / (C' * l)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp
  have hlt : l * t ≤ t / ρ1 := by
    rw [le_div_iff₀ hρ10]
    have := mul_le_mul_of_nonneg_right hlρ ht
    linarith
  have hM1 : M (l * t) ≤ 1 / ((m : ℝ) * n) := by
    rw [le_div_iff₀ (by positivity)]
    have := M_mono hM (mul_nonneg hl0 ht) hlt
    have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ m * n)
    linarith
  calc M (l * t) ≤ 1 / ((m : ℝ) * n) := hM1
    _ = (1 / (m : ℝ)) * (1 / (n : ℝ)) := by rw [div_mul_div_comm, one_mul]
    _ ≤ (2 * (C' * l) ^ p) * (2 * M t) := by
      have hxe : x * (C' * l) ^ p = 1 := by rw [hxdef]; field_simp
      have hye : y * M t = 1 := by rw [hydef]; field_simp
      have h1 : 1 / (m : ℝ) ≤ 2 * (C' * l) ^ p := by
        rw [div_le_iff₀ hm0]; nlinarith
      have h2 : 1 / (n : ℝ) ≤ 2 * M t := by
        rw [div_le_iff₀ hn0]; nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 * C' ^ p * l ^ p * M t := by rw [hCl]; ring

theorem low_bound {M : ℝ → ℝ} (hM : IsOrliczFunction M) (hcc : IsQConcave M 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ t, 0 ≤ t → M t ≤ 1 → ∀ l, 0 ≤ l → l ≤ 1 →
      c * l ^ 2 * M t ≤ M (l * t) := by
  obtain ⟨D, hD, hcc⟩ := hcc
  set D' := max D 1 with hD'def
  have hD'1 : 1 ≤ D' := le_max_right _ _
  have hD'0 : 0 < D' := by linarith
  refine ⟨1 / (4 * D' ^ 2), by positivity, ?_, fun t ht hMt l hl0 hl1 => ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst ht0; simp [hM.zero]
  rcases eq_or_lt_of_le hl0 with hl | hl
  · subst hl; simp [hM.zero]
  have hMt0 : 0 < M t := hM.pos t ht0
  set X := (D' / l) ^ 2 with hXdef
  have hX1 : 1 ≤ X := by
    rw [hXdef]; have : 1 ≤ D' / l := by rw [le_div_iff₀ hl]; linarith
    nlinarith
  set m := ⌈X⌉₊ with hmdef
  have hmX : X ≤ m := Nat.le_ceil X
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hXm : (m : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    linarith
  set lm := D' / Real.sqrt m with hlmdef
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hlm0 : 0 < lm := div_pos hD'0 hsq
  have hlm2 : lm ^ 2 = D' ^ 2 / m := by
    rw [hlmdef, div_pow, Real.sq_sqrt hm0.le]
  have hlml : lm ≤ l := by
    have h1 : D' / l ≤ Real.sqrt m := by
      rw [show D' / l = Real.sqrt X by rw [hXdef, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hmX
    rw [hlmdef, div_le_iff₀ hsq]
    rw [div_le_iff₀ hl] at h1
    linarith
  set s := lm * t with hsdef
  have hs0 : 0 < s := mul_pos hlm0 ht0
  have hMs0 : 0 < M s := hM.pos s hs0
  have hst : M s ≤ M (l * t) := M_mono hM hs0.le (mul_le_mul_of_nonneg_right hlml ht)
  have hclaim : M t ≤ 2 * m * M s := by
    by_cases hbig : 1 < m * M s
    · nlinarith
    push Not at hbig
    set y := 1 / (m * M s) with hydef
    have hy1 : 1 ≤ y := by rw [hydef, le_div_iff₀ (by positivity)]; linarith
    set n := ⌊y⌋₊ with hndef
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy1)
    have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hyn : y ≤ 2 * n := by
      have := Nat.lt_floor_add_one y
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmN : 1 ≤ m := by exact_mod_cast hm1
    have key := hcc m (m * n) (blk m n s)
    have hp2 : (0 : ℝ) < 2 := by norm_num
    have hY : luxemburgNorm M (fun k => (∑ j : Fin m, |blk m n s j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
        ≤ 1 := by
      apply lux_le _ one_pos
      unfold LS
      simp only [blk_y hp2 m n hs0.le, abs_of_nonneg hs0.le, div_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      calc (m : ℝ) * n * M s ≤ m * y * M s := by
            have := mul_le_mul_of_nonneg_left hny hm0.le
            nlinarith
        _ = 1 := by rw [hydef]; field_simp
    set j0 : Fin m := ⟨0, by omega⟩
    set L := luxemburgNorm M (blk m n s j0) with hLdef
    have hL0 : 0 ≤ L := lux_nonneg _ _
    have hLj : ∀ j, luxemburgNorm M (blk m n s j) = L := by
      intro j
      apply lux_congr
      intro ρ
      rw [blk_LS hM m n hs0.le, blk_LS hM m n hs0.le]
    have hsumL : ∑ j : Fin m, luxemburgNorm M (blk m n s j) ^ (2 : ℝ) = m * L ^ 2 := by
      simp only [hLj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_cast
    rw [hsumL] at key
    have hkey2 : (m * L ^ 2) ^ (1 / 2 : ℝ) ≤ D' := by
      refine key.trans ?_
      calc D * _ ≤ D * 1 := mul_le_mul_of_nonneg_left hY hD.le
        _ ≤ D' := by rw [mul_one]; exact le_max_left _ _
    rw [← Real.sqrt_eq_rpow] at hkey2
    have hmL : m * L ^ 2 ≤ D' ^ 2 := by
      have := Real.sqrt_le_sqrt (le_of_eq (rfl : m * L ^ 2 = m * L ^ 2))
      rw [Real.sqrt_le_left] at hkey2
      · exact hkey2
      · exact hD'0.le
    have hLlm : L ≤ lm := by
      have : L ^ 2 ≤ lm ^ 2 := by
        rw [hlm2, le_div_iff₀ hm0]; linarith
      exact (pow_le_pow_iff_left₀ hL0 hlm0.le two_ne_zero).mp this
    have hLS := LS_le hM (blk m n s j0) hlm0 (hLdef ▸ hLlm)
    rw [blk_LS hM m n hs0.le, hsdef, mul_div_cancel_left₀ _ hlm0.ne'] at hLS
    have hye : y * (m * M s) = 1 := by rw [hydef]; field_simp
    have : M t ≤ 1 / n := by rw [le_div_iff₀ hn0]; linarith
    calc M t ≤ 1 / n := this
      _ ≤ 2 / y := by
        rw [div_le_div_iff₀ hn0 (by linarith)]; linarith
      _ = 2 * m * M s := by
        rw [hydef]; field_simp
  calc 1 / (4 * D' ^ 2) * l ^ 2 * M t ≤ 1 / (4 * D' ^ 2) * l ^ 2 * (2 * m * M s) := by
        apply mul_le_mul_of_nonneg_left hclaim (by positivity)
    _ ≤ M s := by
        have hm2 : (m : ℝ) * l ^ 2 ≤ 2 * D' ^ 2 := by
          have : X * l ^ 2 = D' ^ 2 := by rw [hXdef]; field_simp
          nlinarith
        rw [show 1 / (4 * D' ^ 2) * l ^ 2 * (2 * m * M s) = (m * l ^ 2) * M s / (2 * D' ^ 2) by
          field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ M (l * t) := hst

theorem exists_t1 {M : ℝ → ℝ} (hM : IsOrliczFunction M) : ∃ t1 : ℝ, 0 < t1 ∧ M t1 ≤ 1 := by
  have h1 : 0 ≤ M 1 := hM.nonneg 1
  refine ⟨1 / (M 1 + 1), by positivity, ?_⟩
  have hl1 : 1 / (M 1 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have := M_scale hM (s := 1) (by positivity : (0:ℝ) ≤ 1 / (M 1 + 1)) hl1
  rw [mul_one] at this
  refine this.trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith

theorem phi_exists {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p)
    {K : ℝ} (hK : 0 < K) (hup : ∀ t, 0 ≤ t → M t ≤ 1 → ∀ l, 0 ≤ l → l ≤ 1 →
      M (l * t) ≤ K * l ^ p * M t)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ t, 0 ≤ t → M t ≤ 1 → ∀ l, 0 ≤ l → l ≤ 1 →
      c * l ^ 2 * M t ≤ M (l * t)) :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ φ u) ∧
      EquivNearZero (fun u => M (u ^ (1 / p))) φ := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1 / p := by positivity
  obtain ⟨t1, ht1, hMt1⟩ := exists_t1 hM
  set u0 := t1 ^ p with hu0def
  have hu0 : 0 < u0 := Real.rpow_pos_of_pos ht1 _
  set F : ℝ → ℝ := fun u => M (u ^ (1 / p)) with hFdef
  have hF0 : ∀ u, 0 ≤ F u := fun u => hM.nonneg _
  have hMle : ∀ u, 0 ≤ u → u ≤ u0 → M (u ^ (1 / p)) ≤ 1 := by
    intro u hu hu'
    refine le_trans (M_mono hM (Real.rpow_nonneg hu _) ?_) hMt1
    calc u ^ (1 / p) ≤ u0 ^ (1 / p) := Real.rpow_le_rpow hu hu' hr.le
      _ = t1 := by rw [hu0def, one_div, Real.rpow_rpow_inv ht1.le hp0.ne']
  have hupF : ∀ s u, 0 ≤ s → s ≤ u → u ≤ u0 → 0 < u → F s ≤ K * (s / u) * F u := by
    intro s u hs hsu hu hu0'
    have hl0 : 0 ≤ (s / u) ^ (1 / p) := Real.rpow_nonneg (div_nonneg hs hu0'.le) _
    have hl1 : (s / u) ^ (1 / p) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hs hu0'.le) ((div_le_one hu0').mpr hsu) hr.le
    have h := hup _ (Real.rpow_nonneg hu0'.le _) (hMle u hu0'.le hu) _ hl0 hl1
    have e1 : (s / u) ^ (1 / p) * u ^ (1 / p) = s ^ (1 / p) := by
      rw [← Real.mul_rpow (div_nonneg hs hu0'.le) hu0'.le, div_mul_cancel₀ _ hu0'.ne']
    have e2 : ((s / u) ^ (1 / p)) ^ p = s / u := by
      rw [one_div, Real.rpow_inv_rpow (div_nonneg hs hu0'.le) hp0.ne']
    rw [e1, e2] at h
    exact h
  have hdbl : ∀ u, 0 < u → u ≤ u0 → c / 4 * F u ≤ F (u / 2) := by
    intro u hu hu'
    have h := hlow _ (Real.rpow_nonneg hu.le _) (hMle u hu.le hu') (1 / 2) (by norm_num)
      (by norm_num)
    have e : 1 / 2 * u ^ (1 / p) ≤ (u / 2) ^ (1 / p) := by
      rw [Real.div_rpow hu.le (by norm_num : (0:ℝ) ≤ 2)]
      rw [div_eq_mul_inv (u ^ (1 / p)), mul_comm (1 / 2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.le _)
      rw [← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
      have : (2 : ℝ)⁻¹ ^ (1 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (1 / p) := by
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        rw [div_le_one hp0]; exact hp
      simpa using this
    have := M_mono hM (by positivity) e
    simp only [hFdef]
    nlinarith
  set B := K * F u0 / u0 with hBdef
  have hkB : ∀ s : Ioc (0 : ℝ) u0, F s / s ≤ B := by
    intro s
    have h := hupF s u0 s.2.1.le s.2.2 le_rfl hu0
    rw [div_le_iff₀ s.2.1, hBdef]
    calc F s ≤ K * (s / u0) * F u0 := h
      _ = K * F u0 / u0 * s := by ring
  set φ : ℝ → ℝ := fun u => ⨆ s : Ioc (0 : ℝ) u0, F s / s * max (u - s) 0 with hφdef
  have hne : Nonempty (Ioc (0 : ℝ) u0) := ⟨⟨u0, hu0, le_rfl⟩⟩
  have hterm0 : ∀ (s : Ioc (0 : ℝ) u0) (u : ℝ), 0 ≤ F s / s * max (u - s) 0 :=
    fun s u => mul_nonneg (div_nonneg (hF0 _) s.2.1.le) (le_max_right _ _)
  have hbdd : ∀ u : ℝ, BddAbove (range fun s : Ioc (0 : ℝ) u0 => F s / s * max (u - s) 0) := by
    intro u
    refine ⟨B * max u 0, ?_⟩
    rintro _ ⟨s, rfl⟩
    apply mul_le_mul (hkB s) _ (le_max_right _ _) (le_trans (div_nonneg (hF0 _) s.2.1.le) (hkB s))
    apply max_le_max _ le_rfl
    linarith [s.2.1]
  have hφle : ∀ (u : ℝ) (s : Ioc (0 : ℝ) u0), F s / s * max (u - s) 0 ≤ φ u :=
    fun u s => le_ciSup (hbdd u) s
  refine ⟨φ, ⟨convex_Ici 0, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    apply ciSup_le
    intro s
    simp only [smul_eq_mul]
    have hk : 0 ≤ F s / s := div_nonneg (hF0 _) s.2.1.le
    calc F s / s * max (a * x + b * y - s) 0
        ≤ F s / s * (a * max (x - s) 0 + b * max (y - s) 0) := by
          apply mul_le_mul_of_nonneg_left _ hk
          apply max_le
          · have : a * x + b * y - s = a * (x - s) + b * (y - s) := by
              linear_combination (s : ℝ) * hab
            rw [this]
            exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
          · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
      _ = a * (F s / s * max (x - s) 0) + b * (F s / s * max (y - s) 0) := by ring
      _ ≤ a * φ x + b * φ y := add_le_add (mul_le_mul_of_nonneg_left (hφle x s) ha)
          (mul_le_mul_of_nonneg_left (hφle y s) hb)
  · simp only [hφdef]
    have : ∀ s : Ioc (0 : ℝ) u0, F s / s * max ((0 : ℝ) - (s : ℝ)) 0 = 0 := by
      intro s
      rw [max_eq_right (by linarith [s.2.1]), mul_zero]
    simp only [this, ciSup_const]
  · intro u _
    exact le_trans (hterm0 ⟨u0, hu0, le_rfl⟩ u) (hφle u _)
  · refine ⟨max (max K (4 / c)) 1, u0, le_max_right _ _, hu0, fun u hu => ?_⟩
    have hA0 : 0 < max (max K (4 / c)) 1 := by positivity
    have hφu_up : φ u ≤ K * F u := by
      apply ciSup_le
      intro s
      by_cases hsu : (s : ℝ) < u
      · have hu0' : 0 < u := lt_trans s.2.1 hsu
        have h := hupF s u s.2.1.le hsu.le hu.2 hu0'
        rw [max_eq_left (by linarith)]
        have hk : F s / s ≤ K * F u / u := by
          rw [div_le_iff₀ s.2.1]
          calc F s ≤ K * (s / u) * F u := h
            _ = K * F u / u * s := by ring
        calc F s / s * (u - s) ≤ K * F u / u * (u - s) :=
              mul_le_mul_of_nonneg_right hk (by linarith)
          _ ≤ K * F u / u * u := by
              apply mul_le_mul_of_nonneg_left (by linarith [s.2.1])
              exact div_nonneg (mul_nonneg hK.le (hF0 _)) hu0'.le
          _ = K * F u := by field_simp
      · push Not at hsu
        rw [max_eq_right (by linarith), mul_zero]
        exact mul_nonneg hK.le (hF0 _)
    have hφu_low : c / 4 * F u ≤ φ u := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · subst h0
        have : F 0 = 0 := by
          simp only [hFdef]; rw [Real.zero_rpow hr.ne', hM.zero]
        rw [this, mul_zero]
        exact le_trans (hterm0 ⟨u0, hu0, le_rfl⟩ 0) (hφle 0 _)
      · have hs : (⟨u / 2, by positivity, by linarith [hu.2]⟩ : Ioc (0 : ℝ) u0) =
            (⟨u / 2, by positivity, by linarith [hu.2]⟩ : Ioc (0 : ℝ) u0) := rfl
        have h1 := hφle u ⟨u / 2, by positivity, by linarith [hu.2]⟩
        simp only at h1
        rw [max_eq_left (by linarith)] at h1
        have e : F (u / 2) / (u / 2) * (u - u / 2) = F (u / 2) := by field_simp; ring
        rw [e] at h1
        exact (hdbl u h0 hu.2).trans h1
    constructor
    · show (max (max K (4 / c)) 1)⁻¹ * φ u ≤ F u
      rw [inv_mul_le_iff₀ hA0]
      exact hφu_up.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _))
        (hF0 _))
    · show F u ≤ max (max K (4 / c)) 1 * φ u
      have : F u ≤ 4 / c * φ u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _))
        (le_trans (mul_nonneg (by positivity) (hF0 u)) hφu_low))

theorem psi_exists {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hlow : ∀ t, 0 ≤ t → M t ≤ 1 → ∀ l, 0 ≤ l → l ≤ 1 →
      c * l ^ 2 * M t ≤ M (l * t)) :
    ∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧
      EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ := by
  have hp0 : (0 : ℝ) < 2 := by norm_num
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨t1, ht1, hMt1⟩ := exists_t1 hM
  set u0 := t1 ^ (2 : ℝ) with hu0def
  have hu0 : 0 < u0 := Real.rpow_pos_of_pos ht1 _
  set G : ℝ → ℝ := fun u => M (u ^ (1 / 2 : ℝ)) with hGdef
  have hG0 : ∀ u, 0 ≤ G u := fun u => hM.nonneg _
  have hMle : ∀ u, 0 ≤ u → u ≤ u0 → M (u ^ (1 / 2 : ℝ)) ≤ 1 := by
    intro u hu hu'
    refine le_trans (M_mono hM (Real.rpow_nonneg hu _) ?_) hMt1
    calc u ^ (1 / 2 : ℝ) ≤ u0 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu hu' hr.le
      _ = t1 := by rw [hu0def, one_div, Real.rpow_rpow_inv ht1.le hp0.ne']
  have hlowG : ∀ s u, 0 ≤ s → s ≤ u → u ≤ u0 → 0 < u → c * (s / u) * G u ≤ G s := by
    intro s u hs hsu hu hu0'
    have hl0 : 0 ≤ (s / u) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg hs hu0'.le) _
    have hl1 : (s / u) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hs hu0'.le) ((div_le_one hu0').mpr hsu) hr.le
    have h := hlow _ (Real.rpow_nonneg hu0'.le _) (hMle u hu0'.le hu) _ hl0 hl1
    have e1 : (s / u) ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (div_nonneg hs hu0'.le) hu0'.le, div_mul_cancel₀ _ hu0'.ne']
    have e2 : ((s / u) ^ (1 / 2 : ℝ)) ^ 2 = s / u := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (div_nonneg hs hu0'.le)]
    rw [e1, e2] at h
    exact h
  have hGmono : ∀ a b, 0 ≤ a → a ≤ b → G a ≤ G b := fun a b ha hab => Fr_mono hM hr ha hab
  set ψ : ℝ → ℝ := fun u => ⨅ s : Ioc (0 : ℝ) u0, (G s + G s / s * u) with hψdef
  have hne : Nonempty (Ioc (0 : ℝ) u0) := ⟨⟨u0, hu0, le_rfl⟩⟩
  have hterm0 : ∀ (s : Ioc (0 : ℝ) u0) (u : ℝ), 0 ≤ u → 0 ≤ G s + G s / s * u :=
    fun s u hu => add_nonneg (hG0 _) (mul_nonneg (div_nonneg (hG0 _) s.2.1.le) hu)
  have hbdd : ∀ u : ℝ, 0 ≤ u → BddBelow (range fun s : Ioc (0 : ℝ) u0 => G s + G s / s * u) := by
    intro u hu
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hterm0 s u hu
  have hψle : ∀ (u : ℝ), 0 ≤ u → ∀ s : Ioc (0 : ℝ) u0, ψ u ≤ G s + G s / s * u :=
    fun u hu s => ciInf_le (hbdd u hu) s
  have hψ0 : ∀ u : ℝ, 0 ≤ u → 0 ≤ ψ u := fun u hu => le_ciInf (fun s => hterm0 s u hu)
  have hψz : ψ 0 = 0 := by
    apply le_antisymm _ (hψ0 0 le_rfl)
    by_contra hpos
    push Not at hpos
    have hcont : ContinuousAt G 0 :=
      (M_cont hM).continuousAt.comp (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr hr.le))
    have hG00 : G 0 = 0 := by
      simp only [hGdef]; rw [Real.zero_rpow hr.ne', hM.zero]
    have ht : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hG00] at this
    have hev1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), G s < ψ 0 :=
      (tendsto_order.1 ht).2 _ hpos
    have hev2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), s ∈ Ioo 0 u0 :=
      Ioo_mem_nhdsGT hu0
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    have := hψle 0 le_rfl ⟨s, hs2.1, hs2.2.le⟩
    simp only [mul_zero, add_zero] at this
    linarith
  refine ⟨ψ, ⟨convex_Ici 0, ?_⟩, hψz, hψ0, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    apply le_ciInf
    intro s
    simp only [smul_eq_mul]
    calc a * ψ x + b * ψ y ≤ a * (G s + G s / s * x) + b * (G s + G s / s * y) :=
          add_le_add (mul_le_mul_of_nonneg_left (hψle x hx' s) ha)
            (mul_le_mul_of_nonneg_left (hψle y hy' s) hb)
      _ = G s + G s / s * (a * x + b * y) := by linear_combination (G s) * hab
  · refine ⟨max 2 (1 / c), u0, le_max_of_le_left (by norm_num), hu0, fun u hu => ?_⟩
    have hA0 : 0 < max 2 (1 / c) := by positivity
    have hup : ψ u ≤ 2 * G u := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · subst h0; rw [hψz]; exact mul_nonneg (by norm_num) (hG0 _)
      · have := hψle u hu.1 ⟨u, h0, hu.2⟩
        simp only at this
        rw [div_mul_cancel₀ _ h0.ne'] at this
        linarith
    have hlo : c * G u ≤ ψ u := by
      apply le_ciInf
      intro s
      by_cases hsu : (s : ℝ) ≤ u
      · have hu0' : 0 < u := lt_of_lt_of_le s.2.1 hsu
        have h := hlowG s u s.2.1.le hsu hu.2 hu0'
        have : c * G u ≤ G s / s * u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ s.2.1]
          have : c * (s / u) * G u * u = c * G u * s := by field_simp
          nlinarith
        linarith [hG0 s]
      · push Not at hsu
        have h1 : G u ≤ G s := hGmono u s hu.1 hsu.le
        have h2 : c * G u ≤ G u := mul_le_of_le_one_left (hG0 u) hc1
        have h3 : 0 ≤ G s / s * u := mul_nonneg (div_nonneg (hG0 _) s.2.1.le) hu.1
        linarith
    constructor
    · show (max 2 (1 / c))⁻¹ * ψ u ≤ G u
      rw [inv_mul_le_iff₀ hA0]
      exact hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hG0 _))
    · show G u ≤ max 2 (1 / c) * ψ u
      have : G u ≤ 1 / c * ψ u := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]; linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hψ0 u hu.1))

end OMA.X183w1C

theorem OMA.solution : type_of% @OMA.S_mo_285706.main := by
  intro M p hM hp
  constructor
  · rintro ⟨hcv, hcc⟩
    obtain ⟨K, hK, hup⟩ := OMA.X183w1C.up_bound hM hp hcv
    obtain ⟨c, hc, hc1, hlow⟩ := OMA.X183w1C.low_bound hM hcc
    exact ⟨OMA.X183w1C.phi_exists hM hp hK hup hc hlow, OMA.X183w1C.psi_exists hM hc hc1 hlow⟩
  · rintro ⟨⟨φ, hφc, hφ0, -, hφe⟩, ⟨ψ, hψc, hψ0, hψn, hψe⟩⟩
    exact ⟨OMA.X183w1C.pconv_of hM hp hφc hφ0 hφe, OMA.X183w1C.qconc_of hM hψc hψ0 hψn hψe⟩

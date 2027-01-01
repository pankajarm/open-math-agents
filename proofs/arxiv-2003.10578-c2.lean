import OMAStatements.S_arxiv_2003_10578_c2
import Mathlib

namespace OMAProof.S_arxiv_2003_10578_c2

open OMA.S_arxiv_2003_10578_c2

open MeasureTheory Set Real

/-- iterated integral -/
noncomputable def II (h : ℝ → ℝ) (u t : ℝ) : ℝ := ∫ s in u..t, ∫ r in u..s, h r

lemma ii_sub {h : ℝ → ℝ} {u t x y : ℝ} (hc : ContinuousOn h (Icc u t)) (hx : x ∈ Icc u t)
    (hy : y ∈ Icc u t) : IntervalIntegrable h volume x y :=
  (hc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable

lemma prim_int {h : ℝ → ℝ} {u t x y : ℝ} (hc : ContinuousOn h (Icc u t)) (hut : u ≤ t)
    (hx : x ∈ Icc u t) (hy : y ∈ Icc u t) :
    IntervalIntegrable (fun s => ∫ r in u..s, h r) volume x y := by
  have h1 : ContinuousOn (fun s => ∫ r in u..s, h r) (Icc u t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h) (a := u) (b := t)
      (by rw [uIcc_of_le hut]; exact hc.integrableOn_Icc)
    rwa [uIcc_of_le hut] at this
  exact ii_sub h1 hx hy

lemma II_mono {h1 h2 : ℝ → ℝ} {u t : ℝ} (hut : u ≤ t) (c1 : ContinuousOn h1 (Icc u t))
    (c2 : ContinuousOn h2 (Icc u t)) (h : ∀ r ∈ Icc u t, h1 r ≤ h2 r) : II h1 u t ≤ II h2 u t := by
  have hu : u ∈ Icc u t := ⟨le_rfl, hut⟩
  have ht : t ∈ Icc u t := ⟨hut, le_rfl⟩
  refine intervalIntegral.integral_mono_on hut (prim_int c1 hut hu ht) (prim_int c2 hut hu ht) ?_
  intro s hs
  exact intervalIntegral.integral_mono_on hs.1 (ii_sub c1 hu hs) (ii_sub c2 hu hs)
    fun r hr => h r ⟨hr.1, hr.2.trans hs.2⟩

lemma II_shrink {h : ℝ → ℝ} {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t) (hc : ContinuousOn h (Icc u t))
    (h0 : ∀ r ∈ Icc u t, 0 ≤ h r) : II h v t ≤ II h u t := by
  have hut := huv.trans hvt
  have hu : u ∈ Icc u t := ⟨le_rfl, hut⟩
  have ht : t ∈ Icc u t := ⟨hut, le_rfl⟩
  have hv : v ∈ Icc u t := ⟨huv, hvt⟩
  have hc' : ContinuousOn h (Icc v t) := hc.mono (Icc_subset_Icc_left huv)
  unfold II
  rw [← intervalIntegral.integral_add_adjacent_intervals (prim_int hc hut hu hv)
    (prim_int hc hut hv ht)]
  have e1 : 0 ≤ ∫ s in u..v, ∫ r in u..s, h r :=
    intervalIntegral.integral_nonneg huv fun s hs =>
      intervalIntegral.integral_nonneg hs.1 fun r hr => h0 r ⟨hr.1, hr.2.trans (hs.2.trans hvt)⟩
  have e2 : (∫ s in v..t, ∫ r in v..s, h r) ≤ ∫ s in v..t, ∫ r in u..s, h r := by
    refine intervalIntegral.integral_mono_on hvt
      (prim_int hc' hvt ⟨le_rfl, hvt⟩ ⟨hvt, le_rfl⟩) (prim_int hc hut hv ht) ?_
    intro s hs
    have hs' : s ∈ Icc u t := ⟨huv.trans hs.1, hs.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub hc hu hv) (ii_sub hc hv hs')]
    have : 0 ≤ ∫ r in u..v, h r :=
      intervalIntegral.integral_nonneg huv fun r hr => h0 r ⟨hr.1, hr.2.trans hvt⟩
    linarith
  linarith

lemma II_const (m u t : ℝ) : II (fun _ => m) u t = m * (t - u) ^ 2 / 2 := by
  unfold II
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma rpow_window (a : ℝ) {S t : ℝ} (hS : 0 < S) (h1 : S ≤ t) (h2 : t ≤ 2 * S) :
    min 1 ((2 : ℝ) ^ a) * S ^ a ≤ t ^ a := by
  have ht : 0 < t := hS.trans_le h1
  rcases le_total 0 a with ha | ha
  · calc min 1 ((2 : ℝ) ^ a) * S ^ a ≤ 1 * S ^ a := by gcongr; exact min_le_left _ _
      _ ≤ t ^ a := by rw [one_mul]; exact rpow_le_rpow hS.le h1 ha
  · calc min 1 ((2 : ℝ) ^ a) * S ^ a ≤ 2 ^ a * S ^ a := by gcongr; exact min_le_right _ _
      _ = (2 * S) ^ a := by rw [mul_rpow (by norm_num) hS.le]
      _ ≤ t ^ a := rpow_le_rpow_of_nonpos ht h2 ha

lemma h_cont {b p T₀ T : ℝ} {F : ℝ → ℝ} (hp : 0 < p) (h0 : 0 < T₀) (hF : ContinuousOn F (Ico T₀ T))
    {t : ℝ} (ht : t < T) : ContinuousOn (fun r => r ^ (-b) * F r ^ p) (Icc T₀ t) := by
  have hF' : ContinuousOn F (Icc T₀ t) := hF.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht⟩
  refine ContinuousOn.mul ?_ (hF'.rpow_const fun x _ => Or.inr hp.le)
  exact continuousOn_id.rpow_const fun x hx => Or.inl (h0.trans_le hx.1).ne'

lemma F_nonneg {p a b c A B E T₀ T : ℝ} {F : ℝ → ℝ} (hA : 0 < A) (hE : 0 < E) (h0 : 0 < T₀)
    (h : KatoInequalities p a b c A B E T₀ T F) {t : ℝ} (ht : t ∈ Ico T₀ T) : 0 ≤ F t := by
  refine le_trans ?_ (h.2.1 t ht)
  have : 0 < t := h0.trans_le ht.1
  have : 0 ≤ log (1 + t) := log_nonneg (by linarith)
  positivity

lemma iterate {p a b c A B E T₀ T S cb th M : ℝ} {F : ℝ → ℝ} (hp : 1 < p) (hA : 0 < A)
    (hE : 0 < E) (h0 : 0 < T₀) (hTS : T₀ ≤ S) (h2S : 2 * S < T)
    (hF : KatoInequalities p a b c A B E T₀ T F) (hth1 : 1 < th) (hthp : th ^ (p - 1) = 4)
    (hMp : 0 < M) (hB : 0 < B) (hcb0 : 0 < cb) (hcb : cb = min 1 ((2 : ℝ) ^ (-b)))
    (hmain : th ≤ B * (cb * S ^ (-b)) * S ^ 2 / 8 * M ^ (p - 1))
    (hbase : ∀ t, S ≤ t → t ≤ 2 * S → M ≤ F t) : False := by
  have hSp : 0 < S := h0.trans_le hTS
  have hmem : ∀ t, S ≤ t → t ≤ 2 * S → t ∈ Ico T₀ T := fun t h1 h2 =>
    ⟨hTS.trans h1, h2.trans_lt h2S⟩
  have iter : ∀ j : ℕ, ∀ t, S * (2 - (1 / 2) ^ j) ≤ t → t ≤ 2 * S → M * th ^ j ≤ F t := by
    intro j
    induction j with
    | zero =>
      intro t h1 h2
      norm_num at h1
      rw [pow_zero, mul_one]; exact hbase t h1 h2
    | succ j ih =>
      intro t h1 h2
      set ρ := S * (2 - (1 / 2) ^ j) with hρ
      have hj : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hj0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
      have hρS : S ≤ ρ := by rw [hρ]; nlinarith
      have hd : S * (1 / 2) ^ j / 2 ≤ t - ρ := by
        rw [pow_succ] at h1; rw [hρ]; linarith
      have hρt : ρ ≤ t := by nlinarith [mul_pos hSp hj0]
      have ht := hmem t (hρS.trans hρt) h2
      refine le_trans ?_ (hF.2.2 t ht)
      have hcont := h_cont (b := b) (p := p) (by linarith) h0 hF.1 ht.2
      have hnn : ∀ r ∈ Icc T₀ t, 0 ≤ r ^ (-b) * F r ^ p := fun r hr => by
        have : 0 ≤ F r := F_nonneg hA hE h0 hF ⟨hr.1, hr.2.trans_lt ht.2⟩
        have : 0 < r := h0.trans_le hr.1
        positivity
      have hTρ : T₀ ≤ ρ := hTS.trans hρS
      have s1 := II_shrink hTρ hρt hcont hnn
      have s2 : II (fun _ => cb * S ^ (-b) * (M * th ^ j) ^ p) ρ t ≤
          II (fun r => r ^ (-b) * F r ^ p) ρ t := by
        refine II_mono hρt continuousOn_const (hcont.mono (Icc_subset_Icc_left hTρ)) ?_
        intro r hr
        have h3 := ih r hr.1 (hr.2.trans h2)
        have h4 := rpow_window (-b) hSp (hρS.trans hr.1) (hr.2.trans h2)
        rw [← hcb] at h4
        have h5 : (M * th ^ j) ^ p ≤ F r ^ p := rpow_le_rpow (by positivity) h3 (by linarith)
        have : 0 < r := h0.trans_le (hTρ.trans hr.1)
        gcongr
      rw [II_const] at s2
      change _ ≤ B * II (fun r => r ^ (-b) * F r ^ p) T₀ t
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (s2.trans s1) hB.le)
      have s3 : (S * (1 / 2) ^ j / 2) ^ 2 ≤ (t - ρ) ^ 2 := by gcongr
      have s4 : (M * th ^ j) ^ p = M * th ^ j * (M ^ (p - 1) * 4 ^ j) := by
        have e1 : (M * th ^ j) ^ p = (M * th ^ j) ^ (1 + (p - 1)) := by congr 1; ring
        rw [e1, rpow_add (by positivity), rpow_one, mul_rpow hMp.le (by positivity)]
        congr 2
        rw [← rpow_natCast, ← rpow_mul (by positivity), mul_comm, rpow_mul (by positivity), hthp,
          rpow_natCast]
      have s5 : ((1 : ℝ) / 2) ^ j * (1 / 2) ^ j * 4 ^ j = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc M * th ^ (j + 1) = M * th ^ j * th := by ring
        _ ≤ M * th ^ j * (B * (cb * S ^ (-b)) * S ^ 2 / 8 * M ^ (p - 1)) := by gcongr
        _ = B * (cb * S ^ (-b) * (M * th ^ j * (M ^ (p - 1) * 4 ^ j)) *
            (S * (1 / 2) ^ j / 2) ^ 2 / 2) := by
              have : B * (cb * S ^ (-b) * (M * th ^ j * (M ^ (p - 1) * 4 ^ j)) *
                (S * (1 / 2) ^ j / 2) ^ 2 / 2) = M * th ^ j * (B * (cb * S ^ (-b)) * S ^ 2 / 8 * M ^ (p - 1)) *
                  (((1 : ℝ) / 2) ^ j * (1 / 2) ^ j * 4 ^ j) := by ring
              rw [this, s5, mul_one]
        _ ≤ _ := by rw [s4]; gcongr
  have hun := tendsto_pow_atTop_atTop_of_one_lt hth1
  obtain ⟨j, hj⟩ := (hun.eventually_gt_atTop (F (2 * S) / M)).exists
  have h1 := iter j (2 * S) (by have : (0 : ℝ) < (1 / 2) ^ j := by positivity
                                nlinarith) le_rfl
  rw [div_lt_iff₀ hMp] at hj
  linarith

lemma core {p a b c A B δ : ℝ} (hp : 1 < p) (hg : 0 < (p - 1) * a - b + 2) (hc : 0 ≤ c)
    (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (E T₀ T R : ℝ) (F : ℝ → ℝ), 0 < E → 0 < T₀ → T₀ ≤ R → KatoInequalities p a b c A B E T₀ T F →
      δ ≤ E * R ^ (((p - 1) * a - b + 2) / (p - 1)) * log (1 + R) ^ c → T < C * R := by
  set g := (p - 1) * a - b + 2 with hgdef
  have hp1 : 0 < p - 1 := by linarith
  set ca := min 1 ((2 : ℝ) ^ a) with hca
  set cb := min 1 ((2 : ℝ) ^ (-b)) with hcb
  have hca0 : 0 < ca := by rw [hca]; exact lt_min one_pos (by positivity)
  have hcb0 : 0 < cb := by rw [hcb]; exact lt_min one_pos (by positivity)
  set th := (4 : ℝ) ^ (1 / (p - 1)) with hth
  have hth1 : 1 < th := by rw [hth]; exact one_lt_rpow (by norm_num) (by positivity)
  have hthp : th ^ (p - 1) = 4 := by
    rw [hth, ← rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hp1.ne', rpow_one]
  set k0 := B * cb / 8 * (A * ca * δ) ^ (p - 1) with hk0
  have hk0p : 0 < k0 := by rw [hk0]; positivity
  set K := max 1 ((th / k0) ^ (1 / g)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKg : th ≤ k0 * K ^ g := by
    have h1 : (th / k0) ≤ K ^ g := by
      calc th / k0 = ((th / k0) ^ (1 / g)) ^ g := by
            rw [← rpow_mul (by positivity), one_div, inv_mul_cancel₀ hg.ne', rpow_one]
        _ ≤ K ^ g := rpow_le_rpow (by positivity) (le_max_right _ _) hg.le
    rw [div_le_iff₀ hk0p] at h1; linarith
  refine ⟨4 * K, by positivity, ?_⟩
  intro E T₀ T R F hE h0 h0R hF hδR
  by_contra hT
  push Not at hT
  have hR : 0 < R := h0.trans_le h0R
  set S := K * R with hS
  have hSR : R ≤ S := by rw [hS]; nlinarith
  have hSp : 0 < S := hR.trans_le hSR
  have h2S : 2 * S < T := by nlinarith
  have hmem : ∀ t, S ≤ t → t ≤ 2 * S → t ∈ Ico T₀ T := fun t h1 h2 =>
    ⟨h0R.trans (hSR.trans h1), h2.trans_lt h2S⟩
  have hL : 0 < log (1 + R) := log_pos (by linarith)
  set M := E * A * (ca * S ^ a) * log (1 + R) ^ c with hM
  have hMp : 0 < M := by rw [hM]; positivity
  set κ := B * (cb * S ^ (-b)) * S ^ 2 / 8 with hκ
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hmain : th ≤ κ * M ^ (p - 1) := by
    refine hKg.trans ?_
    have e1 : δ ^ (p - 1) * K ^ g ≤ S ^ g * (E * log (1 + R) ^ c) ^ (p - 1) := by
      have h1 : δ ^ (p - 1) ≤ (E * log (1 + R) ^ c) ^ (p - 1) * R ^ g := by
        calc δ ^ (p - 1) ≤ (E * R ^ (g / (p - 1)) * log (1 + R) ^ c) ^ (p - 1) :=
              rpow_le_rpow hδ.le hδR hp1.le
          _ = ((E * log (1 + R) ^ c) * R ^ (g / (p - 1))) ^ (p - 1) := by ring_nf
          _ = (E * log (1 + R) ^ c) ^ (p - 1) * R ^ g := by
              rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hR.le,
                div_mul_cancel₀ _ hp1.ne']
      rw [hS, mul_rpow (by positivity) hR.le]
      calc δ ^ (p - 1) * K ^ g ≤ ((E * log (1 + R) ^ c) ^ (p - 1) * R ^ g) * K ^ g := by gcongr
        _ = _ := by ring
    have e2 : κ * M ^ (p - 1) =
        B * cb / 8 * (A * ca) ^ (p - 1) * (S ^ g * (E * log (1 + R) ^ c) ^ (p - 1)) := by
      have e3 : M = (A * ca) * (E * log (1 + R) ^ c) * S ^ a := by rw [hM]; ring
      have e4 : S ^ g = S ^ (-b) * S ^ 2 * (S ^ a) ^ (p - 1) := by
        rw [← rpow_natCast S 2, ← rpow_mul hSp.le, ← rpow_add hSp, ← rpow_add hSp, hgdef]
        congr 1; push_cast; ring
      rw [e3, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
        e4, hκ]
      ring
    rw [e2, hk0, mul_rpow (by positivity) hδ.le]
    calc B * cb / 8 * ((A * ca) ^ (p - 1) * δ ^ (p - 1)) * K ^ g
        = B * cb / 8 * (A * ca) ^ (p - 1) * (δ ^ (p - 1) * K ^ g) := by ring
      _ ≤ _ := by gcongr
  refine iterate (B := B) (cb := cb) hp hA hE h0 (h0R.trans hSR) h2S hF hth1 hthp hMp hB hcb0 hcb hmain ?_
  intro t h1 h2
  have ht := hmem t h1 h2
  refine le_trans ?_ (hF.2.1 t ht)
  rw [hM]
  have htp : 0 < t := hSp.trans_le h1
  have h3 := rpow_window a hSp h1 h2
  have h4 : log (1 + R) ^ c ≤ log (1 + t) ^ c :=
    rpow_le_rpow hL.le (log_le_log (by linarith) (by linarith)) hc
  gcongr

lemma small {p a b c A B T₀ : ℝ} (hp : 1 < p) (hg : 0 < (p - 1) * a - b + 2) (hc : 0 ≤ c)
    (hA : 0 < A) (hB : 0 < B) (h0 : 0 < T₀) : ∃ C E₀ : ℝ, 0 < C ∧ 0 < E₀ ∧ E₀ < 1 ∧
    ∀ (E T : ℝ) (F : ℝ → ℝ), 0 < E → E < E₀ → KatoInequalities p a b c A B E T₀ T F →
      T < C * E ^ (-((p - 1) / ((p - 1) * a - b + 2))) *
        log (1 / E) ^ (-(c * (p - 1) / ((p - 1) * a - b + 2))) := by
  set g := (p - 1) * a - b + 2 with hgdef
  have hp1 : 0 < p - 1 := by linarith
  set q := (p - 1) / g with hq
  have hq0 : 0 < q := div_pos hp1 hg
  have hcq : c * (p - 1) / g = c * q := by rw [hq]; ring
  obtain ⟨C, hC, hcore⟩ := core (δ := (q / 2) ^ c) hp hg hc hA hB (by positivity)
  have ev : ∀ᶠ y : ℝ in Filter.atTop, log y ^ (c * q) ≤ y ^ (q / 2) ∧ T₀ ≤ y ^ (q / 2) ∧ exp 1 < y := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (c * q) (show 0 < q / 2 by positivity)).bound one_pos
    have h2 := (tendsto_rpow_atTop (show 0 < q / 2 by positivity)).eventually_ge_atTop T₀
    filter_upwards [h1, h2, Filter.eventually_gt_atTop (exp 1)] with y h1 h2 h3
    refine ⟨?_, h2, h3⟩
    have hy : 1 < y := (one_lt_exp_iff.2 one_pos).trans h3
    have hl : 0 < log y := log_pos hy
    rwa [one_mul, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at h1
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 ev
  have hYp : 1 < max Y 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, 1 / max Y 2, hC, by positivity, by rw [div_lt_one (by positivity)]; exact hYp, ?_⟩
  intro E T F hE hE0 hF
  have hy : max Y 2 < 1 / E := by
    rw [lt_div_iff₀ (by positivity)] at hE0
    rw [lt_div_iff₀ hE]; linarith
  obtain ⟨y1, y2, y3⟩ := hY (1 / E) ((le_max_left _ _).trans hy.le)
  set y := 1 / E with hydef
  have hy0 : 0 < y := by positivity
  have hl1 : 1 < log y := by rwa [lt_log_iff_exp_lt hy0]
  have hl0 : 0 < log y := by linarith
  have hEy : E ^ (-q) = y ^ q := by rw [hydef, one_div, inv_rpow hE.le, rpow_neg hE.le]
  set R := y ^ q * log y ^ (-(c * q)) with hR
  have hRge : y ^ (q / 2) ≤ R := by
    rw [hR, rpow_neg hl0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc y ^ (q / 2) * log y ^ (c * q) ≤ y ^ (q / 2) * y ^ (q / 2) := by gcongr
      _ = y ^ q := by rw [← rpow_add hy0]; congr 1; ring
  have hRp : 0 < R := lt_of_lt_of_le (by positivity) hRge
  have hlog : q / 2 * log y ≤ log (1 + R) := by
    rw [← log_rpow hy0]
    exact log_le_log (by positivity) (by linarith)
  have hfin := hcore E T₀ T R F hE h0 (y2.trans hRge) hF ?_
  · rw [hcq, hEy, mul_assoc]; exact hfin
  · have hgq : g / (p - 1) = 1 / q := by rw [hq]; field_simp
    have e1 : R ^ (g / (p - 1)) = y * log y ^ (-c) := by
      rw [hgq, hR, mul_rpow (by positivity) (by positivity), ← rpow_mul hy0.le, ← rpow_mul hl0.le]
      congr 1
      · rw [mul_one_div_cancel hq0.ne', rpow_one]
      · congr 1; field_simp
    rw [e1]
    have e2 : E * (y * log y ^ (-c)) = log y ^ (-c) := by
      rw [hydef]; field_simp
    rw [e2]
    calc (q / 2) ^ c = log y ^ (-c) * (q / 2 * log y) ^ c := by
          rw [mul_rpow (by positivity) hl0.le, rpow_neg hl0.le]; field_simp
      _ ≤ _ := by gcongr

lemma resonance {p α A B T₀ : ℝ} (hp : 1 < p) (hα : α < 1) (hA : 0 < A) (hB : 0 < B) (h0 : 0 < T₀) :
    ∃ C E₀ : ℝ, 0 < C ∧ 0 < E₀ ∧ E₀ < 1 ∧
    ∀ (E T : ℝ) (F : ℝ → ℝ), 0 < E → E < E₀ →
      KatoInequalities p α (p * α + 1) 0 A B E T₀ T F →
      T < C * E ^ (-((p - 1) / (1 - α))) * log (1 / E) ^ (-((p - 1) / (p * (1 - α)))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hα1 : 0 < 1 - α := by linarith
  set T₁ := 2 * (1 + 2 * T₀) ^ 2 + T₀ with hT1
  have hT1p : 0 < T₁ := by positivity
  have hT01 : T₀ ≤ T₁ := by rw [hT1]; nlinarith [sq_nonneg (1 + 2 * T₀)]
  have hge : (p - 1) * 1 - (p * α + 1) + 2 = p * (1 - α) := by ring
  obtain ⟨C, E₁, hC, hE1, hE11, hsm⟩ := small (p := p) (a := 1) (b := p * α + 1) (c := 1)
    (A := B * A ^ p / 8) (B := B) (T₀ := T₁) hp (by rw [hge]; positivity) zero_le_one
    (by positivity) hB hT1p
  rw [hge] at hsm
  set q := (p - 1) / (p * (1 - α)) with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  -- the bound when the lifespan is beyond `T₁`
  refine ⟨C * p ^ (-q), E₁ ^ (1 / p), by positivity, by positivity,
    rpow_lt_one hE1.le hE11 (by positivity), ?_⟩
  intro E T F hE hE0 hF
  have hEp : E ^ p < E₁ := by
    calc E ^ p < (E₁ ^ (1 / p)) ^ p := rpow_lt_rpow hE.le hE0 hp0
      _ = E₁ := by rw [← rpow_mul hE1.le, one_div, inv_mul_cancel₀ hp0.ne', rpow_one]
  have hE1' : E < 1 := hE0.trans (rpow_lt_one hE1.le hE11 (by positivity))
  have hlE : 0 < log (1 / E) := log_pos (by rw [lt_div_iff₀ hE]; linarith)
  have hK : KatoInequalities p 1 (p * α + 1) 1 (B * A ^ p / 8) B (E ^ p) T₁ T F := by
    refine ⟨hF.1.mono (Ico_subset_Ico_left hT01), ?_, ?_⟩
    · intro t ht
      have ht0 : t ∈ Ico T₀ T := ⟨hT01.trans ht.1, ht.2⟩
      have htp : 0 < t := hT1p.trans_le ht.1
      refine le_trans ?_ (hF.2.2 t ht0)
      have hcont := h_cont (b := p * α + 1) (p := p) hp0 h0 hF.1 ht.2
      have hnn : ∀ r ∈ Icc T₀ t, 0 ≤ r ^ (-(p * α + 1)) * F r ^ p := fun r hr => by
        have : 0 ≤ F r := F_nonneg hA hE h0 hF ⟨hr.1, hr.2.trans_lt ht.2⟩
        have : 0 < r := h0.trans_le hr.1
        positivity
      have hlow : ∀ r ∈ Icc T₀ t, (E * A) ^ p * r⁻¹ ≤ r ^ (-(p * α + 1)) * F r ^ p := by
        intro r hr
        have hr0 : 0 < r := h0.trans_le hr.1
        have h1 := hF.2.1 r ⟨hr.1, hr.2.trans_lt ht.2⟩
        rw [rpow_zero, mul_one] at h1
        have h2 : (E * A * r ^ α) ^ p ≤ F r ^ p := rpow_le_rpow (by positivity) h1 hp0.le
        calc (E * A) ^ p * r⁻¹ = r ^ (-(p * α + 1)) * (E * A * r ^ α) ^ p := by
              rw [mul_rpow (show 0 ≤ E * A by positivity) (show 0 ≤ r ^ α by positivity), ← rpow_mul hr0.le,
                mul_left_comm, ← rpow_add hr0, ← rpow_neg_one]
              congr 2; ring
          _ ≤ _ := by gcongr
      have hT4 : 2 * T₀ ≤ t / 2 := by
        have := ht.1; rw [hT1] at this; nlinarith
      have hhalf : T₀ ≤ t / 2 := by linarith
      -- restrict the outer integral to `[t/2, t]`
      have hut : T₀ ≤ t := ht0.1
      have hu : T₀ ∈ Icc T₀ t := ⟨le_rfl, hut⟩
      have hh : t / 2 ∈ Icc T₀ t := ⟨hhalf, by linarith⟩
      have htt : t ∈ Icc T₀ t := ⟨hut, le_rfl⟩
      have hinv : ContinuousOn (fun r : ℝ => (E * A) ^ p * r⁻¹) (Icc T₀ t) :=
        continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (h0.trans_le hx.1).ne')
      have step : (t - t / 2) * ((E * A) ^ p * log (t / 2 / T₀)) ≤
          ∫ s in T₀..t, ∫ r in T₀..s, r ^ (-(p * α + 1)) * F r ^ p := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (prim_int hcont hut hu hh)
          (prim_int hcont hut hh htt)]
        have e1 : 0 ≤ ∫ s in T₀..(t / 2), ∫ r in T₀..s, r ^ (-(p * α + 1)) * F r ^ p :=
          intervalIntegral.integral_nonneg hhalf fun s hs =>
            intervalIntegral.integral_nonneg hs.1 fun r hr =>
              hnn r ⟨hr.1, hr.2.trans (hs.2.trans hh.2)⟩
        have e2 : (∫ _s in (t / 2)..t, (E * A) ^ p * log (t / 2 / T₀)) ≤
            ∫ s in (t / 2)..t, ∫ r in T₀..s, r ^ (-(p * α + 1)) * F r ^ p := by
          refine intervalIntegral.integral_mono_on hh.2 (by simp) (prim_int hcont hut hh htt) ?_
          intro s hs
          have hsT : T₀ ≤ s := hhalf.trans hs.1
          have hs' : s ∈ Icc T₀ t := ⟨hsT, hs.2⟩
          have e3 : (∫ r in T₀..s, (E * A) ^ p * r⁻¹) = (E * A) ^ p * log (s / T₀) := by
            rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 (h0.trans_le hsT)]
          calc (E * A) ^ p * log (t / 2 / T₀) ≤ (E * A) ^ p * log (s / T₀) := by
                gcongr; exact hs.1
            _ = ∫ r in T₀..s, (E * A) ^ p * r⁻¹ := e3.symm
            _ ≤ _ := intervalIntegral.integral_mono_on hsT (ii_sub hinv hu hs')
              (ii_sub hcont hu hs') fun r hr => hlow r ⟨hr.1, hr.2.trans hs.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at e2
        linarith
      have hlg : log (1 + t) / 4 ≤ log (t / 2 / T₀) := by
        have a1 : t / 2 / T₀ = t / (2 * T₀) := by rw [div_div]
        rw [a1, log_div htp.ne' (by positivity)]
        have a2 : log (2 * (1 + 2 * T₀) ^ 2) ≤ log t := log_le_log (by positivity) (by
          have := ht.1; rw [hT1] at this; linarith)
        rw [log_mul (by norm_num) (by positivity), log_pow] at a2
        have a3 : log (2 * T₀) ≤ log (1 + 2 * T₀) := log_le_log (by positivity) (by linarith)
        have a4 : 0 ≤ log (1 + 2 * T₀) := log_nonneg (by linarith)
        have a5 : log (1 + t) ≤ log 2 + log t := by
          rw [← log_mul (by norm_num) htp.ne']
          refine log_le_log (by linarith) ?_
          have : 1 ≤ t := by have := ht.1; rw [hT1] at this; nlinarith
          linarith
        have a6 : 0 < log 2 := log_pos (by norm_num)
        push_cast at a2
        linarith
      rw [rpow_one, rpow_one]
      have hEAp : (E * A) ^ p = E ^ p * A ^ p := mul_rpow hE.le hA.le
      calc E ^ p * (B * A ^ p / 8) * t * log (1 + t)
          = B * ((t - t / 2) * ((E * A) ^ p * (log (1 + t) / 4))) := by rw [hEAp]; ring
        _ ≤ B * ((t - t / 2) * ((E * A) ^ p * log (t / 2 / T₀))) := by
            have : 0 ≤ t - t / 2 := by linarith
            gcongr
        _ ≤ _ := by gcongr
    · intro t ht
      have ht0 : t ∈ Ico T₀ T := ⟨hT01.trans ht.1, ht.2⟩
      refine le_trans ?_ (hF.2.2 t ht0)
      refine mul_le_mul_of_nonneg_left ?_ hB.le
      refine II_shrink hT01 ht.1 (h_cont hp0 h0 hF.1 ht.2) fun r hr => ?_
      have : 0 ≤ F r := F_nonneg hA hE h0 hF ⟨hr.1, hr.2.trans_lt ht.2⟩
      have : 0 < r := h0.trans_le hr.1
      positivity
  have hfin := hsm (E ^ p) T F (by positivity) hEp hK
  rw [one_mul] at hfin
  have f1 : (E ^ p) ^ (-q) = E ^ (-((p - 1) / (1 - α))) := by
    rw [← rpow_mul hE.le]; congr 1; rw [hq]; field_simp
  have f2 : log (1 / E ^ p) = p * log (1 / E) := by
    rw [one_div, one_div, log_inv, log_inv, log_rpow hE]; ring
  rw [f1, f2, mul_rpow hp0.le hlE.le] at hfin
  calc T < _ := hfin
    _ = _ := by ring

theorem final : ∀ p A B : ℝ, 1 < p → 0 < A → 0 < B →
    (∀ a b c : ℝ, 0 ≤ c → 0 < (p - 1) * a - b + 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (E T₀ T R : ℝ) (F : ℝ → ℝ), 0 < E → 0 < T₀ → T₀ ≤ R →
        KatoInequalities p a b c A B E T₀ T F →
        E * R ^ (((p - 1) * a - b + 2) / (p - 1)) * Real.log (1 + R) ^ c = 1 → T < C * R) ∧
    (∀ a b c T₀ : ℝ, 0 ≤ c → 0 < (p - 1) * a - b + 2 → 0 < T₀ →
      ∃ C E₀ : ℝ, 0 < C ∧ 0 < E₀ ∧ E₀ < 1 ∧ ∀ (E T : ℝ) (F : ℝ → ℝ), 0 < E → E < E₀ →
        KatoInequalities p a b c A B E T₀ T F →
        T < C * E ^ (-((p - 1) / ((p - 1) * a - b + 2))) *
          Real.log (1 / E) ^ (-(c * (p - 1) / ((p - 1) * a - b + 2)))) ∧
    (∀ α T₀ : ℝ, α < 1 → 0 < T₀ →
      ∃ C E₀ : ℝ, 0 < C ∧ 0 < E₀ ∧ E₀ < 1 ∧ ∀ (E T : ℝ) (F : ℝ → ℝ), 0 < E → E < E₀ →
        KatoInequalities p α (p * α + 1) 0 A B E T₀ T F →
        T < C * E ^ (-((p - 1) / (1 - α))) *
          Real.log (1 / E) ^ (-((p - 1) / (p * (1 - α))))) := by
  intro p A B hp hA hB
  refine ⟨fun a b c hc hg => ?_, fun a b c T₀ hc hg h0 => small hp hg hc hA hB h0,
    fun α T₀ hα h0 => resonance hp hα hA hB h0⟩
  obtain ⟨C, hC, h⟩ := core hp hg hc hA hB one_pos
  exact ⟨C, hC, fun E T₀ T R F hE h0 hR hF he => h E T₀ T R F hE h0 hR hF he.ge⟩

end OMAProof.S_arxiv_2003_10578_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10578_c2.main := @OMAProof.S_arxiv_2003_10578_c2.final

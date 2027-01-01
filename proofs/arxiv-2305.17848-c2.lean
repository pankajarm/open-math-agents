import OMAStatements.S_arxiv_2305_17848_c2
import Mathlib

namespace BulbFacts
open OMA.S_arxiv_2305_17848_c2 Filter Topology

/-! Radii. -/

lemma outer_pos (d : ℕ) : 0 < outerRadius d := Real.rpow_pos_of_pos two_pos _

lemma outer_pow {d : ℕ} (hd : 2 ≤ d) : outerRadius d ^ (d - 1) = 2 := by
  have h : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  have h0 : (d : ℝ) - 1 ≠ 0 := by rw [← h]; exact_mod_cast (by omega : d - 1 ≠ 0)
  rw [outerRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), h, one_div_mul_cancel h0, Real.rpow_one]

noncomputable def s (d : ℕ) : ℝ := (1 / (d : ℝ)) ^ (1 / ((d : ℝ) - 1))

lemma s_pos {d : ℕ} (hd : 2 ≤ d) : 0 < s d :=
  Real.rpow_pos_of_pos (by have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                           positivity) _

lemma s_pow {d : ℕ} (hd : 2 ≤ d) : s d ^ d = s d / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  have h0 : (d : ℝ) - 1 ≠ 0 := by rw [← h]; exact_mod_cast (by omega : d - 1 ≠ 0)
  have h1 : s d ^ (d - 1) = 1 / d := by
    rw [s, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h, one_div_mul_cancel h0, Real.rpow_one]
  calc s d ^ d = s d ^ (d - 1) * s d := by rw [← pow_succ]; congr 1; omega
    _ = s d / d := by rw [h1]; ring

lemma inner_eq (d : ℕ) : innerRadius d = s d - s d / d := by rw [innerRadius, s]; ring

lemma inner_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ innerRadius d := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rw [inner_eq, sub_nonneg]
  exact div_le_self (s_pos hd).le hd0

/-- The maximum of `x - x^d` is the inner radius. -/
lemma le_pow_add {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : x ≤ x ^ d + innerRadius d := by
  have hs := s_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hb := one_add_mul_le_pow (a := x / s d - 1) (by have := div_nonneg hx hs.le; linarith) d
  have h1 : (1 + (x / s d - 1)) ^ d = x ^ d / (s d / d) := by
    rw [add_sub_cancel, div_pow, s_pow hd]
  rw [h1, le_div_iff₀ (by positivity)] at hb
  rw [inner_eq]
  have : (1 + (d : ℝ) * (x / s d - 1)) * (s d / d) = s d / d + x - s d := by field_simp; ring
  linarith

/-! Abstract dynamics of maps that raise the norm to the power `d`. -/

section dyn
variable {V : Type} [NormedAddCommGroup V] {P : V → V} {d : ℕ}

lemma orbit_small (hP : ∀ v, ‖P v‖ = ‖v‖ ^ d) (hd : 2 ≤ d) {c : V} (hc : ‖c‖ ≤ innerRadius d) (n : ℕ) :
    ‖(fun v => P v + c)^[n] 0‖ ≤ s d := by
  induction n with
  | zero => simpa using (s_pos hd).le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ‖P _ + c‖ ≤ ‖P _‖ + ‖c‖ := norm_add_le _ _
      _ ≤ s d ^ d + innerRadius d := by rw [hP]; gcongr
      _ = s d := by rw [s_pow hd, inner_eq]; ring

lemma escape (hP : ∀ v, ‖P v‖ = ‖v‖ ^ d) (hd : 2 ≤ d) {c : V} {B : ℝ}
    (hB : ∀ n : ℕ, ‖(fun v => P v + c)^[n] 0‖ ≤ B) (m : ℕ)
    (h1 : ‖c‖ ≤ ‖(fun v => P v + c)^[m] 0‖) : ‖(fun v => P v + c)^[m] 0‖ ≤ outerRadius d := by
  by_contra hlt
  push Not at hlt
  set a := ‖(fun v => P v + c)^[m] 0‖ with ha
  have ha0 : 0 < a := (outer_pos d).trans hlt
  have hq : 1 < a ^ (d - 1) - 1 := by
    have : outerRadius d ^ (d - 1) < a ^ (d - 1) := pow_lt_pow_left₀ hlt (outer_pos d).le (by omega)
    rw [outer_pow hd] at this
    linarith
  set q := a ^ (d - 1) - 1 with hqd
  have hgrow : ∀ k : ℕ, q ^ k * a ≤ ‖(fun v => P v + c)^[m + k] 0‖ := by
    intro k
    induction k with
    | zero => simp [ha]
    | succ k ih =>
      set y := (fun v => P v + c)^[m + k] 0 with hy
      have hay : a ≤ ‖y‖ := le_trans (by nlinarith [one_le_pow₀ hq.le (n := k)]) ih
      rw [← add_assoc, Function.iterate_succ_apply', ← hy]
      have h2 : ‖P y‖ - ‖c‖ ≤ ‖P y + c‖ := by
        have := norm_sub_le (P y + c) c
        rw [add_sub_cancel_right] at this
        linarith
      have h3 : ‖y‖ ^ d = ‖y‖ ^ (d - 1) * ‖y‖ := by rw [← pow_succ]; congr 1; omega
      have h4 : a ^ (d - 1) ≤ ‖y‖ ^ (d - 1) := by gcongr
      have h5 : q * ‖y‖ ≤ ‖P y‖ - ‖c‖ := by
        rw [hP, h3, hqd]
        nlinarith [norm_nonneg y]
      calc q ^ (k + 1) * a = q * (q ^ k * a) := by ring
        _ ≤ q * ‖y‖ := by gcongr
        _ ≤ _ := h5.trans h2
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (B / a)).exists
  rw [div_lt_iff₀ ha0] at hk
  exact absurd ((hgrow k).trans (hB _)) (not_le.2 hk)

lemma orbit_le (hP : ∀ v, ‖P v‖ = ‖v‖ ^ d) (hd : 2 ≤ d) {c : V} {B : ℝ}
    (hB : ∀ n : ℕ, ‖(fun v => P v + c)^[n] 0‖ ≤ B) (n : ℕ) :
    ‖c‖ ≤ outerRadius d ∧ ‖(fun v => P v + c)^[n] 0‖ ≤ outerRadius d := by
  have h0 : P 0 = 0 := by rw [← norm_eq_zero, hP, norm_zero, zero_pow (by omega)]
  have h1 : (fun v => P v + c)^[1] 0 = c := by simp [h0]
  have hc : ‖c‖ ≤ outerRadius d := by
    have := escape hP hd hB 1 (by rw [h1])
    rwa [h1] at this
  refine ⟨hc, ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd (escape hP hd hB n (hc.trans hlt.le)) (not_le.2 hlt)

end dyn

/-! The bulb map. -/

lemma norm_dir (w : ℂ) : ‖dir w‖ = 1 := by
  unfold dir
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma dir_mul (w : ℂ) : (‖w‖ : ℂ) * dir w = w := by
  unfold dir
  split_ifs with h
  · simp [h]
  · field_simp [norm_ne_zero_iff.2 h]

lemma norm_bulb (d : ℕ) (v : Space) : ‖bulbPow d v‖ = ‖v‖ ^ d := by
  have hv : ‖v‖ = ‖(⟨‖v.fst‖, v.snd⟩ : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      Complex.sq_norm (⟨‖v.fst‖, v.snd⟩ : ℂ), Complex.normSq_mk, Real.norm_eq_abs, sq_abs]
    ring
  rw [hv, ← norm_pow, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    Complex.sq_norm ((⟨‖v.fst‖, v.snd⟩ : ℂ) ^ d), Complex.normSq_apply]
  simp only [bulbPow, WithLp.toLp_fst, WithLp.toLp_snd, norm_mul, norm_pow, norm_dir, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

lemma bulb_plane (d : ℕ) (u : ℂ) : bulbPow d (WithLp.toLp 2 (u, (0 : ℝ))) = WithLp.toLp 2 (u ^ d, (0 : ℝ)) := by
  have h : (⟨‖u‖, 0⟩ : ℂ) ^ d = ((‖u‖ ^ d : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; rfl
  simp only [bulbPow, WithLp.toLp_fst, WithLp.toLp_snd, h, Complex.ofReal_re, Complex.ofReal_im]
  rw [Complex.ofReal_pow, ← mul_pow, dir_mul]

lemma orbit_plane (d : ℕ) (w : ℂ) (n : ℕ) :
    (fun v => bulbPow d v + WithLp.toLp 2 (w, (0 : ℝ)))^[n] 0 =
      WithLp.toLp 2 ((fun u : ℂ => u ^ d + w)^[n] 0, (0 : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, bulb_plane, ← WithLp.toLp_add]
    simp

lemma norm_plane (w : ℂ) : ‖(WithLp.toLp 2 (w, (0 : ℝ)) : Space)‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp

lemma plane_mem (d : ℕ) (w : ℂ) : WithLp.toLp 2 (w, (0 : ℝ)) ∈ Bulb d ↔ w ∈ Multibrot d := by
  simp only [Bulb, Multibrot, Set.mem_ofPred_eq, orbit_plane, norm_plane]

lemma orbit_real (d : ℕ) (t : ℝ) (n : ℕ) :
    (fun u : ℂ => u ^ d + (t : ℂ))^[n] 0 = (((fun x : ℝ => x ^ d + t)^[n] 0 : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; push_cast; rfl

lemma real_mem (d : ℕ) (t : ℝ) : WithLp.toLp 2 ((t : ℂ), (0 : ℝ)) ∈ Bulb d ↔
    ∃ B : ℝ, ∀ n : ℕ, ‖(fun x : ℝ => x ^ d + t)^[n] 0‖ ≤ B := by
  rw [plane_mem]
  simp only [Multibrot, Set.mem_ofPred_eq, orbit_real, Complex.norm_real]

lemma real_upper {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (h : ∃ B : ℝ, ∀ n : ℕ, ‖(fun x : ℝ => x ^ d + t)^[n] 0‖ ≤ B) : t ≤ innerRadius d := by
  obtain ⟨B, hB⟩ := h
  by_contra hlt
  push Not at hlt
  have h1 : ∀ n : ℕ, n * (t - innerRadius d) ≤ (fun x : ℝ => x ^ d + t)^[n] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h0 : 0 ≤ (fun x : ℝ => x ^ d + t)^[n] 0 :=
        le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ih
      have := le_pow_add hd h0
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (t - innerRadius d))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := (h1 n).trans ((le_abs_self _).trans (hB n))
  linarith

lemma orbit_neg {d : ℕ} (hd : Odd d) (t : ℝ) (n : ℕ) :
    (fun x : ℝ => x ^ d + -t)^[n] 0 = -(fun x : ℝ => x ^ d + t)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hd.neg_pow]; ring

lemma ball_sub {d : ℕ} (hd : 2 ≤ d) : Metric.closedBall 0 (innerRadius d) ⊆ Bulb d := fun c hc =>
  ⟨s d, orbit_small (norm_bulb d) hd (by simpa using hc)⟩

lemma real_slice {d : ℕ} (hd : 2 ≤ d) (t : ℝ) : WithLp.toLp 2 ((t : ℂ), (0 : ℝ)) ∈ Bulb d ↔
      t ∈ Set.Icc (if Even d then -outerRadius d else -innerRadius d) (innerRadius d) := by
  constructor
  · intro h
    have h' := (real_mem d t).1 h
    refine ⟨?_, real_upper hd h'⟩
    split_ifs with he
    · obtain ⟨B, hB⟩ := h
      have := (orbit_le (norm_bulb d) hd hB 0).1
      rw [norm_plane, Complex.norm_real] at this
      exact (abs_le.1 this).1
    · obtain ⟨B, hB⟩ := h'
      have := real_upper hd (t := -t) ⟨B, fun n => by
        rw [orbit_neg (Nat.not_even_iff_odd.1 he), norm_neg]; exact hB n⟩
      linarith
  · rintro ⟨h1, h2⟩
    by_cases hb : |t| ≤ innerRadius d
    · exact ball_sub hd (by simpa [norm_plane] using hb)
    · have ht : t < 0 := by
        by_contra h0
        push Not at h0
        exact hb (by rwa [abs_of_nonneg h0])
      split_ifs at h1 with he
      · rw [real_mem]
        refine ⟨-t, fun n => ?_⟩
        induction n with
        | zero => simpa using ht.le
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have h3 := he.pow_nonneg ((fun x : ℝ => x ^ d + t)^[n] 0)
          have h4 : ((fun x : ℝ => x ^ d + t)^[n] 0) ^ d ≤ 2 * (-t) := by
            calc ((fun x : ℝ => x ^ d + t)^[n] 0) ^ d = |(fun x : ℝ => x ^ d + t)^[n] 0| ^ d := (he.pow_abs _).symm
              _ ≤ (-t) ^ d := by gcongr; exact ih
              _ = (-t) ^ (d - 1) * (-t) := by rw [← pow_succ]; congr 1; omega
              _ ≤ outerRadius d ^ (d - 1) * (-t) := by gcongr <;> linarith
              _ = _ := by rw [outer_pow hd]
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith
      · exact absurd (abs_le.2 ⟨h1, h2⟩) hb

/-! Compactness for odd degree. -/

lemma cont_bulb {d : ℕ} (hd : Odd d) : Continuous (bulbPow d) := by
  have hζ : Continuous (fun v : Space => (⟨‖v.fst‖, v.snd⟩ : ℂ) ^ d) := by
    have : (fun v : Space => (⟨‖v.fst‖, v.snd⟩ : ℂ)) =
        fun v : Space => (‖v.fst‖ : ℂ) + (v.snd : ℂ) * Complex.I := by
      funext v; exact Complex.mk_eq_add_mul_I _ _
    have h2 : Continuous (fun v : Space => (⟨‖v.fst‖, v.snd⟩ : ℂ)) := by
      rw [this]
      have a1 : Continuous (fun v : Space => v.fst) := WithLp.continuous_fst 2 _ _
      have a2 : Continuous (fun v : Space => v.snd) := WithLp.continuous_snd 2 _ _
      fun_prop
    exact h2.pow d
  have hfst : Continuous (fun v : Space => v.fst) := WithLp.continuous_fst 2 _ _
  have h1 : Continuous (fun v : Space => ((((⟨‖v.fst‖, v.snd⟩ : ℂ) ^ d).re : ℂ)) * dir v.fst ^ d) := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v.fst = 0
    · have h0 : ((⟨‖v.fst‖, v.snd⟩ : ℂ) ^ d).re = 0 := by
        obtain ⟨k, rfl⟩ := hd
        have : (⟨‖v.fst‖, v.snd⟩ : ℂ) = (v.snd : ℂ) * Complex.I := by
          rw [hv]; apply Complex.ext <;> simp
        have h5 : ((v.snd : ℂ) * Complex.I) ^ (2 * k + 1) =
            ((v.snd ^ (2 * k + 1) * (-1) ^ k : ℝ) : ℂ) * Complex.I := by
          rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]; push_cast; ring
        rw [this, h5, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
      rw [ContinuousAt, h0, Complex.ofReal_zero, zero_mul]
      refine squeeze_zero_norm (a := fun v : Space => |((⟨‖v.fst‖, v.snd⟩ : ℂ) ^ d).re|) (fun u => ?_) ?_
      · simp [norm_dir]
      · have := ((Complex.continuous_re.comp hζ).abs).tendsto v
        simpa [h0] using this
    · have h2 : ContinuousAt (fun u : Space => dir u.fst) v := by
        have h3 : ContinuousAt (fun u : Space => u.fst / (‖u.fst‖ : ℂ)) v :=
          hfst.continuousAt.div (Complex.continuous_ofReal.comp hfst.norm).continuousAt (by simpa using hv)
        refine h3.congr ?_
        filter_upwards [hfst.continuousAt.eventually_ne hv] with u hu
        simp [dir, hu]
      exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hζ)).continuousAt.mul (h2.pow d)
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (h1.prodMk (Complex.continuous_im.comp hζ))

lemma compact_bulb {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) : IsCompact (Bulb d) := by
  have he : Bulb d = ⋂ n : ℕ, {c | ‖(fun v => bulbPow d v + c)^[n] 0‖ ≤ outerRadius d} := by
    ext c
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨B, hB⟩ n => (orbit_le (norm_bulb d) hd hB n).2, fun h => ⟨_, h⟩⟩
  have hcont : ∀ n : ℕ, Continuous (fun c : Space => (fun v => bulbPow d v + c)^[n] 0) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ((cont_bulb ho).comp ih).add continuous_id
  have hcl : IsClosed (Bulb d) := by
    rw [he]
    exact isClosed_iInter fun n => isClosed_le (hcont n).norm continuous_const
  exact (isCompact_closedBall (0 : Space) (outerRadius d)).of_isClosed_subset hcl
    fun c ⟨B, hB⟩ => by simpa using (orbit_le (norm_bulb d) hd hB 0).1

end BulbFacts

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17848_c2.main := by
  intro d hd
  refine ⟨fun c ⟨B, hB⟩ => by simpa using (BulbFacts.orbit_le (BulbFacts.norm_bulb d) hd hB 0).1, ?_,
    BulbFacts.plane_mem d, BulbFacts.real_slice hd, BulbFacts.compact_bulb hd⟩
  exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn
    (by simpa using BulbFacts.inner_nonneg hd) (BulbFacts.ball_sub hd)

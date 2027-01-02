import OMAStatements.S_arxiv_1912_05710_c2
import Mathlib

namespace WeberNahm
open OMA.S_arxiv_1912_05710_c2 Complex Filter Topology
open UpperHalfPlane hiding I
open ModularForm hiding eta

/-! Euler's product -/

noncomputable def cf (q : ℂ) (n : ℕ) : ℂ := q ^ (n.choose 2) / ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

lemma one_sub_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : 1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have h1 : ‖q ^ (n + 1)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_pow] at h1
  exact (pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)).ne h1

lemma cf_succ {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : cf q (n + 1) * (1 - q ^ (n + 1)) = cf q n * q ^ n := by
  have h1 := one_sub_ne hq n
  have h2 : ∏ i ∈ Finset.range n, (1 - q ^ (i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne hq i
  unfold cf
  rw [Finset.prod_range_succ, show (n + 1).choose 2 = n.choose 2 + n by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm], pow_add]
  field_simp

lemma cf_summable {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (w : ℂ) (hw : w ≠ 0) :
    Summable fun n => ‖w ^ n * cf q n‖ := by
  have hne : ∀ n, cf q n ≠ 0 := fun n => div_ne_zero (pow_ne_zero _ hq0)
    (Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne hq i)
  have h1 : ∀ n, ‖w ^ (n + 1) * cf q (n + 1)‖ / ‖w ^ n * cf q n‖ = ‖w * q ^ n / (1 - q ^ (n + 1))‖ := fun n => by
    rw [← norm_div]; congr 1
    have := cf_succ hq n
    have h2 := one_sub_ne hq n
    have h3 := hne n
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hw) h3) h2]
    rw [pow_succ]; linear_combination w ^ n * w * this
  have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
    (Eventually.of_forall fun n => norm_ne_zero_iff.2 (mul_ne_zero (pow_ne_zero _ hw) (hne n))) ?_
  simp only [norm_norm, h1]
  have h2 := ((h0.const_mul w).div ((h0.comp (tendsto_add_atTop_nat 1)).const_sub 1) (by simp)).norm
  simpa using h2

lemma euler {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (w : ℂ) (hw : w ≠ 0) :
    ∑' n, w ^ n * cf q n = ∏' n : ℕ, (1 + w * q ^ n) := by
  set E : ℂ → ℂ := fun w => ∑' n, w ^ n * cf q n with hE
  have hs : ∀ w, w ≠ 0 → Summable fun n => w ^ n * cf q n := fun w hw => (cf_summable hq hq0 w hw).of_norm
  have step : ∀ w, w ≠ 0 → E w = (1 + w) * E (w * q) := fun w hw => by
    have h1 := hs w hw; have h2 := hs (w * q) (mul_ne_zero hw hq0)
    have h3 : E w - E (w * q) = w * E (w * q) := by
      simp only [hE]
      rw [← h1.tsum_sub h2, (h1.sub h2).tsum_eq_zero_add, ← tsum_mul_left]
      simp only [pow_zero, sub_self, zero_add]
      refine tsum_congr fun n => ?_
      rw [mul_pow, mul_pow]
      linear_combination w ^ (n + 1) * cf_succ hq n
    linear_combination h3
  have iter : ∀ N, E w = (∏ k ∈ Finset.range N, (1 + w * q ^ k)) * E (w * q ^ N) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, step _ (mul_ne_zero hw (pow_ne_zero _ hq0)), Finset.prod_range_succ, pow_succ]; ring_nf
  have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hlim : Tendsto (fun N => E (w * q ^ N)) atTop (𝓝 1) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun N n => (w * q ^ N) ^ n * cf q n)
      (g := fun n => if n = 0 then 1 else 0) (𝓕 := atTop) (cf_summable hq hq0 w hw) (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [cf]
        · rw [if_neg hn.ne']
          have h2 := (((h0.const_mul w).pow n).mul_const (cf q n))
          simpa [hn.ne'] using h2)
      (Eventually.of_forall fun N n => by
        rw [norm_mul, norm_mul, mul_pow, norm_mul]
        gcongr
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [norm_pow, norm_pow]
        exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le))
    simpa using this
  have hm : Multipliable fun n : ℕ => 1 + w * q ^ n := by
    apply multipliable_one_add_of_summable
    simpa [norm_mul, norm_pow] using (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖w‖
  have h3 := hm.hasProd.tendsto_prod_nat.mul hlim
  rw [mul_one] at h3
  exact tendsto_nhds_unique (tendsto_const_nhds.congr iter) h3

/-! the product `O x = ∏ (1 + x^(2n+1))` as an eta quotient -/

lemma mulA {x : ℂ} (hx : ‖x‖ < 1) : Multipliable fun n : ℕ => 1 - x ^ (n + 1) := multipliable_one_sub_pow hx

lemma mulB {x : ℂ} (hx : ‖x‖ < 1) : Multipliable fun n : ℕ => 1 + x ^ (n + 1) := by
  apply multipliable_one_add_of_summable
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx)

lemma mulO {x : ℂ} (hx : ‖x‖ < 1) : Multipliable fun n : ℕ => 1 + x ^ (2 * n + 1) := by
  apply multipliable_one_add_of_summable
  have := (summable_geometric_of_lt_one (norm_nonneg _) hx).comp_injective
    (i := fun n : ℕ => 2 * n + 1) (fun a b h => by simpa using h)
  simpa [Function.comp_def] using this

noncomputable def A (x : ℂ) : ℂ := ∏' n : ℕ, (1 - x ^ (n + 1))
noncomputable def O (x : ℂ) : ℂ := ∏' n : ℕ, (1 + x ^ (2 * n + 1))

lemma sq_lt {x : ℂ} (hx : ‖x‖ < 1) : ‖x ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by norm_num)

lemma O_eq {x : ℂ} (hx : ‖x‖ < 1) : A (x ^ 2) ^ 2 = O x * A x * A (x ^ 4) := by
  have hx2 := sq_lt hx
  have h1 : ∀ y : ℂ, ‖y‖ < 1 → A (y ^ 2) = A y * ∏' n : ℕ, (1 + y ^ (n + 1)) := fun y hy => by
    unfold A
    rw [← (mulA hy).tprod_mul (mulB hy)]
    exact tprod_congr fun n => by ring
  have h2 : ∏' n : ℕ, (1 + x ^ (n + 1)) = O x * ∏' n : ℕ, (1 + (x ^ 2) ^ (n + 1)) := by
    have e : ∀ n : ℕ, 1 + (x ^ 2) ^ (n + 1) = 1 + x ^ (2 * n + 1 + 1) := fun n => by rw [← pow_mul]; ring_nf
    have := tprod_even_mul_odd (f := fun n : ℕ => 1 + x ^ (n + 1)) (mulO hx) ((mulB hx2).congr e)
    rw [← this]; unfold O; congr 1
    exact tprod_congr fun n => (e n).symm
  have h3 := h1 x hx
  have h4 := h1 (x ^ 2) hx2
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at h4
  rw [h4, sq]; nth_rw 2 [h3]; rw [h2]; ring

noncomputable def X (z : ℂ) : ℂ := cexp (Real.pi * I * z)

lemma X_norm (z : ℂ) : ‖X z‖ = Real.exp (-(Real.pi * z.im)) := by
  rw [X, Complex.norm_exp]; congr 1; simp

lemma X_lt {z : ℂ} (hz : 0 < z.im) : ‖X z‖ < 1 := by
  rw [X_norm, Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith

/-- the Weber function -/
noncomputable def F (z : ℂ) : ℂ := cexp (-(Real.pi * I * z / 24)) * O (X z)

lemma eta_A (z : ℂ) : ModularForm.eta z = cexp (2 * Real.pi * I * z / 24) * A (X z ^ 2) := by
  unfold ModularForm.eta A
  congr 1
  refine tprod_congr fun n => ?_
  have : cexp (2 * Real.pi * I * z) = X z ^ 2 := by
    rw [X, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [eta_q_eq_pow, this]

lemma F_eta {z : ℂ} (hz : 0 < z.im) : F z = ModularForm.eta z ^ 2 / (ModularForm.eta (z / 2) * ModularForm.eta (2 * z)) := by
  have h2 : 0 < (2 * z).im := by simpa using hz
  have h1 : 0 < (z / 2).im := by simpa using hz
  rw [eq_div_iff (mul_ne_zero (eta_ne_zero h1) (eta_ne_zero h2)), eta_A, eta_A, eta_A, F]
  have e1 : X (z / 2) ^ 2 = X z := by rw [X, X, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : X (2 * z) ^ 2 = X z ^ 4 := by
    rw [X, X, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2, mul_pow, O_eq (X_lt hz)]
  have : cexp (-(Real.pi * I * z / 24)) * cexp (2 * Real.pi * I * (z / 2) / 24) * cexp (2 * Real.pi * I * (2 * z) / 24) =
      cexp (2 * Real.pi * I * z / 24) ^ 2 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [← this]; ring

lemma F_S {z : ℂ} (hz : 0 < z.im) : F (-1 / z) = F z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h2 : 0 < (2 * z).im := by simpa using hz
  have h1 : 0 < (z / 2).im := by simpa using hz
  have him : 0 < (-1 / z).im := by
    have := (ModularGroup.S • (⟨z, hz⟩ : ℍ)).2
    rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  rw [F_eta him, F_eta hz]
  have t := eta_comp_eq_csqrt_I_inv hz
  have t1 := eta_comp_eq_csqrt_I_inv h1
  have t2 := eta_comp_eq_csqrt_I_inv h2
  simp only [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at t t1 t2
  rw [show -1 / z / 2 = -1 / (2 * z) by field_simp, show 2 * (-1 / z) = -1 / (z / 2) by field_simp, t, t1, t2]
  have hsq : sqrt (z / 2) * sqrt (2 * z) = sqrt z ^ 2 := by
    have l1 : log (z / 2) = (Real.log (1 / 2) : ℂ) + log z := by
      rw [← Complex.log_ofReal_mul (by norm_num) hz0]; congr 1; push_cast; ring
    have l2 : log (2 * z) = (Real.log 2 : ℂ) + log z := by
      rw [← Complex.log_ofReal_mul (by norm_num) hz0]; congr 1
    have l3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have z1 : z / 2 ≠ 0 := by simpa using hz0
    have z2 : 2 * z ≠ 0 := by simpa using hz0
    unfold Complex.sqrt
    rw [cpow_def_of_ne_zero z1, cpow_def_of_ne_zero z2, cpow_def_of_ne_zero hz0, ← Complex.exp_add,
      ← Complex.exp_nat_mul, l1, l2, l3]
    congr 1; push_cast; ring
  have hc : (sqrt I)⁻¹ ≠ 0 := by simp [Complex.sqrt, hz0]
  have hsz : sqrt z ≠ 0 := by simp [Complex.sqrt, hz0]
  have n1 := eta_ne_zero h1; have n2 := eta_ne_zero h2
  rw [show (sqrt I)⁻¹ * (sqrt (2 * z) * ModularForm.eta (2 * z)) * ((sqrt I)⁻¹ * (sqrt (z / 2) * ModularForm.eta (z / 2))) =
    (sqrt I)⁻¹ ^ 2 * (sqrt (z / 2) * sqrt (2 * z)) * (ModularForm.eta (z / 2) * ModularForm.eta (2 * z)) by ring, hsq]
  rw [show ((sqrt I)⁻¹ * (sqrt z * ModularForm.eta z)) ^ 2 = ((sqrt I)⁻¹ ^ 2 * sqrt z ^ 2) * ModularForm.eta z ^ 2 by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hsz))

lemma F_T (z : ℂ) (k : ℤ) : F (z + 2 * k) = cexp (-(Real.pi * I * k / 12)) * F z := by
  have : X (z + 2 * k) = X z := by
    unfold X
    rw [show (Real.pi * I * (z + 2 * k) : ℂ) = Real.pi * I * z + k * (2 * Real.pi * I) by ring]
    exact Complex.exp_periodic.int_mul k _
  unfold F
  rw [this, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-! the multiplier on `Γ(2)` -/

def ph (a b c d : ℤ) : ℤ := -(a + d) * c + b * d * (4 * c ^ 2 - 1) + 3 * c * d

noncomputable def zt (k : ℤ) : ℂ := cexp (Real.pi * I * k / 12)

lemma zt_add (k l : ℤ) : zt (k + l) = zt k * zt l := by
  unfold zt; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma zt_mul24 (k : ℤ) : zt (24 * k) = 1 := by
  unfold zt
  rw [show (Real.pi * I * ((24 * k : ℤ) : ℂ) / 12) = k * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma zt_congr {k l : ℤ} (h : (24 : ℤ) ∣ k - l) : zt k = zt l := by
  obtain ⟨m, hm⟩ := h
  rw [show k = l + 24 * m by linarith, zt_add, zt_mul24, mul_one]

lemma key6 (c a b : ℤ) : (6 : ℤ) ∣ c * (3 * c + (2 * a + 1 + 2 * b) * (4 * c ^ 2 - 1)) := by
  have : ∀ c a b : ZMod 6, c * (3 * c + (2 * a + 1 + 2 * b) * (4 * c ^ 2 - 1)) = 0 := by decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 (by push_cast; exact this _ _ _)

lemma key24 (d : ℤ) : (24 : ℤ) ∣ 2 * ((2 * d + 1) ^ 2 - 1) * (2 * d + 1) := by
  have : ∀ d : ZMod 24, 2 * ((2 * d + 1) ^ 2 - 1) * (2 * d + 1) = 0 := by decide
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1 (by push_cast; exact this _)

lemma odd_of {a b c d : ℤ} (h : a * d - 4 * b * c = 1) : (∃ k, a = 2 * k + 1) ∧ ∃ k, d = 2 * k + 1 := by
  have : Odd (a * d) := ⟨2 * b * c, by linarith⟩
  exact ⟨(Int.odd_mul.1 this).1, (Int.odd_mul.1 this).2⟩

lemma ph_T {a b c d : ℤ} (h : a * d - 4 * b * c = 1) :
    (24 : ℤ) ∣ ph a (b + a) c (d + 4 * c) - (ph a b c d - 1) := by
  obtain ⟨⟨k, rfl⟩, -⟩ := odd_of h
  obtain ⟨m, hm⟩ := key6 c k b
  refine ⟨m, ?_⟩
  unfold ph
  linear_combination 4 * hm + (4 * c ^ 2 - 1) * h

lemma ph_U {a b c d : ℤ} (h : a * d - 4 * b * c = 1) :
    (24 : ℤ) ∣ ph (a + 4 * b) b (c + d) d - (ph a b c d + 1) := by
  obtain ⟨-, ⟨k, rfl⟩⟩ := odd_of h
  obtain ⟨m, hm⟩ := key24 k
  refine ⟨m * (a + 2 * b), ?_⟩
  unfold ph
  linear_combination (a + 2 * b) * hm + (1 - 2 * (2 * k + 1) ^ 2) * h

/-- the Möbius action in coordinates -/
lemma mob_im {a b c d : ℤ} (h : a * d - 4 * b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    (2 * c * z + d : ℂ) ≠ 0 ∧ 0 < ((a * z + 2 * b) / (2 * c * z + d) : ℂ).im := by
  have h0 : (2 * c * z + d : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0; have h2 := congrArg Complex.re h0
    simp at h1 h2
    have hc : c = 0 := h1.resolve_right hz.ne'
    subst hc; simp at h2; subst h2; simp at h
  refine ⟨h0, ?_⟩
  have hR : (a * d - 4 * b * c : ℝ) = 1 := by exact_mod_cast h
  have : ((a * z + 2 * b) / (2 * c * z + d) : ℂ).im = z.im / Complex.normSq (2 * c * z + d) := by
    rw [Complex.div_im, ← sub_div]; congr 1
    simp; linear_combination z.im * hR
  rw [this]; exact div_pos hz (Complex.normSq_pos.2 h0)

def Good (a b c d : ℤ) : Prop :=
  ∀ z : ℂ, 0 < z.im → F ((a * z + 2 * b) / (2 * c * z + d)) = zt (ph a b c d) * F z

lemma F_T' (z : ℂ) (k : ℤ) : F (z + 2 * k) = zt (-k) * F z := by
  rw [F_T]; unfold zt; congr 2; push_cast; ring

lemma F_U {z : ℂ} (hz : 0 < z.im) (s : ℤ) : F (z / (2 * s * z + 1)) = zt s * F z := by
  have h := (mob_im (a := 1) (b := 0) (c := s) (d := 1) (by ring) hz)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := h.1; have h2 := h.2
  simp only [Int.cast_one, one_mul, Int.cast_zero, mul_zero, add_zero] at h1 h2
  rw [← F_S h2]
  have e : -1 / (z / (2 * s * z + 1)) = -1 / z + 2 * ((-s : ℤ) : ℂ) := by
    push_cast; field_simp; ring
  rw [e, F_T', F_S hz, neg_neg]

lemma good_T {a b c d : ℤ} (h : a * d - 4 * b * c = 1) : Good a b c d ↔ Good a (b + a) c (d + 4 * c) := by
  have e := zt_congr (ph_T h)
  rw [show ph a b c d - 1 = ph a b c d + -1 by ring, zt_add] at e
  have z1 : zt (-1) * zt 1 = 1 := by rw [← zt_add]; simp [zt]
  constructor
  · intro H z hz
    have := H (z + 2 * ((1 : ℤ) : ℂ)) (by simpa using hz)
    rw [F_T'] at this
    rw [e]; refine Eq.trans ?_ (this.trans (mul_assoc _ _ _).symm); congr 1; push_cast; congr 1 <;> ring
  · intro H z hz
    have := H (z + 2 * ((-1 : ℤ) : ℂ)) (by simpa using hz)
    rw [F_T', e, neg_neg] at this
    have e2 : ((a * (z + 2 * ((-1 : ℤ) : ℂ)) + 2 * ((b + a : ℤ) : ℂ)) / (2 * c * (z + 2 * ((-1 : ℤ) : ℂ)) + ((d + 4 * c : ℤ) : ℂ)))
      = (a * z + 2 * b) / (2 * c * z + d) := by push_cast; congr 1 <;> ring
    rw [e2] at this
    rw [this]; linear_combination zt (ph a b c d) * F z * z1

lemma good_U {a b c d : ℤ} (h : a * d - 4 * b * c = 1) : Good a b c d ↔ Good (a + 4 * b) b (c + d) d := by
  have e := zt_congr (ph_U h)
  rw [zt_add] at e
  have z1 : zt (-1) * zt 1 = 1 := by rw [← zt_add]; simp [zt]
  have aux : ∀ (a b c d : ℤ) (s : ℤ) (z : ℂ), 0 < z.im →
      ((a * (z / (2 * s * z + 1)) + 2 * b) / (2 * c * (z / (2 * s * z + 1)) + d) : ℂ) =
      (((a + 4 * b * s : ℤ) : ℂ) * z + 2 * b) / (2 * ((c + d * s : ℤ) : ℂ) * z + d) := by
    intro a b c d s z hz
    have h1 := (mob_im (a := 1) (b := 0) (c := s) (d := 1) (by ring) hz).1
    simp only [Int.cast_one] at h1
    rw [← mul_div_mul_right _ _ h1]; push_cast
    have hd := div_mul_cancel₀ z h1
    congr 1
    · linear_combination (a : ℂ) * hd
    · linear_combination 2 * (c : ℂ) * hd
  have him : ∀ (s : ℤ) (z : ℂ), 0 < z.im → 0 < (z / (2 * s * z + 1)).im := fun s z hz => by
    simpa using (mob_im (a := 1) (b := 0) (c := s) (d := 1) (by ring) hz).2
  constructor
  · intro H z hz
    have := H _ (him 1 z hz)
    rw [F_U hz, aux _ _ _ _ _ _ hz] at this
    rw [e]; refine Eq.trans ?_ (this.trans (mul_assoc _ _ _).symm); simp
  · intro H z hz
    have := H _ (him (-1) z hz)
    rw [F_U hz, aux _ _ _ _ _ _ hz, e] at this
    rw [show a + 4 * b + 4 * b * -1 = a by ring, show c + d + d * -1 = c by ring] at this
    rw [this]; linear_combination zt (ph a b c d) * F z * z1

lemma good_all : ∀ (n : ℕ) (a b c d : ℤ), a * d - 4 * b * c = 1 → (2 * c).natAbs + d.natAbs ≤ n → Good a b c d := by
  intro n
  induction n with
  | zero => intro a b c d h hn; exfalso; have : c = 0 := by omega
            have : d = 0 := by omega
            subst_vars; simp at h
  | succ n ih =>
    intro a b c d h hn
    obtain ⟨-, ⟨k, hk⟩⟩ := odd_of h
    by_cases hc : c = 0
    · subst hc
      have h' : a * d = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro z hz
        have := F_T' z b
        simp only [ph]; rw [show -(1 + 1) * 0 + b * 1 * (4 * 0 ^ 2 - 1) + 3 * 0 * 1 = -b by ring, ← this]
        congr 1; push_cast; simp
      · intro z hz
        have := F_T' z (-b)
        simp only [ph]; rw [show -(-1 + -1) * 0 + b * -1 * (4 * 0 ^ 2 - 1) + 3 * 0 * -1 = - -b by ring, ← this]
        congr 1; push_cast; simp; ring
    · by_cases hlt : (2 * c).natAbs < d.natAbs
      · by_cases hs : (d + 4 * c).natAbs < d.natAbs
        · rw [good_T h]
          exact ih _ _ _ _ (by linear_combination h) (by omega)
        · have h2 : a * (d - 4 * c) - 4 * (b - a) * c = 1 := by linear_combination h
          have := (good_T h2).1 (ih _ _ _ _ h2 (by omega))
          simpa using this
      · by_cases hs : (2 * (c + d)).natAbs < (2 * c).natAbs
        · rw [good_U h]
          exact ih _ _ _ _ (by linear_combination h) (by omega)
        · have h2 : (a - 4 * b) * d - 4 * b * (c - d) = 1 := by linear_combination h
          have := (good_U h2).1 (ih _ _ _ _ h2 (by omega))
          simpa using this

lemma F_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hg : g ∈ CongruenceSubgroup.Gamma 48) (τ : ℍ) :
    F ((g • τ : ℍ) : ℂ) = F τ := by
  rw [CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨-, hb, hc, -⟩ := hg
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).1 hb
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).1 hc
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have h : g 0 0 * g 1 1 - 4 * (24 * b) * (24 * c) = 1 := by
    rw [hb, hc] at hdet; push_cast at hdet; linarith
  have := good_all _ _ _ _ _ h le_rfl τ τ.2
  have e : (24 : ℤ) ∣ ph (g 0 0) (24 * b) (24 * c) (g 1 1) - 0 :=
    ⟨-(g 0 0 + g 1 1) * c + b * g 1 1 * (4 * (24 * c) ^ 2 - 1) + 3 * c * g 1 1, by unfold ph; ring⟩
  rw [zt_congr e, show zt 0 = 1 by simp [zt], one_mul] at this
  rw [← this, UpperHalfPlane.coe_specialLinearGroup_apply]
  congr 1
  simp only [algebraMap_int_eq, eq_intCast]
  rw [hb, hc]; push_cast; congr 1 <;> ring

/-! growth -/

lemma O_bound {x : ℂ} (hx : ‖x‖ < 1) : ‖O x‖ ≤ Real.exp (1 / (1 - ‖x‖)) := by
  have h := (mulO hx).hasProd.tendsto_prod_nat.norm
  refine le_of_tendsto h (Eventually.of_forall fun N => ?_)
  have hg := summable_geometric_of_lt_one (norm_nonneg x) hx
  calc ‖∏ n ∈ Finset.range N, (1 + x ^ (2 * n + 1))‖ = ∏ n ∈ Finset.range N, ‖1 + x ^ (2 * n + 1)‖ := norm_prod _ _
    _ ≤ ∏ n ∈ Finset.range N, Real.exp (‖x‖ ^ n) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => ?_
        have h1 : ‖1 + x ^ (2 * n + 1)‖ ≤ 1 + ‖x‖ ^ (2 * n + 1) := by
          simpa using norm_add_le (1 : ℂ) (x ^ (2 * n + 1))
        have h2 : ‖x‖ ^ (2 * n + 1) ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)
        have h3 := Real.add_one_le_exp (‖x‖ ^ n)
        linarith
    _ = Real.exp (∑ n ∈ Finset.range N, ‖x‖ ^ n) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        rw [one_div, ← tsum_geometric_of_lt_one (norm_nonneg x) hx]
        exact Real.exp_le_exp.2 (hg.sum_le_tsum _ fun _ _ => by positivity)

lemma F_bound {z : ℂ} (hz : 0 < z.im) : ‖F z‖ ≤ Real.exp (z.im + 1 + 1 / z.im) := by
  have h1 := O_bound (X_lt hz)
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have h2 : 1 / (1 - ‖X z‖) ≤ 1 + 1 / z.im := by
    rw [X_norm, Real.exp_neg]
    have h3 : 1 + z.im ≤ Real.exp (Real.pi * z.im) := by
      have := Real.add_one_le_exp (Real.pi * z.im); nlinarith
    have h4 : 1 - (Real.exp (Real.pi * z.im))⁻¹ ≥ 1 - (1 + z.im)⁻¹ := by
      have := inv_anti₀ (by linarith : 0 < 1 + z.im) h3; linarith
    have h5 : 1 - (1 + z.im)⁻¹ = z.im / (1 + z.im) := by field_simp; ring
    rw [h5] at h4
    calc 1 / (1 - (Real.exp (Real.pi * z.im))⁻¹) ≤ 1 / (z.im / (1 + z.im)) :=
          one_div_le_one_div_of_le (by positivity) h4
      _ = _ := by field_simp; ring
  have h3 : ‖cexp (-(Real.pi * I * z / 24))‖ ≤ Real.exp z.im := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(Real.pi * I * z / 24) : ℂ).re = Real.pi * z.im / 24 := by
      rw [show (-(Real.pi * I * z / 24) : ℂ) = ((-Real.pi / 24 : ℝ) : ℂ) * (I * z) by push_cast; ring, Complex.re_ofReal_mul]
      simp; ring
    rw [this]; nlinarith
  rw [F, norm_mul, add_assoc, Real.exp_add]
  exact mul_le_mul h3 (h1.trans (Real.exp_le_exp.2 h2)) (norm_nonneg _) (Real.exp_pos _).le

def Inv48 (f : ℂ → ℂ) : Prop :=
  ∀ g ∈ CongruenceSubgroup.Gamma 48, ∀ τ : ℍ, f ((g • τ : ℍ) : ℂ) = f τ

def Bd (f : ℂ → ℂ) : Prop :=
  ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℍ, 1 ≤ τ.im →
    ‖f ((g • τ : ℍ) : ℂ)‖ ≤ Real.exp (M * τ.im)

lemma F_inv : Inv48 F := F_smul

lemma T_mem (k : ℤ) : ModularGroup.T ^ (48 * k) ∈ CongruenceSubgroup.Gamma 48 := by
  rw [CongruenceSubgroup.Gamma_mem]
  have h := ModularGroup.coe_T_zpow (48 * k)
  have h48 : (48 : ZMod 48) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h]; simp
  · rw [h]; simp [h48]
  · rw [h]; simp
  · rw [h]; simp

lemma F_bd : Bd F := by
  intro g
  set c : ℝ := ((g 1 0 : ℤ) : ℝ) with hc
  set d : ℝ := ((g 1 1 : ℤ) : ℝ) with hd
  refine ⟨2 + (2 * c ^ 2 * 48 ^ 2 + 2 * d ^ 2 + c ^ 2), by positivity, fun τ hτ => ?_⟩
  -- reduce the real part
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |(ModularGroup.T ^ (48 * k) • τ : ℍ).re| ≤ 48 := by
    refine ⟨-⌊τ.re / 48⌋, ?_⟩
    rw [ModularGroup.re_T_zpow_smul]
    have h1 := Int.floor_le (τ.re / 48); have h2 := Int.lt_floor_add_one (τ.re / 48)
    push_cast
    rw [abs_le]; constructor <;> linarith
  set w : ℍ := ModularGroup.T ^ (48 * k) • τ with hw
  have him : w.im = τ.im := ModularGroup.im_T_zpow_smul _ _
  have e : F ((g • τ : ℍ) : ℂ) = F ((g • w : ℍ) : ℂ) := by
    have hm := (CongruenceSubgroup.Gamma_normal 48).conj_mem _ (T_mem k) g
    have := F_inv _ hm (g • τ)
    rw [← this]; congr 2
    rw [hw, mul_smul, mul_smul, inv_smul_smul]
  rw [e]
  have hY : 1 ≤ w.im := by rw [him]; exact hτ
  rw [← him]
  set Y := w.im
  have hN : Complex.normSq (UpperHalfPlane.denom g w) = (c * w.re + d) ^ 2 + (c * Y) ^ 2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [hc, hd, Y]; ring
  have hy : ((g • w : ℍ) : ℂ).im = Y / ((c * w.re + d) ^ 2 + (c * Y) ^ 2) := by
    rw [← hN]; exact ModularGroup.im_smul_eq_div_normSq g w
  set N := (c * w.re + d) ^ 2 + (c * Y) ^ 2 with hNd
  have hN1 : 1 ≤ N := by
    by_cases h0 : g 1 0 = 0
    · have hdet := g.det_coe
      rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
      have hd0 : g 1 1 ≠ 0 := by rintro h; simp [h] at hdet
      have h1 : (1 : ℤ) ≤ (g 1 1) ^ 2 := by have := sq_pos_of_ne_zero hd0; omega
      have h2 : (1 : ℝ) ≤ d ^ 2 := by rw [hd]; exact_mod_cast h1
      have h3 : c = 0 := by rw [hc, h0]; simp
      rw [hNd, h3]; nlinarith
    · have h1 : (1 : ℤ) ≤ (g 1 0) ^ 2 := by have := sq_pos_of_ne_zero h0; omega
      have h2 : (1 : ℝ) ≤ c ^ 2 := by rw [hc]; exact_mod_cast h1
      have h3 : 1 ≤ Y ^ 2 := by nlinarith
      rw [hNd]; nlinarith [sq_nonneg (c * w.re + d)]
  have hN2 : N ≤ (2 * c ^ 2 * 48 ^ 2 + 2 * d ^ 2 + c ^ 2) * Y * Y := by
    have h1 : w.re ^ 2 ≤ 48 ^ 2 := sq_le_sq' (abs_le.1 hk).1 (abs_le.1 hk).2
    have h2 : (c * w.re + d) ^ 2 ≤ 2 * c ^ 2 * 48 ^ 2 + 2 * d ^ 2 := by
      nlinarith [sq_nonneg (c * w.re - d), mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]
    have h3 : 1 ≤ Y * Y := by nlinarith
    have h4 : (0 : ℝ) ≤ 2 * c ^ 2 * 48 ^ 2 + 2 * d ^ 2 := by positivity
    rw [hNd]; nlinarith
  have hYN : 0 < Y / N := by positivity
  refine (F_bound (by rw [hy]; exact hYN)).trans (Real.exp_le_exp.2 ?_)
  rw [hy]
  have b1 : Y / N ≤ Y := div_le_self (by linarith) hN1
  have b2 : 1 / (Y / N) ≤ (2 * c ^ 2 * 48 ^ 2 + 2 * d ^ 2 + c ^ 2) * Y := by
    rw [one_div_div, div_le_iff₀ (by linarith)]; exact hN2
  linarith

lemma coe_T (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
  have := ModularGroup.coe_T_zpow_smul_eq (z := τ) (n := 1)
  simpa using this

lemma F1_inv : Inv48 (fun z => F (z + 1)) := by
  intro g hg τ
  have hm := (CongruenceSubgroup.Gamma_normal 48).conj_mem _ hg ModularGroup.T
  have := F_inv _ hm (ModularGroup.T • τ)
  simp only
  rw [← coe_T, ← coe_T, ← this, mul_smul, mul_smul, inv_smul_smul]

lemma F1_bd : Bd (fun z => F (z + 1)) := by
  intro g
  obtain ⟨M, h0, h⟩ := F_bd (ModularGroup.T * g)
  refine ⟨M, h0, fun τ hτ => ?_⟩
  have := h τ hτ
  rwa [mul_smul, coe_T] at this

lemma F_diff : DifferentiableOn ℂ F {z | 0 < z.im} := by
  have h : DifferentiableOn ℂ (fun z => ModularForm.eta z ^ 2 / (ModularForm.eta (z / 2) * ModularForm.eta (2 * z)))
      {z : ℂ | 0 < z.im} := by
    intro z hz
    have h2 : 0 < (2 * z).im := by simpa using hz
    have h1 : 0 < (z / 2).im := by simpa using hz
    have d0 := differentiableAt_eta_of_mem_upperHalfPlaneSet (z := z) hz
    have d1 : DifferentiableAt ℂ (fun z : ℂ => ModularForm.eta (z / 2)) z :=
      (differentiableAt_eta_of_mem_upperHalfPlaneSet h1).comp z (f := fun z : ℂ => z / 2) (by fun_prop)
    have d2 : DifferentiableAt ℂ (fun z : ℂ => ModularForm.eta (2 * z)) z :=
      (differentiableAt_eta_of_mem_upperHalfPlaneSet h2).comp z (f := fun z : ℂ => 2 * z) (by fun_prop)
    exact ((d0.pow 2).div (d1.mul d2) (mul_ne_zero (eta_ne_zero h1) (eta_ne_zero h2))).differentiableWithinAt
  exact h.congr fun z hz => F_eta hz

/-! one variable series -/

noncomputable def tm (z : ℂ) (n : ℕ) : ℂ := X z ^ (n ^ 2) / qPoch z n

lemma qPoch_eq (z : ℂ) (n : ℕ) : qPoch z n = ∏ i ∈ Finset.range n, (1 - (X z ^ 2) ^ (i + 1)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [X, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 2; push_cast; ring

lemma sq_choose (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; nlinarith

lemma tm_eq (z : ℂ) (n : ℕ) : tm z n = X z ^ n * cf (X z ^ 2) n := by
  rw [tm, cf, qPoch_eq, ← mul_div_assoc, ← pow_mul, ← pow_add, ← sq_choose]

lemma X_ne (z : ℂ) : X z ≠ 0 := Complex.exp_ne_zero _

lemma tm_summable {z : ℂ} (hz : 0 < z.im) : Summable fun n => ‖tm z n‖ := by
  simp only [tm_eq]
  exact cf_summable (sq_lt (X_lt hz)) (pow_ne_zero _ (X_ne z)) _ (X_ne z)

lemma tm_sum {z : ℂ} (hz : 0 < z.im) : ∑' n, tm z n = O (X z) := by
  simp only [tm_eq]
  rw [euler (sq_lt (X_lt hz)) (pow_ne_zero _ (X_ne z)) _ (X_ne z)]
  exact tprod_congr fun n => by ring

lemma X_add_one (z : ℂ) : X (z + 1) = -X z := by
  unfold X; rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma tm_add_one (z : ℂ) (n : ℕ) : tm (z + 1) n = (-1) ^ n * tm z n := by
  rw [tm, tm, qPoch_eq, qPoch_eq, X_add_one, neg_sq, neg_pow, sq n, pow_mul (-1 : ℂ) n n]
  have : ((-1 : ℂ) ^ n) ^ n = (-1) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_pow]
    · rw [h.neg_one_pow, h.neg_one_pow]
  rw [this]; ring

noncomputable def gg (s : ℤ) (z : ℂ) (n : ℕ) : ℂ := if (n : ℤ) % 2 = s % 2 then tm z n else 0

lemma gg_summable (s : ℤ) {z : ℂ} (hz : 0 < z.im) : Summable fun n => ‖gg s z n‖ := by
  refine (tm_summable hz).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  unfold gg; split_ifs <;> simp

noncomputable def W (s : ℤ) (z : ℂ) : ℂ :=
  (F z + (-1) ^ (s % 2).toNat * cexp (Real.pi * I / 24) * F (z + 1)) / 2

lemma W_eq (s : ℤ) {z : ℂ} (hz : 0 < z.im) :
    cexp (-(Real.pi * I * z / 24)) * ∑' n, gg s z n = W s z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have h1 : ∀ n, gg s z n = (tm z n + (-1) ^ (s % 2).toNat * tm (z + 1) n) / 2 := fun n => by
    rw [tm_add_one]; unfold gg
    rcases Int.emod_two_eq_zero_or_one s with h | h <;> rcases Nat.even_or_odd n with h' | h'
    · rw [if_pos (by rw [h]; obtain ⟨k, rfl⟩ := h'; omega), h, h'.neg_one_pow]; simp
    · rw [if_neg (by rw [h]; obtain ⟨k, rfl⟩ := h'; omega), h, h'.neg_one_pow]; simp
    · rw [if_neg (by rw [h]; obtain ⟨k, rfl⟩ := h'; omega), h, h'.neg_one_pow]; simp
    · rw [if_pos (by rw [h]; obtain ⟨k, rfl⟩ := h'; omega), h, h'.neg_one_pow]; simp
  have s1 := (tm_summable hz).of_norm; have s2 := (tm_summable hz1).of_norm
  rw [tsum_congr h1, tsum_div_const, s1.tsum_add (s2.mul_left _), tsum_mul_left, tm_sum hz, tm_sum hz1]
  unfold W F
  have : cexp (-(Real.pi * I * z / 24)) = cexp (Real.pi * I / 24) * cexp (-(Real.pi * I * (z + 1) / 24)) := by
    rw [← Complex.exp_add]; congr 1; ring
  nth_rw 1 [mul_div_assoc', mul_add]
  congr 2
  rw [this]; ring

lemma W_inv (s : ℤ) : Inv48 (W s) := fun g hg τ => by
  have h1 := F_inv g hg τ; have h2 := F1_inv g hg τ
  simp only at h2
  unfold W; rw [h1, h2]

lemma W_bd (s : ℤ) : Bd (W s) := fun g => by
  obtain ⟨M, h0, h⟩ := F_bd g; obtain ⟨M', h0', h'⟩ := F1_bd g
  refine ⟨max M M', le_max_of_le_left h0, fun τ hτ => ?_⟩
  have a1 := h τ hτ; have a2 := h' τ hτ
  have b1 : Real.exp (M * τ.im) ≤ Real.exp (max M M' * τ.im) := by gcongr; exact le_max_left _ _
  have b2 : Real.exp (M' * τ.im) ≤ Real.exp (max M M' * τ.im) := by gcongr; exact le_max_right _ _
  have hn : ‖(-1 : ℂ) ^ (s % 2).toNat * cexp (Real.pi * I / 24)‖ = 1 := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]; simp
  unfold W
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hn, one_mul]
  simp only at a2
  linarith

lemma W_diff (s : ℤ) : DifferentiableOn ℂ (W s) {z | 0 < z.im} := by
  have h1 : DifferentiableOn ℂ (fun z => F (z + 1)) {z | 0 < z.im} :=
    F_diff.comp (by fun_prop) fun z hz => by simpa using hz
  exact (F_diff.add (h1.const_mul _)).div_const 2

/-! products of series -/

lemma pi_tsum : ∀ (r : ℕ) (f : Fin r → ℕ → ℂ), (∀ a, Summable fun n => ‖f a n‖) →
    (Summable fun m : Fin r → ℕ => ‖∏ a, f a (m a)‖) ∧
      ∑' m : Fin r → ℕ, ∏ a, f a (m a) = ∏ a, ∑' n, f a n := by
  intro r
  induction r with
  | zero => intro f _; exact ⟨Summable.of_finite, by simp⟩
  | succ r ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun a => f a.succ) fun a => hf a.succ
    have e : ∀ x : ℕ × (Fin r → ℕ), ∏ a, f a ((Fin.consEquiv fun _ => ℕ) x a) = f 0 x.1 * ∏ a : Fin r, f a.succ (x.2 a) :=
      fun x => by rw [Fin.prod_univ_succ]; simp [Fin.consEquiv]
    constructor
    · rw [← (Fin.consEquiv fun _ : Fin (r + 1) => ℕ).summable_iff]
      refine (Summable.mul_norm (hf 0) h1).congr fun x => ?_
      simp only [Function.comp]; rw [e]
    · rw [← (Fin.consEquiv fun _ : Fin (r + 1) => ℕ).tsum_eq, tsum_congr e, Fin.prod_univ_succ, ← h2]
      exact (tsum_mul_tsum_of_summable_norm (hf 0) h1).symm

/-! the partition series -/

lemma atOne_datum {r : ℕ} (p : Fin r → ℕ) : atOne (datum p) = Matrix.diagonal fun _ => 2 := by
  ext i j
  unfold atOne datum
  rw [Matrix.map_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

abbrev D2 (r : ℕ) : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun _ => 2

lemma same {r : ℕ} {h x : (Fin r → ℤ) × (Fin r → ℚ)} : SameClass (D2 r) (D2 r) x h ↔
    ∃ n : Fin r → ℤ, (∀ a, x.1 a = h.1 a + 2 * n a) ∧ ∀ a, x.2 a = h.2 a + 2 * n a := by
  simp [SameClass, D2, Matrix.mulVec_diagonal]

section
variable {r : ℕ} {h : (Fin r → ℤ) × (Fin r → ℚ)}

lemma h_eq (hh : h ∈ pairs (D2 r) (D2 r)) (a : Fin r) : h.2 a = h.1 a := by
  have := congrFun hh a
  simp only [D2, Matrix.diagonal_map (Int.cast_zero), Matrix.mulVec_diagonal] at this
  push_cast at this; linarith

def em (x : ClassElt (D2 r) (D2 r) h) : Fin r → ℕ := fun a => (x.1.1 a).toNat

lemma em_cast (x : ClassElt (D2 r) (D2 r) h) (a : Fin r) : ((em x a : ℕ) : ℤ) = x.1.1 a :=
  Int.toNat_of_nonneg (x.2.2 a)

lemma x_eq (hh : h ∈ pairs (D2 r) (D2 r)) (x : ClassElt (D2 r) (D2 r) h) (a : Fin r) : x.1.2 a = x.1.1 a := by
  obtain ⟨n, h1, h2⟩ := same.1 x.2.1
  rw [h1, h2, h_eq hh]; push_cast; ring

lemma em_inj (hh : h ∈ pairs (D2 r) (D2 r)) : Function.Injective (em (h := h)) := by
  intro x y hxy
  have h1 : x.1.1 = y.1.1 := by
    ext a; rw [← em_cast, ← em_cast, hxy]
  apply Subtype.ext
  refine Prod.ext h1 ?_
  ext a; rw [x_eq hh, x_eq hh, h1]

lemma term_eq (hh : h ∈ pairs (D2 r) (D2 r)) (z : ℂ) (x : ClassElt (D2 r) (D2 r) h) :
    partitionTerm z x.1 = ∏ a, gg (h.1 a) z (em x a) := by
  have h1 : ∀ a, gg (h.1 a) z (em x a) = tm z (em x a) := fun a => by
    unfold gg; rw [if_pos]
    obtain ⟨n, h1, -⟩ := same.1 x.2.1
    rw [em_cast, h1]; omega
  rw [Finset.prod_congr rfl fun a _ => h1 a]
  unfold tm partitionTerm
  rw [Finset.prod_div_distrib]
  congr 1
  simp only [X]
  simp_rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum]; congr 1
  have h2 : ∀ a, (x.1.1 a : ℚ) * x.1.2 a = (em x a : ℚ) ^ 2 := fun a => by
    rw [x_eq hh, ← em_cast]; push_cast; ring
  simp_rw [h2]
  push_cast
  rw [← Finset.sum_mul]; ring

lemma supp (hh : h ∈ pairs (D2 r) (D2 r)) (z : ℂ) :
    Function.support (fun m : Fin r → ℕ => ∏ a, gg (h.1 a) z (m a)) ⊆ Set.range (em (h := h)) := by
  intro m hm
  have h1 : ∀ a, (m a : ℤ) % 2 = h.1 a % 2 := fun a => by
    by_contra hne
    exact hm (Finset.prod_eq_zero (Finset.mem_univ a) (if_neg hne))
  refine ⟨⟨(fun a => m a, fun a => m a), same.2 ⟨fun a => ((m a : ℤ) - h.1 a) / 2, fun a => ?_, fun a => ?_⟩, fun a => by simp⟩, ?_⟩
  · have := h1 a; simp only; omega
  · have h2 := h1 a
    have h3 : (m a : ℤ) = h.1 a + 2 * (((m a : ℤ) - h.1 a) / 2) := by omega
    rw [h_eq hh]; simp only; exact_mod_cast h3
  · ext a; simp [em]

lemma series (hh : h ∈ pairs (D2 r) (D2 r)) {z : ℂ} (hz : 0 < z.im) :
    (Summable fun x : ClassElt (D2 r) (D2 r) h => ‖partitionTerm z x.1‖) ∧
      normalizedSeries (D2 r) (D2 r) h z = ∏ a, W (h.1 a) z := by
  obtain ⟨h1, h2⟩ := pi_tsum r (fun a => gg (h.1 a) z) fun a => gg_summable _ hz
  constructor
  · refine (h1.comp_injective (em_inj hh)).congr fun x => ?_
    simp only [Function.comp]; rw [term_eq hh]
  · unfold normalizedSeries partitionSeries
    rw [tsum_congr (term_eq hh z), (em_inj hh).tsum_eq (f := fun m => ∏ a, gg (h.1 a) z (m a)) (supp hh z), h2,
      Finset.prod_congr rfl fun a _ => (W_eq (h.1 a) hz).symm, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1; ring

lemma prod_bd (s : Fin r → ℤ) : Bd (fun z => ∏ a, W (s a) z) := fun g => by
  choose M h0 hM using fun a => W_bd (s a) g
  refine ⟨∑ a, M a, Finset.sum_nonneg fun a _ => h0 a, fun τ hτ => ?_⟩
  simp only
  rw [norm_prod, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => hM a τ hτ

end

end WeberNahm

open WeberNahm OMA.S_arxiv_1912_05710_c2 UpperHalfPlane in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710_c2.main := by
  intro r p _ h hh
  rw [atOne_datum] at hh ⊢
  refine ⟨fun z hz => (series hh hz).1, ?_, fun g hg τ => ?_, fun g => ?_⟩
  · have : DifferentiableOn ℂ (fun z => ∏ a, W (h.1 a) z) {z | 0 < z.im} :=
      DifferentiableOn.fun_finsetProd fun a _ => W_diff _
    exact this.congr fun z hz => (series hh hz).2
  · rw [(series hh (g • τ : ℍ).2).2, (series hh τ.2).2]
    exact Finset.prod_congr rfl fun a _ => W_inv _ g hg τ
  · obtain ⟨M, -, hM⟩ := prod_bd h.1 g
    refine ⟨M, Asymptotics.IsBigO.of_bound 1 ?_⟩
    filter_upwards [(Filter.eventually_ge_atTop 1).comap UpperHalfPlane.im] with τ hτ
    rw [(series hh (g • τ : ℍ).2).2, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hM τ hτ

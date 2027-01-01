import OMAStatements.S_arxiv_2012_02244_c2
import Mathlib


open OMA.S_arxiv_2012_02244_c2

namespace Toda
open Filter Topology

theorem bond_succ {n : ℕ} (c : ℝ) (q : Fin (n + 1) → ℝ) (i : Fin n) :
    bond n c q (i + 1) = Real.exp (q i.castSucc - q i.succ) := by
  rw [bond, dif_pos ⟨Nat.succ_pos _, i.2⟩]; rfl

theorem bond_zero {n : ℕ} (c : ℝ) (q : Fin (n + 1) → ℝ) : bond n c q 0 = -c := by
  simp [bond]

theorem bond_last {n : ℕ} (c : ℝ) (q : Fin (n + 1) → ℝ) : bond n c q (n + 1) = -c := by
  simp [bond]

/-- a constant function from a zero derivative -/
theorem const_of {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0

theorem phi_lower {c : ℝ} (hc : c < 0) : ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ, -c * |u| - D ≤ Real.exp u + c * u := by
  refine ⟨-c * 2 * |1 - Real.log (2 * -c)|, by have := abs_nonneg (1 - Real.log (2 * -c)); nlinarith, fun u => ?_⟩
  have ha : 0 < 2 * -c := by linarith
  have h1 := Real.add_one_le_exp (u - Real.log (2 * -c))
  rw [Real.exp_sub, Real.exp_log ha, le_div_iff₀ ha] at h1
  have h2 := neg_abs_le (1 - Real.log (2 * -c))
  have h3 := abs_nonneg (1 - Real.log (2 * -c))
  have h4 := Real.exp_pos u
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

theorem phi_min {c : ℝ} (hc : c < 0) (u : ℝ) :
    Real.exp (Real.log (-c)) + c * Real.log (-c) ≤ Real.exp u + c * u ∧
    (Real.exp u + c * u = Real.exp (Real.log (-c)) + c * Real.log (-c) → u = Real.log (-c)) := by
  have ha : 0 < -c := by linarith
  have e : Real.exp u = -c * Real.exp (u - Real.log (-c)) := by
    rw [Real.exp_sub, Real.exp_log ha, mul_div_cancel₀ _ ha.ne']
  rw [Real.exp_log ha]
  constructor
  · have h1 := Real.add_one_le_exp (u - Real.log (-c))
    rw [e]; nlinarith
  · intro h
    by_contra hne
    have h1 := Real.add_one_lt_exp (sub_ne_zero.2 hne)
    rw [e] at h; nlinarith

section
variable {n : ℕ} {c : ℝ} {q p : ℝ → Fin (n + 1) → ℝ}

noncomputable def En (c : ℝ) (q p : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2) * ∑ i, p i ^ 2 + ∑ i : Fin n, (Real.exp (q i.castSucc - q i.succ) + c * (q i.castSucc - q i.succ))

theorem sum_shift (x : Fin (n + 1) → ℝ) (T : ℕ → ℝ) : ∑ i, x i * (T i - T (i + 1)) =
    x 0 * T 0 - x (Fin.last n) * T (n + 1) - ∑ i : Fin n, T (i + 1) * (x i.castSucc - x i.succ) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => x i * T (i + 1))]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_congr rfl fun (i : Fin n) _ => mul_comm (T (i + 1)) (x i.castSucc),
    Finset.sum_congr rfl fun (i : Fin n) _ => mul_comm (T (i + 1)) (x i.succ)]
  ring

theorem tele (x : Fin (n + 1) → ℝ) : ∑ i : Fin n, (x i.castSucc - x i.succ) = x 0 - x (Fin.last n) := by
  have h1 := Fin.sum_univ_succ x
  have h2 := Fin.sum_univ_castSucc x
  rw [Finset.sum_sub_distrib]; linarith

theorem energy (h : IsSolution n c q p) (t : ℝ) : En c (q t) (p t) = En c (q 0) (p 0) := by
  refine const_of (f := fun t => En c (q t) (p t)) (fun t => ?_) t
  have h1 : HasDerivAt (fun t => (1 / 2) * ∑ i, p t i ^ 2) ((1 / 2) * ∑ i, (((2 : ℕ) : ℝ) * p t i ^ (2 - 1) *
      (bond n c (q t) i - bond n c (q t) (i + 1)))) t :=
    (HasDerivAt.fun_sum fun i _ => (h.2 t i).fun_pow 2).const_mul _
  have h2 : HasDerivAt (fun t => ∑ i : Fin n, (Real.exp (q t i.castSucc - q t i.succ) +
      c * (q t i.castSucc - q t i.succ))) (∑ i : Fin n, (Real.exp (q t i.castSucc - q t i.succ) *
        (p t i.castSucc - p t i.succ) + c * (p t i.castSucc - p t i.succ))) t :=
    HasDerivAt.fun_sum fun i _ => (((h.1 t _).sub (h.1 t _)).exp).add (((h.1 t _).sub (h.1 t _)).const_mul c)
  refine (h1.add h2).congr_deriv ?_
  have e1 : (1 / 2 : ℝ) * ∑ i, (((2 : ℕ) : ℝ) * p t i ^ (2 - 1) * (bond n c (q t) i - bond n c (q t) (i + 1))) =
      ∑ i, p t i * (bond n c (q t) i - bond n c (q t) (i + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  rw [e1, sum_shift, bond_zero, bond_last, Finset.sum_add_distrib, ← Finset.mul_sum, tele]
  simp only [bond_succ]
  ring

theorem momentum (h : IsSolution n c q p) (t : ℝ) : ∑ i, p t i = ∑ i, p 0 i := by
  refine const_of (f := fun t => ∑ i, p t i) (fun t => ?_) t
  refine (HasDerivAt.fun_sum fun i _ => h.2 t i).congr_deriv ?_
  have := sum_shift (fun _ : Fin (n + 1) => (1 : ℝ)) (bond n c (q t))
  simp only [one_mul, sub_self, mul_zero, Finset.sum_const_zero, bond_zero, bond_last] at this
  rw [this]

theorem center (h : IsSolution n c q p) (t : ℝ) : ∑ i, q t i = ∑ i, q 0 i + t * ∑ i, p 0 i := by
  have := const_of (f := fun t => ∑ i, q t i - t * ∑ i, p 0 i) (fun t => by
    refine ((HasDerivAt.fun_sum fun i _ => h.1 t i).sub ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
    rw [momentum h]; ring) t
  simp only [zero_mul, sub_zero] at this
  linarith

theorem bounds (hc : c < 0) (h : IsSolution n c q p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, (∀ i, |p t i| ≤ B) ∧ ∀ i j, |q t i - q t j| ≤ B := by
  obtain ⟨D, hD, hphi⟩ := phi_lower hc
  have ha : 0 < -c := by linarith
  set F := En c (q 0) (p 0) + n * D
  have hsplit : ∀ t, (1 / 2) * ∑ i, p t i ^ 2 + ∑ i : Fin n, -c * |q t i.castSucc - q t i.succ| ≤ F := by
    intro t
    have h1 : ∑ i : Fin n, (-c * |q t i.castSucc - q t i.succ| - D) ≤ ∑ i : Fin n,
        (Real.exp (q t i.castSucc - q t i.succ) + c * (q t i.castSucc - q t i.succ)) :=
      Finset.sum_le_sum fun i _ => hphi _
    rw [Finset.sum_sub_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := energy h t
    simp only [En] at h2
    simp only [F, En]
    linarith
  have hp2 : ∀ t i, p t i ^ 2 ≤ 2 * F := by
    intro t i
    have h1 := Finset.single_le_sum (f := fun i => p t i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i : Fin n, -c * |q t i.castSucc - q t i.succ| :=
      Finset.sum_nonneg fun i _ => mul_nonneg ha.le (abs_nonneg _)
    have := hsplit t
    linarith
  have hF : 0 ≤ F := by nlinarith [hp2 0 0, sq_nonneg (p 0 0)]
  have hsum : ∀ t, ∑ i : Fin n, |q t i.castSucc - q t i.succ| ≤ F / -c := by
    intro t
    rw [le_div_iff₀ ha, mul_comm, Finset.mul_sum]
    have h1 : 0 ≤ ∑ i, p t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [hsplit t]
  have hq0 : ∀ t i, |q t i - q t 0| ≤ n * (F / -c) := by
    intro t i
    have h1 : ∀ k : Fin (n + 1), |q t k - q t 0| ≤ (k : ℕ) * (F / -c) := by
      intro k
      induction k using Fin.induction with
      | zero => simp
      | succ k ih =>
        have h2 := (Finset.single_le_sum (f := fun i : Fin n => |q t i.castSucc - q t i.succ|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ k)).trans (hsum t)
        have h3 := abs_sub_le (q t k.succ) (q t k.castSucc) (q t 0)
        rw [abs_sub_comm (q t k.succ) (q t k.castSucc)] at h3
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        push_cast
        linarith
    refine (h1 i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hX : 0 ≤ (n : ℝ) * (F / -c) := by positivity
  refine ⟨(2 * F + 1) + 2 * (n * (F / -c)), by positivity, fun t => ⟨fun i => ?_, fun i j => ?_⟩⟩
  · have h1 := hp2 t i
    have : |p t i| ≤ 2 * F + 1 := by
      rw [abs_le]; constructor <;> nlinarith
    linarith
  · have h1 := abs_sub_le (q t i) (q t 0) (q t j)
    rw [abs_sub_comm (q t 0)] at h1
    linarith [hq0 t i, hq0 t j]

theorem div_tendsto {f : ℝ → ℝ} {v K : ℝ} (h : ∀ t, |f t - t * v| ≤ K) :
    Tendsto (fun t => f t / t) atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK : Tendsto (fun t : ℝ => K / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hK
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, show f t / t - v = (f t - t * v) / t by field_simp, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (h t) ht.le

theorem velocity (hc : c < 0) (h : IsSolution n c q p) (i : Fin (n + 1)) :
    Tendsto (fun t => q t i / t) atTop (𝓝 ((∑ k, p 0 k) / (n + 1))) := by
  obtain ⟨B, hB0, hB⟩ := bounds hc h
  refine div_tendsto (K := B + |∑ k, q 0 k| / (n + 1)) fun t => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : ((n : ℝ) + 1) * q t i - ∑ k, q t k = ∑ k, (q t i - q t k) := by
    rw [Finset.sum_sub_distrib]; simp
  have h2 : |∑ k, (q t i - q t k)| ≤ (n + 1) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (hB t).2 i k).trans ?_)
    simp
  have h3 : q t i - t * ((∑ k, p 0 k) / (n + 1)) = (∑ k, (q t i - q t k)) / (n + 1) + (∑ k, q 0 k) / (n + 1) := by
    rw [← h1, center h t]; field_simp; ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hn]
  have : |∑ k, (q t i - q t k)| / (n + 1) ≤ B := by rw [div_le_iff₀ hn]; linarith
  linarith

theorem bond_cont (h : IsSolution n c q p) (j : ℕ) : Continuous fun t => bond n c (q t) j := by
  have hq : ∀ i, Continuous fun t => q t i := fun i =>
    continuous_iff_continuousAt.2 fun t => (h.1 t i).continuousAt
  unfold bond
  split_ifs
  · exact Real.continuous_exp.comp ((hq _).sub (hq _))
  · exact continuous_const

theorem averages (hc : c < 0) (h : IsSolution n c q p) (i : Fin n) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t, Real.exp (q s i.castSucc - q s i.succ)) / t) atTop (𝓝 (-c)) := by
  obtain ⟨B, hB0, hB⟩ := bounds hc h
  have key : ∀ k : ℕ, k ≤ n → ∀ t, |(∫ s in (0 : ℝ)..t, bond n c (q s) k) - t * -c| ≤ k * (2 * B) := by
    intro k
    induction k with
    | zero => intro _ t; simp [bond_zero]
    | succ k ih =>
      intro hk t
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => h.2 s ⟨k, by omega⟩)
        (((bond_cont h k).sub (bond_cont h (k + 1))).intervalIntegrable 0 t)
      simp only [Pi.sub_apply] at h1
      rw [intervalIntegral.integral_sub ((bond_cont h k).intervalIntegrable 0 t)
        ((bond_cont h (k + 1)).intervalIntegrable 0 t)] at h1
      have h2 := ih (by omega) t
      have h3 := (hB t).1 ⟨k, by omega⟩
      have h4 := (hB 0).1 ⟨k, by omega⟩
      rw [abs_le] at *
      push_cast
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have := div_tendsto (key (i + 1) i.2)
  simpa only [bond_succ] using this

theorem lim_zero {f f' : ℝ → ℝ} {B d : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hB : ∀ t, |f t| ≤ B)
    (hd : Tendsto f' atTop (𝓝 d)) : d = 0 := by
  by_contra hne
  have hd0 : 0 < |d| := abs_pos.2 hne
  have h1 := (hd.abs.eventually_const_lt (half_lt_self hd0))
  obtain ⟨s, hs⟩ := eventually_atTop.1 h1
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set R := (4 * B + 2) / |d|
  have hR : 0 < R := by positivity
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f f' (show s < s + R by linarith)
    (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).continuousOn (fun t _ => hf t)
  have h2 := hs x hx.1.le
  rw [e, add_sub_cancel_left, abs_div, abs_of_pos hR, lt_div_iff₀ hR] at h2
  have h3 : |d| / 2 * R = 2 * B + 1 := by simp only [R]; field_simp; ring
  have h4 := abs_sub (f (s + R)) (f s)
  linarith [hB s, hB (s + R)]

theorem deriv_zero {f g g' : ℝ → ℝ} {l : ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hl : Tendsto f atTop (𝓝 l)) (hd : Tendsto g' atTop (𝓝 0)) : Tendsto g atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => f (t + 1) - f t) atTop (𝓝 0) := by
    simpa using (hl.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hl
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨a, ha⟩ := h1 (ε / 2) (by positivity)
  obtain ⟨b, hb⟩ := hd (ε / 2) (by positivity)
  refine ⟨max a b, fun t ht => ?_⟩
  have h2 := ha t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f g (show t < t + 1 by linarith)
    (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).continuousOn (fun t _ => hf t)
  obtain ⟨y, hy, e'⟩ := exists_hasDerivAt_eq_slope g g' hx.1
    (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).continuousOn (fun t _ => hg t)
  have h3 := hb y (((le_max_right _ _).trans ht).trans hy.1.le)
  rw [Real.dist_eq, sub_zero] at h3
  have hxt : 0 < x - t := by linarith [hx.1]
  rw [add_sub_cancel_left, div_one] at e
  rw [eq_div_iff hxt.ne'] at e'
  have h4 : |g x - g t| ≤ ε / 2 := by
    rw [← e', abs_mul, abs_of_pos hxt]
    have : x - t ≤ 1 := by linarith [hx.2]
    nlinarith [abs_nonneg (g' y)]
  rw [← e] at h2
  have := abs_sub_abs_le_abs_sub (g t) (g x)
  rw [abs_sub_comm] at this
  linarith

theorem rigid (hc : c < 0) (h : IsSolution n c q p)
    (hl : ∀ i : Fin n, ∃ l : ℝ, Tendsto (fun t => q t i.castSucc - q t i.succ) atTop (𝓝 l)) (t : ℝ) :
    (∀ i : Fin n, q t i.castSucc - q t i.succ = Real.log (-c)) ∧ ∀ i, p t i = (∑ k, p 0 k) / (n + 1) := by
  obtain ⟨B, hB0, hB⟩ := bounds hc h
  choose l hl using hl
  have ha : 0 < -c := by linarith
  have hbl : ∀ j ≤ n, Tendsto (fun t => bond n c (q t) j) atTop (𝓝 (-c)) := by
    intro j
    induction j with
    | zero => intro _; simp only [bond_zero]; exact tendsto_const_nhds
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : Tendsto (fun t => bond n c (q t) (j + 1)) atTop (𝓝 (Real.exp (l ⟨j, hj⟩))) := by
        have := (Real.continuous_exp.tendsto _).comp (hl ⟨j, hj⟩)
        refine this.congr fun t => ?_
        exact (bond_succ c (q t) ⟨j, hj⟩).symm
      have h3 := lim_zero (fun t => h.2 t ⟨j, by omega⟩) (fun t => (hB t).1 _) (h1.sub h2)
      rwa [← sub_eq_zero.1 h3] at h2
  have hbl' : ∀ j ≤ n + 1, Tendsto (fun t => bond n c (q t) j) atTop (𝓝 (-c)) := by
    intro j hj
    rcases Nat.lt_or_ge n j with h1 | h1
    · obtain rfl : j = n + 1 := by omega
      simp only [bond_last]; exact tendsto_const_nhds
    · exact hbl j h1
  have hll : ∀ i, l i = Real.log (-c) := by
    intro i
    have h1 := (Real.continuous_exp.tendsto _).comp (hl i)
    have h2 := hbl (i + 1) i.2
    simp only [bond_succ] at h2
    rw [← tendsto_nhds_unique h1 h2, Real.log_exp]
  have hpd : ∀ i : Fin (n + 1), Tendsto (fun t => bond n c (q t) i - bond n c (q t) (i + 1)) atTop (𝓝 0) := by
    intro i
    simpa using (hbl' i (by omega)).sub (hbl' (i + 1) (by omega))
  have hgap : ∀ i : Fin n, Tendsto (fun t => p t i.castSucc - p t i.succ) atTop (𝓝 0) := by
    intro i
    refine deriv_zero (fun t => (h.1 t i.castSucc).sub (h.1 t i.succ))
      (fun t => (h.2 t i.castSucc).sub (h.2 t i.succ)) (hl i) ?_
    simpa using (hpd i.castSucc).sub (hpd i.succ)
  have hp0 : ∀ i : Fin (n + 1), Tendsto (fun t => p t i - p t 0) atTop (𝓝 0) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := ih.sub (hgap i)
      rw [sub_zero] at this
      exact this.congr fun t => by ring
  set v := (∑ k, p 0 k) / (n + 1 : ℝ)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hv : ∀ t, ∑ k, p t k = (n + 1) * v := fun t => by
    rw [momentum h t]; simp only [v]; field_simp
  have hpv : ∀ i, Tendsto (fun t => p t i - v) atTop (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun t => (∑ k, ((p t i - p t 0) - (p t k - p t 0))) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun k _ => (hp0 i).sub (hp0 k)).div_const (n + 1 : ℝ)
      simpa using this
    refine h1.congr fun t => ?_
    have : ∑ k, ((p t i - p t 0) - (p t k - p t 0)) = (n + 1) * p t i - (n + 1) * v := by
      rw [← hv t]
      simp [Finset.sum_sub_distrib]
      try ring
    rw [this]; field_simp
  -- excess energy
  let m := Real.exp (Real.log (-c)) + c * Real.log (-c)
  let Ex : ℝ → ℝ := fun t => (1 / 2) * ∑ i, (p t i - v) ^ 2 + ∑ i : Fin n,
    (Real.exp (q t i.castSucc - q t i.succ) + c * (q t i.castSucc - q t i.succ) - m)
  have hEx : ∀ t, Ex t = En c (q 0) (p 0) - (n + 1) * v ^ 2 / 2 - n * m := by
    intro t
    rw [← energy h t]
    simp only [Ex, En, Finset.sum_sub_distrib, sub_sq, Finset.sum_add_distrib]
    have h1 : ∑ i, 2 * p t i * v = 2 * ((n + 1) * v) * v := by
      rw [← hv t, Finset.mul_sum, Finset.sum_mul]
    rw [h1]; simp; ring
  have hlim : Tendsto Ex atTop (𝓝 0) := by
    have h1 := (tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ => (hpv i).pow 2).const_mul (1 / 2 : ℝ)
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      (((Real.continuous_exp.tendsto _).comp (hl i)).add ((hl i).const_mul c)).sub_const m
    have h3 := h1.add h2
    have e : (1 / 2 : ℝ) * ∑ i : Fin (n + 1), (0 : ℝ) ^ 2 + ∑ i : Fin n, (Real.exp (l i) + c * l i - m) = 0 := by
      simp [hll, m]
    rw [e] at h3
    exact h3
  have h0 : Ex t = 0 := by
    have h1 : Ex = fun _ => Ex t := funext fun s => by rw [hEx s, hEx t]
    rw [h1] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hnn1 : 0 ≤ ∑ i, (p t i - v) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnn2' : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ Real.exp (q t i.castSucc - q t i.succ) + c * (q t i.castSucc - q t i.succ) - m :=
    fun i _ => sub_nonneg.2 (phi_min hc _).1
  have hnn2 := Finset.sum_nonneg hnn2'
  simp only [Ex] at h0
  have z1 : ∑ i, (p t i - v) ^ 2 = 0 := by linarith
  have z2 : ∑ i : Fin n, (Real.exp (q t i.castSucc - q t i.succ) + c * (q t i.castSucc - q t i.succ) - m) = 0 := by
    linarith
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact (phi_min hc _).2 (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn2').1 z2 i (Finset.mem_univ i)))
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p t i - v))).1 z1 i (Finset.mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)

end
end Toda

open Toda in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02244_c2.main := by
  intro n c q p _ hc h
  obtain ⟨B, _, hB⟩ := bounds hc h
  exact ⟨⟨B, hB⟩, velocity hc h, averages hc h, rigid hc h⟩

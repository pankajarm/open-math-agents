import OMAStatements.S_mo_135671_c2
import Mathlib

namespace OMA.P_mo_135671_c2

open Filter Topology Finset

/-- Real form of `(q;q)_n`. -/
noncomputable def Pr (q : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 - q * q ^ j)

lemma Pr_succ (q : ℝ) (n : ℕ) : Pr q (n + 1) = Pr q n * (1 - q * q ^ n) := by
  simp [Pr, prod_range_succ]

lemma Pr_zero (q : ℝ) : Pr q 0 = 1 := by simp [Pr]

lemma fac_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (j : ℕ) : 0 < 1 - q * q ^ j := by
  have h := pow_le_one₀ h0.le h1.le (n := j)
  have := pow_pos h0 j
  nlinarith

lemma Pr_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) : 0 < Pr q n :=
  prod_pos fun j _ => fac_pos h0 h1 j

lemma Pr_le_one {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) : Pr q n ≤ 1 := by
  apply prod_le_one
  · intro j _; exact (fac_pos h0 h1 j).le
  · intro j _
    have := pow_pos h0 j
    nlinarith

lemma qPoch_eq (q : ℝ) (n : ℕ) :
    OMA.S_mo_135671_c2.qPoch (q : ℂ) (q : ℂ) n = ((Pr q n : ℝ) : ℂ) := by
  simp [OMA.S_mo_135671_c2.qPoch, Pr]

/-- Terms of the q-exponential series `∑ x^n / (q;q)_n`. -/
noncomputable def a (q x : ℝ) (n : ℕ) : ℝ := x ^ n / Pr q n

lemma a_nonneg {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ a q x n :=
  div_nonneg (pow_nonneg hx n) (Pr_pos h0 h1 n).le

lemma a_summable {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (a q x) := by
  apply summable_of_ratio_test_tendsto_lt_one hx1 (l := x)
  · filter_upwards with n
    exact (div_pos (pow_pos hx0 n) (Pr_pos h0 h1 n)).ne'
  · have key : ∀ n, ‖a q x (n + 1)‖ / ‖a q x n‖ = x / (1 - q * q ^ n) := by
      intro n
      rw [Real.norm_of_nonneg (a_nonneg h0 h1 hx0.le _), Real.norm_of_nonneg (a_nonneg h0 h1 hx0.le _)]
      unfold a
      rw [Pr_succ]
      have hP := (Pr_pos h0 h1 n).ne'
      have hf := (fac_pos h0 h1 n).ne'
      have hxn := (pow_pos hx0 n).ne'
      field_simp
      ring
    simp_rw [key]
    have h : Tendsto (fun n : ℕ => q * q ^ n) atTop (𝓝 (q * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul q
    have h2 : Tendsto (fun n : ℕ => x / (1 - q * q ^ n)) atTop (𝓝 (x / (1 - q * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub h) (by simp)
    simpa using h2

/-- The q-exponential `E(x) = ∑ x^n / (q;q)_n`. -/
noncomputable def E (q x : ℝ) : ℝ := ∑' n, a q x n

lemma E_fun {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    E q (q * x) = (1 - x) * E q x := by
  have hx : HasSum (a q x) (E q x) := (a_summable h0 h1 hx0 hx1).hasSum
  have hqx : HasSum (a q (q * x)) (E q (q * x)) :=
    (a_summable h0 h1 (mul_pos h0 hx0) (by nlinarith)).hasSum
  have key : ∀ n, a q x (n + 1) - a q (q * x) (n + 1) = x * a q x n := by
    intro n
    unfold a
    rw [Pr_succ]
    have hP := (Pr_pos h0 h1 n).ne'
    have hf := (fac_pos h0 h1 n).ne'
    field_simp
    ring
  have s1 : HasSum (fun n => (fun m => a q x m - a q (q * x) m) (n + 1)) (x * E q x) := by
    simp only [key]
    exact hx.mul_left x
  have s2 := (hasSum_nat_add_iff (f := fun m => a q x m - a q (q * x) m) 1).mp s1
  have s3 := hx.sub hqx
  have s4 := s3.unique s2
  simp [a, Pr_zero] at s4
  linarith

lemma pow_mem {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (k : ℕ) : 0 < q ^ (k + 1) ∧ q ^ (k + 1) < 1 :=
  ⟨pow_pos h0 _, pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero k)⟩

lemma E_pow {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (k : ℕ) :
    E q (q ^ (k + 1)) = Pr q k * E q q := by
  induction k with
  | zero => simp [Pr_zero]
  | succ k ih =>
    have h := E_fun h0 h1 (pow_mem h0 h1 k).1 (pow_mem h0 h1 k).2
    have e : q ^ (k + 1 + 1) = q * q ^ (k + 1) := by ring
    rw [e, h, ih, Pr_succ]
    ring

lemma one_le_E {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ E q x := by
  have hx : HasSum (a q x) (E q x) := (a_summable h0 h1 hx0 hx1).hasSum
  have := le_hasSum hx 0 (fun j _ => a_nonneg h0 h1 hx0.le j)
  simpa [a, Pr_zero] using this

lemma E_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {x : ℝ} (hx0 : 0 < x) (hxq : x ≤ q) :
    E q x ≤ 1 + x / q * E q q := by
  have hx : HasSum (a q x) (E q x) := (a_summable h0 h1 hx0 (lt_of_le_of_lt hxq h1)).hasSum
  have hq : HasSum (a q q) (E q q) := (a_summable h0 h1 h0 h1).hasSum
  have hg : HasSum (fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) + x / q * a q q n)
      (1 + x / q * E q q) := (hasSum_ite_eq 0 (1 : ℝ)).add (hq.mul_left _)
  refine hasSum_le ?_ hx hg
  intro n
  rcases n with _ | m
  · have : 0 ≤ x / q * a q q 0 := mul_nonneg (div_nonneg hx0.le h0.le) (a_nonneg h0 h1 h0.le 0)
    simp only [a, Pr_zero, pow_zero, div_one, if_true] at *
    linarith
  · have hP := Pr_pos h0 h1 (m + 1)
    have h3 : x ^ m ≤ q ^ m := pow_le_pow_left₀ hx0.le hxq m
    have h4 : x ^ (m + 1) ≤ x / q * q ^ (m + 1) := by
      have : x / q * q ^ (m + 1) = x * q ^ m := by field_simp; ring
      rw [this, pow_succ']
      exact mul_le_mul_of_nonneg_left h3 hx0.le
    simp only [a, Nat.succ_ne_zero, if_false, zero_add]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h4 hP.le

lemma Pr_tendsto {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Tendsto (Pr q) atTop (𝓝 (E q q)⁻¹) := by
  have hE : 0 < E q q := lt_of_lt_of_le one_pos (one_le_E h0 h1 h0 h1)
  have hD : Tendsto (fun k : ℕ => E q (q ^ (k + 1))) atTop (𝓝 1) := by
    have hup : Tendsto (fun k : ℕ => 1 + q ^ k * E q q) atTop (𝓝 (1 + 0 * E q q)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const _).const_add 1
    rw [zero_mul, add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
    · intro k
      exact one_le_E h0 h1 (pow_mem h0 h1 k).1 (pow_mem h0 h1 k).2
    · intro k
      have h := E_le h0 h1 (pow_mem h0 h1 k).1
        (by rw [pow_succ]; exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1.le))
      have e : q ^ (k + 1) / q = q ^ k := by field_simp; ring
      rw [e] at h
      exact h
  have h2 := hD.mul_const (E q q)⁻¹
  rw [one_mul] at h2
  refine h2.congr ?_
  intro k
  rw [E_pow h0 h1 k]
  field_simp

lemma Pr_ge {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (k : ℕ) : (E q q)⁻¹ ≤ Pr q k := by
  have hE : 0 < E q q := lt_of_lt_of_le one_pos (one_le_E h0 h1 h0 h1)
  have h := one_le_E h0 h1 (pow_mem h0 h1 k).1 (pow_mem h0 h1 k).2
  rw [E_pow h0 h1 k] at h
  rw [inv_le_iff_one_le_mul₀ hE]
  exact h

lemma qPochInf_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    OMA.S_mo_135671_c2.qPochInf (q : ℂ) = (((E q q)⁻¹ : ℝ) : ℂ) := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have hm := (ModularForm.multipliable_one_sub_pow hq).tendsto_prod_tprod_nat
  have h2 : Tendsto (fun n : ℕ => ((Pr q n : ℝ) : ℂ)) atTop (𝓝 (((E q q)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (Pr_tendsto h0 h1)
  have e : (fun n : ℕ => ∏ i ∈ range n, (1 - (q : ℂ) ^ (i + 1))) =
      fun n : ℕ => ((Pr q n : ℝ) : ℂ) := by
    funext n
    simp [Pr, pow_succ']
  rw [e] at hm
  exact tendsto_nhds_unique hm h2

lemma summable_iff {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (z : ℂ) :
    Summable (fun k : ℕ => z ^ k * ((Pr q k : ℝ) : ℂ)) ↔ ‖z‖ < 1 := by
  constructor
  · intro hs
    by_contra hz
    have hz : 1 ≤ ‖z‖ := not_lt.mp hz
    have hE : 0 < E q q := lt_of_lt_of_le one_pos (one_le_E h0 h1 h0 h1)
    have ht := hs.tendsto_atTop_zero
    have ht := ht.norm
    rw [norm_zero] at ht
    have hev := ht.eventually (gt_mem_nhds (inv_pos.mpr hE))
    obtain ⟨k, hk⟩ := hev.exists
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Pr_pos h0 h1 k).le] at hk
    have h3 := Pr_ge h0 h1 k
    have h4 : 1 ≤ ‖z‖ ^ k := one_le_pow₀ hz
    have h5 := Pr_pos h0 h1 k
    nlinarith
  · intro hz
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Pr_pos h0 h1 k).le]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) k) (Pr_le_one h0 h1 k)

lemma heine {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (((E q q)⁻¹ * a q q n : ℝ) : ℂ) * (1 - z * (q : ℂ) ^ n)⁻¹)
      (∑' k : ℕ, z ^ k * ((Pr q k : ℝ) : ℂ)) := by
  have hE : 0 < E q q := lt_of_lt_of_le one_pos (one_le_E h0 h1 h0 h1)
  have hq : HasSum (a q q) (E q q) := (a_summable h0 h1 h0 h1).hasSum
  set F : ℕ × ℕ → ℂ := fun p => (((E q q)⁻¹ * a q q p.1 : ℝ) : ℂ) * (z * (q : ℂ) ^ p.1) ^ p.2
    with hF
  have hsum : Summable F := by
    have hb : Summable (fun p : ℕ × ℕ => ((E q q)⁻¹ * a q q p.1) * ‖z‖ ^ p.2) :=
      Summable.mul_of_nonneg (hq.summable.mul_left _)
        (summable_geometric_of_lt_one (norm_nonneg z) hz)
        (fun n => mul_nonneg (inv_pos.mpr hE).le (a_nonneg h0 h1 h0.le n))
        (fun k => pow_nonneg (norm_nonneg z) k)
    refine Summable.of_norm_bounded hb ?_
    rintro ⟨n, k⟩
    simp only [hF]
    rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr hE).le (a_nonneg h0 h1 h0.le n)),
      Real.norm_of_nonneg h0.le]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_pos.mpr hE).le (a_nonneg h0 h1 h0.le n))
    apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (pow_nonneg h0.le n))
    exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ h0.le h1.le)
  -- rows: fixed n, sum over k
  have hrow : ∀ n : ℕ, HasSum (fun k : ℕ => F (n, k))
      ((((E q q)⁻¹ * a q q n : ℝ) : ℂ) * (1 - z * (q : ℂ) ^ n)⁻¹) := by
    intro n
    have hn : ‖z * (q : ℂ) ^ n‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ h0.le h1.le)) hz
    exact (hasSum_geometric_of_norm_lt_one hn).mul_left _
  -- columns: fixed k, sum over n
  have hcol : ∀ k : ℕ, HasSum (fun n : ℕ => F (n, k)) (z ^ k * ((Pr q k : ℝ) : ℂ)) := by
    intro k
    have hk : HasSum (a q (q ^ (k + 1))) (E q (q ^ (k + 1))) :=
      (a_summable h0 h1 (pow_mem h0 h1 k).1 (pow_mem h0 h1 k).2).hasSum
    have hk2 := (hk.mul_left ((E q q)⁻¹))
    have hk3 : HasSum (fun n : ℕ => (((E q q)⁻¹ * a q (q ^ (k + 1)) n : ℝ) : ℂ))
        ((((E q q)⁻¹ * E q (q ^ (k + 1)) : ℝ)) : ℂ) := by
      exact_mod_cast (Complex.hasSum_ofReal.mpr hk2)
    have hk4 := hk3.mul_left (z ^ k)
    have e1 : (E q q)⁻¹ * E q (q ^ (k + 1)) = Pr q k := by
      rw [E_pow h0 h1 k]; field_simp
    rw [e1] at hk4
    have e2 : (fun n : ℕ => F (n, k)) =
        fun n : ℕ => z ^ k * (((E q q)⁻¹ * a q (q ^ (k + 1)) n : ℝ) : ℂ) := by
      funext n
      simp only [hF, a]
      push_cast
      ring
    rw [e2]
    exact hk4
  have hA := hsum.hasSum.prod_fiberwise hrow
  have hsw : HasSum (fun p : ℕ × ℕ => F (p.2, p.1)) (∑' p, F p) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := F)).mpr hsum.hasSum
  have hB := hsw.prod_fiberwise hcol
  rw [hB.tsum_eq]
  exact hA

lemma term_eq {q : ℝ} (t : ℂ) :
    (fun n : ℕ => (((E q q)⁻¹ : ℝ) : ℂ) * (q : ℂ) ^ n /
        (((Pr q n : ℝ) : ℂ) * (1 - t * (q : ℂ) ^ (n + 1)))) =
      fun n : ℕ => (((E q q)⁻¹ * a q q n : ℝ) : ℂ) * (1 - t * (q : ℂ) * (q : ℂ) ^ n)⁻¹ := by
  funext n
  simp only [a]
  push_cast
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, pow_succ']
  ring

lemma summable_all {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (t : ℂ) :
    Summable (fun n : ℕ => (((E q q)⁻¹ * a q q n : ℝ) : ℂ) * (1 - t * (q : ℂ) * (q : ℂ) ^ n)⁻¹) := by
  have hE : 0 < E q q := lt_of_lt_of_le one_pos (one_le_E h0 h1 h0 h1)
  have hs : Summable (fun n : ℕ => 2 * ((E q q)⁻¹ * a q q n)) :=
    ((a_summable h0 h1 h0 h1).mul_left _).mul_left 2
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  have ht : Tendsto (fun n : ℕ => ‖t * (q : ℂ)‖ * q ^ n) atTop (𝓝 (‖t * (q : ℂ)‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul _
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hnn := mul_nonneg (inv_pos.mpr hE).le (a_nonneg h0 h1 h0.le n)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hnn
  have hw : ‖t * (q : ℂ) * (q : ℂ) ^ n‖ < 1 / 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact hn
  have h3 : 1 / 2 ≤ ‖1 - t * (q : ℂ) * (q : ℂ) ^ n‖ := by
    have := norm_sub_norm_le (1 : ℂ) (t * (q : ℂ) * (q : ℂ) ^ n)
    rw [norm_one] at this
    linarith
  rw [norm_inv]
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h3
  norm_num at this
  exact this

end OMA.P_mo_135671_c2

theorem OMA.solution : type_of% @OMA.S_mo_135671_c2.main := by
  intro q h0 h1 t
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.P_mo_135671_c2.qPoch_eq]
    exact OMA.P_mo_135671_c2.summable_iff h0 h1 _
  · intro hz
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_135671_c2.phi21
      refine tsum_congr ?_
      intro n
      have hP : (((OMA.P_mo_135671_c2.Pr q n : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (OMA.P_mo_135671_c2.Pr_pos h0 h1 n).ne'
      have h0' : OMA.S_mo_135671_c2.qPoch 0 (q : ℂ) n = 1 := by
        simp [OMA.S_mo_135671_c2.qPoch]
      rw [h0', OMA.P_mo_135671_c2.qPoch_eq]
      field_simp
    · have h := OMA.P_mo_135671_c2.heine h0 h1 (t * (q : ℂ)) hz
      simp only [OMA.P_mo_135671_c2.qPoch_eq, OMA.P_mo_135671_c2.qPochInf_eq h0 h1]
      rw [OMA.P_mo_135671_c2.term_eq t]
      exact h
  · intro _
    simp only [OMA.P_mo_135671_c2.qPoch_eq, OMA.P_mo_135671_c2.qPochInf_eq h0 h1]
    rw [OMA.P_mo_135671_c2.term_eq t]
    exact OMA.P_mo_135671_c2.summable_all h0 h1 t

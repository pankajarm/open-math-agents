import OMAStatements.S_mo_438009
import Mathlib

namespace OMA.W3012

open Complex

lemma summable_row (w : ℂ) : Summable (fun n : ℤ => 1 / (w + n) ^ 2) := by
  have := EisensteinSeries.linear_right_summable w 1 (k := 2) (by norm_num)
  convert this using 2 with n
  simp [one_div]

lemma S_neg (w : ℂ) : ∑' n : ℤ, 1 / (w + n) ^ 2 = ∑' n : ℤ, 1 / (-w + n) ^ 2 := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1
  ext n
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

lemma S_bound_pos (w : ℂ) (hw : 0 < w.im) (hr : Real.exp (-(2 * Real.pi * w.im)) ≤ 1 / 2) :
    ‖∑' n : ℤ, 1 / (w + n) ^ 2‖ ≤ 16 * Real.pi ^ 2 * Real.exp (-(2 * Real.pi * w.im)) := by
  have hid := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨w, hw⟩
  simp only at hid
  have h2 : ∑' n : ℤ, 1 / (w + n) ^ 2 = ∑' n : ℤ, 1 / (w + n) ^ (1 + 1) := by norm_num
  rw [h2, hid]
  set q := cexp (2 * (Real.pi : ℂ) * I * w) with hq
  set r := Real.exp (-(2 * Real.pi * w.im)) with hrdef
  have hqn : ‖q‖ = r := by
    rw [hq, Complex.norm_exp]
    congr 1
    simp
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by linarith
  have hfun : (fun n : ℕ => ‖((n : ℂ) ^ 1 * q ^ n)‖) = fun n : ℕ => (n : ℝ) ^ 1 * r ^ n := by
    ext n
    rw [norm_mul, norm_pow, norm_pow, hqn, Complex.norm_natCast]
  have hsum : Summable (fun n : ℕ => ‖((n : ℂ) ^ 1 * q ^ n)‖) := by
    rw [hfun]
    exact summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have htsum : ∑' n : ℕ, ‖((n : ℂ) ^ 1 * q ^ n)‖ = r / (1 - r) ^ 2 := by
    have := tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    rw [← this, hfun]
    simp
  have hnorm1 : ‖((-2 * (Real.pi : ℂ) * I) ^ (1 + 1) / ((Nat.factorial 1 : ℕ) : ℂ))‖ = 4 * Real.pi ^ 2 := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [norm_mul, hnorm1]
  have hle : ‖∑' n : ℕ, (n : ℂ) ^ 1 * q ^ n‖ ≤ r / (1 - r) ^ 2 := by
    rw [← htsum]
    exact norm_tsum_le_tsum_norm hsum
  have hfrac : r / (1 - r) ^ 2 ≤ 4 * r := by
    have h14 : 1 / 4 ≤ (1 - r) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ 4 * r)]
  have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  calc 4 * Real.pi ^ 2 * ‖∑' n : ℕ, (n : ℂ) ^ 1 * q ^ n‖ ≤ 4 * Real.pi ^ 2 * (4 * r) := by
        apply mul_le_mul_of_nonneg_left (hle.trans hfrac); positivity
    _ = 16 * Real.pi ^ 2 * r := by ring

lemma S_bound (w : ℂ) (hw : w.im ≠ 0) (hr : Real.exp (-(2 * Real.pi * |w.im|)) ≤ 1 / 2) :
    ‖∑' n : ℤ, 1 / (w + n) ^ 2‖ ≤ 16 * Real.pi ^ 2 * Real.exp (-(2 * Real.pi * |w.im|)) := by
  rcases lt_or_gt_of_ne hw with h | h
  · rw [S_neg]
    have h' : 0 < (-w).im := by simp; linarith
    have habs : |w.im| = (-w).im := by simp [abs_of_neg h]
    rw [habs] at hr ⊢
    exact S_bound_pos (-w) h' hr
  · have habs : |w.im| = w.im := abs_of_pos h
    rw [habs] at hr ⊢
    exact S_bound_pos w h hr

lemma zeta_two_int : HasSum (fun n : ℤ => 1 / ((n : ℂ)) ^ 2) ((Real.pi : ℂ) ^ 2 / 3) := by
  have h1 : HasSum (fun n : ℕ => 1 / ((n : ℂ)) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    have := (Complex.ofRealCLM.hasSum hasSum_zeta_two)
    convert this using 1
    · ext n; simp
    · simp
  have h2 : HasSum (fun n : ℕ => 1 / (((-(n + 1 : ℤ)) : ℤ) : ℂ) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    have e : (fun n : ℕ => 1 / (((-(n + 1 : ℤ)) : ℤ) : ℂ) ^ 2) =
        fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ 2 := by
      ext n; push_cast; ring
    rw [e]
    simpa using this
  have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => 1 / ((n : ℂ)) ^ 2) (by simpa using h1) h2
  convert this using 1
  ring

lemma arith (m : ℤ) (hm : m ≠ 0) (x c : ℝ) (hc : 0 < c) (hcx : c ≤ x) (hcx' : c ≤ 1 - x) :
    c * ((m.natAbs : ℝ) + 1) ≤ 2 * |(m : ℝ) - x| ∧ c * ((m.natAbs : ℝ) + 1) ≤ 2 * |(m : ℝ)| := by
  have hk : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hk]
  have hc2 : c ≤ 1 / 2 := by linarith
  rcases lt_or_gt_of_ne hm with h | h
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [abs_of_neg (by linarith : (m : ℝ) < 0), abs_of_neg (by linarith : (m : ℝ) - x < 0)]
    have := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ -(m : ℝ) by linarith)
    constructor <;> nlinarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [abs_of_pos (by linarith : (0 : ℝ) < m), abs_of_pos (by linarith : (0 : ℝ) < m - x)]
    have := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ (m : ℝ) by linarith)
    constructor <;> nlinarith

lemma maj (K ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun m : ℤ => K * ρ ^ (m.natAbs + 1)) (K * ρ / (1 - ρ) + K * ρ ^ 2 / (1 - ρ)) := by
  refine HasSum.of_nat_of_neg_add_one (m := K * ρ / (1 - ρ)) (m' := K * ρ ^ 2 / (1 - ρ)) ?_ ?_
  · have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (K * ρ)
    have e1 : (fun n : ℕ => K * ρ ^ (((n : ℤ)).natAbs + 1)) = fun i : ℕ => K * ρ * ρ ^ i := by
      ext n
      rw [Int.natAbs_natCast, pow_succ]
      ring
    rw [e1, div_eq_mul_inv]
    exact h
  · have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (K * ρ ^ 2)
    have e1 : (fun n : ℕ => K * ρ ^ ((-((n : ℤ) + 1)).natAbs + 1)) =
        fun i : ℕ => K * ρ ^ 2 * ρ ^ i := by
      ext n
      have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [hn]
      ring
    rw [e1, div_eq_mul_inv]
    exact h

lemma exp_le_rho (π' c t s : ℝ) (k : ℕ) (h : π' * c * t * ((k : ℝ) + 1) ≤ 2 * π' * s) :
    Real.exp (-(2 * π' * s)) ≤ Real.exp (-(π' * c * t)) ^ (k + 1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

lemma key (L : PeriodPair) (τ' : ℂ) (h1 : L.ω₁ = τ') (h2 : L.ω₂ = 1) (ht : 0 < τ'.im)
    (x c : ℝ) (hc : 0 < c) (hcx : c ≤ x) (hcx' : c ≤ 1 - x)
    (hρ : Real.exp (-(Real.pi * c * τ'.im)) ≤ 1 / 1000) :
    ‖L.weierstrassP ((x : ℂ) * τ') + (Real.pi : ℂ) ^ 2 / 3‖ ≤ 1 / 2 := by
  set z : ℂ := (x : ℂ) * τ' with hz
  set t := τ'.im with htdef
  set ρ := Real.exp (-(Real.pi * c * t)) with hρdef
  have hρ0 : 0 ≤ ρ := Real.exp_nonneg _
  have hg : HasSum (fun p : ℤ × ℤ => 1 / ((p.1 : ℂ) * τ' - z + p.2) ^ 2 -
      1 / ((p.1 : ℂ) * τ' + p.2) ^ 2) (L.weierstrassP z) := by
    have hL := L.hasSum_weierstrassP z
    have := (L.latticeEquivProd.symm.toEquiv.hasSum_iff).mpr hL
    convert this using 1
    ext p
    simp only [Function.comp, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply, h1, h2]
    ring
  set S : ℂ → ℂ := fun w => ∑' n : ℤ, 1 / (w + n) ^ 2 with hS
  have hrow : ∀ m : ℤ, HasSum (fun n : ℤ => 1 / ((m : ℂ) * τ' - z + n) ^ 2 -
      1 / ((m : ℂ) * τ' + n) ^ 2) (S ((m : ℂ) * τ' - z) - S ((m : ℂ) * τ')) :=
    fun m => (summable_row _).hasSum.sub (summable_row _).hasSum
  have hR := hg.prod_fiberwise hrow
  have hS0 : S 0 = (Real.pi : ℂ) ^ 2 / 3 := by
    simp only [hS, zero_add]
    exact zeta_two_int.tsum_eq
  have hR' := hR.add (hasSum_ite_eq (0 : ℤ) ((Real.pi : ℂ) ^ 2 / 3))
  set K : ℝ := 32 * Real.pi ^ 2 with hK
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : ∀ m : ℤ, ‖S ((m : ℂ) * τ' - z) - S ((m : ℂ) * τ') +
      (if m = 0 then (Real.pi : ℂ) ^ 2 / 3 else 0)‖ ≤ K * ρ ^ (m.natAbs + 1) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp only [if_true, Int.cast_zero, zero_mul, zero_sub, hS0, sub_add_cancel,
        Int.natAbs_zero, zero_add, pow_one]
      have him : (-z).im = -(x * t) := by simp [hz, htdef]
      have hxt : 0 < x * t := mul_pos (by linarith) ht
      have habs : |(-z).im| = x * t := by rw [him, abs_neg, abs_of_pos hxt]
      have hexp : Real.exp (-(2 * Real.pi * |(-z).im|)) ≤ ρ := by
        have := exp_le_rho Real.pi c t (|(-z).im|) 0 (by
          rw [habs]; push_cast
          have : c * t ≤ 2 * (x * t) := by nlinarith
          nlinarith)
        simpa only [zero_add, pow_one] using this
      have := S_bound (-z) (by rw [him]; linarith) (by linarith)
      calc ‖S (-z)‖ ≤ 16 * Real.pi ^ 2 * Real.exp (-(2 * Real.pi * |(-z).im|)) := this
        _ ≤ 16 * Real.pi ^ 2 * ρ := by gcongr
        _ ≤ K * ρ := by rw [hK]; nlinarith [sq_nonneg Real.pi]
    · simp only [hm, if_false, add_zero]
      obtain ⟨ha1, ha2⟩ := arith m hm x c hc hcx hcx'
      have hpow1 : ρ ^ (m.natAbs + 1) ≤ ρ := by
        calc ρ ^ (m.natAbs + 1) ≤ ρ ^ 1 :=
              pow_le_pow_of_le_one hρ0 (by linarith) (by omega)
          _ = ρ := pow_one ρ
      have him1 : ((m : ℂ) * τ' - z).im = ((m : ℝ) - x) * t := by
        simp [hz, htdef]; ring
      have him2 : ((m : ℂ) * τ').im = (m : ℝ) * t := by simp [htdef]
      have habs1 : |((m : ℂ) * τ' - z).im| = |(m : ℝ) - x| * t := by
        rw [him1, abs_mul, abs_of_pos ht]
      have habs2 : |((m : ℂ) * τ').im| = |(m : ℝ)| * t := by
        rw [him2, abs_mul, abs_of_pos ht]
      have he1 : Real.exp (-(2 * Real.pi * |((m : ℂ) * τ' - z).im|)) ≤ ρ ^ (m.natAbs + 1) := by
        apply exp_le_rho
        rw [habs1]
        have := mul_le_mul_of_nonneg_right ha1 ht.le
        nlinarith
      have he2 : Real.exp (-(2 * Real.pi * |((m : ℂ) * τ').im|)) ≤ ρ ^ (m.natAbs + 1) := by
        apply exp_le_rho
        rw [habs2]
        have := mul_le_mul_of_nonneg_right ha2 ht.le
        nlinarith
      have hne1 : ((m : ℂ) * τ' - z).im ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at he1
        simp at he1
        linarith
      have hne2 : ((m : ℂ) * τ').im ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at he2
        simp at he2
        linarith
      have hb1 := S_bound _ hne1 (by linarith)
      have hb2 := S_bound _ hne2 (by linarith)
      calc ‖S ((m : ℂ) * τ' - z) - S ((m : ℂ) * τ')‖
          ≤ ‖S ((m : ℂ) * τ' - z)‖ + ‖S ((m : ℂ) * τ')‖ := norm_sub_le _ _
        _ ≤ 16 * Real.pi ^ 2 * ρ ^ (m.natAbs + 1) + 16 * Real.pi ^ 2 * ρ ^ (m.natAbs + 1) := by
          gcongr
          · exact hb1.trans (by gcongr)
          · exact hb2.trans (by gcongr)
        _ = K * ρ ^ (m.natAbs + 1) := by rw [hK]; ring
  rw [← hR'.tsum_eq]
  refine (tsum_of_norm_bounded (maj K ρ hρ0 (by linarith)) hb).trans ?_
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  have hK320 : K ≤ 320 := by rw [hK]; linarith
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [← add_div, div_le_iff₀ (by linarith)]
  have e1 : K * ρ ≤ 320 * ρ := mul_le_mul_of_nonneg_right hK320 hρ0
  have e2 : K * ρ ^ 2 ≤ 320 * ρ ^ 2 := mul_le_mul_of_nonneg_right hK320 (sq_nonneg _)
  nlinarith

end OMA.W3012

namespace OMA.W3012

lemma exp_small : Real.exp (-12) ≤ 1 / 1000 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (1000 : ℝ) ≤ Real.exp 12 := by
    rw [h12]
    calc (1000 : ℝ) ≤ 2 ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := by gcongr
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h3

lemma key_wp (σ : UpperHalfPlane) (x : ℝ) (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3)
    (hσ : 12 ≤ (σ : ℂ).im) :
    ‖OMA.S_mo_438009.wp σ ((x : ℂ) * σ) + (Real.pi : ℂ) ^ 2 / 3‖ ≤ 1 / 2 := by
  unfold OMA.S_mo_438009.wp
  apply key (OMA.S_mo_438009.periods σ) σ rfl rfl σ.im_pos x (1 / 3) (by norm_num) hx1
    (by linarith)
  refine le_trans ?_ exp_small
  apply Real.exp_le_exp.mpr
  have := Real.pi_gt_three
  nlinarith

lemma tp31 (σ : UpperHalfPlane) :
    OMA.S_mo_438009.torsionPoint 3 1 0 σ = ((1 / 3 : ℝ) : ℂ) * σ := by
  unfold OMA.S_mo_438009.torsionPoint; push_cast; ring

lemma tp62 (σ : UpperHalfPlane) :
    OMA.S_mo_438009.torsionPoint 6 2 0 σ = ((1 / 3 : ℝ) : ℂ) * σ := by
  unfold OMA.S_mo_438009.torsionPoint; push_cast; ring

lemma not_mem_third (σ : UpperHalfPlane) :
    ((1 / 3 : ℝ) : ℂ) * σ ∉ (OMA.S_mo_438009.periods σ).lattice := by
  have e : ((1 / 3 : ℝ) : ℂ) * σ = ((1 / 3 : ℚ) : ℂ) * (OMA.S_mo_438009.periods σ).ω₁ +
      ((0 : ℚ) : ℂ) * (OMA.S_mo_438009.periods σ).ω₂ := by
    simp [OMA.S_mo_438009.periods]
  rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice]
  rintro ⟨h1, _⟩
  have h3 : (1 / 3 : ℚ).den ≠ 1 := by norm_num
  exact h3 h1

lemma extra (σ : UpperHalfPlane) (u b : ℤ) (hu : ∃ k : ℤ, u = 9 * k + 5) (hb : b = 3) :
    OMA.S_mo_438009.wp σ (OMA.S_mo_438009.torsionPoint 3 u b σ) =
      OMA.S_mo_438009.wp σ (((2 / 3 : ℝ) : ℂ) * σ) := by
  obtain ⟨k, rfl⟩ := hu
  subst hb
  unfold OMA.S_mo_438009.wp
  have hmem : ((3 * k + 1 : ℤ) : ℂ) * (σ : ℂ) + 1 ∈ (OMA.S_mo_438009.periods σ).lattice :=
    PeriodPair.mem_lattice.mpr ⟨3 * k + 1, 1, by simp [OMA.S_mo_438009.periods]⟩
  have e : OMA.S_mo_438009.torsionPoint 3 (9 * k + 5) 3 σ =
      ((2 / 3 : ℝ) : ℂ) * σ + ((⟨_, hmem⟩ : (OMA.S_mo_438009.periods σ).lattice) : ℂ) := by
    unfold OMA.S_mo_438009.torsionPoint
    push_cast
    ring
  rw [e, PeriodPair.weierstrassP_add_coe]

lemma bezout : ∃ k : ℤ, 1 * Nat.gcdA 2 (3 ^ 2) + 0 * (3 : ℕ) * -Nat.gcdB 2 (3 ^ 2) = 9 * k + 5 := by
  have h := Nat.gcd_eq_gcd_ab 2 (3 ^ 2)
  have hg : Nat.gcd 2 (3 ^ 2) = 1 := by norm_num
  rw [hg] at h
  generalize Nat.gcdA 2 (3 ^ 2) = a at h ⊢
  generalize Nat.gcdB 2 (3 ^ 2) = b at h ⊢
  push_cast at h
  refine ⟨(a - 5) / 9, ?_⟩
  omega

lemma upper_im (hp : 0 < 2) (t : ℤ) (τ : UpperHalfPlane) :
    ((OMA.S_mo_438009.upper 2 hp t τ : UpperHalfPlane) : ℂ).im = (τ : ℂ).im / 2 := by
  unfold OMA.S_mo_438009.upper
  simp

lemma scale_im (hp : 0 < 2) (τ : UpperHalfPlane) :
    ((OMA.S_mo_438009.scale 2 hp τ : UpperHalfPlane) : ℂ).im = 2 * (τ : ℂ).im := by
  unfold OMA.S_mo_438009.scale
  simp

end OMA.W3012

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438009.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2 Nat.prime_two
  let τ : UpperHalfPlane := ⟨24 * Complex.I, by simp⟩
  have hτ : (τ : ℂ).im = 24 := by simp [τ]
  have hA := hF 3 1 0 τ (by norm_num) (by rw [OMA.W3012.tp31]; exact OMA.W3012.not_mem_third τ)
  have hB := hF 6 2 0 τ (by norm_num) (by rw [OMA.W3012.tp62]; exact OMA.W3012.not_mem_third τ)
  rw [OMA.W3012.tp31] at hA
  rw [OMA.W3012.tp62, hA] at hB
  simp only [OMA.S_mo_438009.heckeValue, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, OMA.W3012.tp31, OMA.W3012.tp62,
    show (2 : ℕ) ∣ 6 from by norm_num, show ¬ (2 : ℕ) ∣ 3 from by norm_num, if_true,
    if_false] at hB
  obtain ⟨k, hk⟩ := OMA.W3012.bezout
  rw [OMA.W3012.extra _ _ _ ⟨k, hk⟩ (by norm_num)] at hB
  have ha := OMA.W3012.key_wp (OMA.S_mo_438009.upper 2 Nat.prime_two.pos ((3 : ℕ) : ℤ) τ)
    (1 / 3) le_rfl (by norm_num) (by rw [OMA.W3012.upper_im, hτ]; norm_num)
  have hb := OMA.W3012.key_wp (OMA.S_mo_438009.upper 2 Nat.prime_two.pos ((6 : ℕ) : ℤ) τ)
    (1 / 3) le_rfl (by norm_num) (by rw [OMA.W3012.upper_im, hτ]; norm_num)
  have hc := OMA.W3012.key_wp (OMA.S_mo_438009.scale 2 Nat.prime_two.pos τ)
    (2 / 3) (by norm_num) le_rfl (by rw [OMA.W3012.scale_im, hτ]; norm_num)
  set A := OMA.S_mo_438009.wp (OMA.S_mo_438009.upper 2 Nat.prime_two.pos 0 τ)
    (((1 / 3 : ℝ) : ℂ) * (OMA.S_mo_438009.upper 2 Nat.prime_two.pos 0 τ : ℂ))
  set Pa := OMA.S_mo_438009.wp (OMA.S_mo_438009.upper 2 Nat.prime_two.pos ((3 : ℕ) : ℤ) τ)
    (((1 / 3 : ℝ) : ℂ) * (OMA.S_mo_438009.upper 2 Nat.prime_two.pos ((3 : ℕ) : ℤ) τ : ℂ))
  set Pb := OMA.S_mo_438009.wp (OMA.S_mo_438009.upper 2 Nat.prime_two.pos ((6 : ℕ) : ℤ) τ)
    (((1 / 3 : ℝ) : ℂ) * (OMA.S_mo_438009.upper 2 Nat.prime_two.pos ((6 : ℕ) : ℤ) τ : ℂ))
  set Pc := OMA.S_mo_438009.wp (OMA.S_mo_438009.scale 2 Nat.prime_two.pos τ)
    (((2 / 3 : ℝ) : ℂ) * (OMA.S_mo_438009.scale 2 Nat.prime_two.pos τ : ℂ))
  have h2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [h2] at hB
  have hB' : Pa - Pb + 4 * Pc = 0 := by linear_combination 2 * hB
  have e : (Pa + (Real.pi : ℂ) ^ 2 / 3) - (Pb + (Real.pi : ℂ) ^ 2 / 3) +
      4 * (Pc + (Real.pi : ℂ) ^ 2 / 3) = ((4 * Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
    push_cast
    linear_combination hB'
  have hn := congrArg norm e
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  have hle : ‖(Pa + (Real.pi : ℂ) ^ 2 / 3) - (Pb + (Real.pi : ℂ) ^ 2 / 3) +
      4 * (Pc + (Real.pi : ℂ) ^ 2 / 3)‖ ≤ 3 := by
    calc _ ≤ ‖(Pa + (Real.pi : ℂ) ^ 2 / 3) - (Pb + (Real.pi : ℂ) ^ 2 / 3)‖ +
          ‖4 * (Pc + (Real.pi : ℂ) ^ 2 / 3)‖ := norm_add_le _ _
      _ ≤ (‖Pa + (Real.pi : ℂ) ^ 2 / 3‖ + ‖Pb + (Real.pi : ℂ) ^ 2 / 3‖) +
          4 * ‖Pc + (Real.pi : ℂ) ^ 2 / 3‖ := by
        gcongr
        · exact norm_sub_le _ _
        · rw [norm_mul]; norm_num
      _ ≤ (1 / 2 + 1 / 2) + 4 * (1 / 2) := by gcongr
      _ = 3 := by norm_num
  rw [hn] at hle
  nlinarith [Real.pi_gt_three]

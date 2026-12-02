import OMAStatements.S_mo_462661
import Mathlib

noncomputable def W299G (e : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + e x / (1 + Real.log x)) * x / Real.log x

lemma W299_key (e : ℝ → ℝ) (x : ℝ) (hx : 1 < x) :
    W299G e x * Real.log x / x = 1 + e x / (1 + Real.log x) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  unfold W299G
  field_simp

lemma W299_valid (e : ℝ → ℝ) (he : ∀ x, 0 < e x ∧ e x ≤ 1) :
    (∀ x : ℝ, 1 < x → 1 < W299G e x * Real.log x / x ∧ W299G e x * Real.log x / x < 2) ∧
    Filter.Tendsto (fun x : ℝ => W299G e x * Real.log x / x) Filter.atTop (nhds 1) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [W299_key e x hx]
    have hl : 0 < Real.log x := Real.log_pos hx
    have h1 : 0 < e x / (1 + Real.log x) := div_pos (he x).1 (by linarith)
    have h2 : e x / (1 + Real.log x) < 1 := by
      rw [div_lt_one (by linarith)]; linarith [(he x).2]
    constructor <;> linarith
  · have hT : Filter.Tendsto (fun x : ℝ => 1 / (1 + Real.log x)) Filter.atTop (nhds 0) := by
      have := (Filter.tendsto_atTop_add_const_left Filter.atTop 1 Real.tendsto_log_atTop)
      exact (tendsto_inv_atTop_zero.comp this).congr (fun x => by simp)
    have hE : Filter.Tendsto (fun x : ℝ => e x / (1 + Real.log x)) Filter.atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        have hl : 0 < Real.log x := Real.log_pos hx
        exact (div_pos (he x).1 (by linarith)).le
      · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        have hl : 0 < Real.log x := Real.log_pos hx
        exact div_le_div_of_nonneg_right (he x).2 (by linarith)
    have h3 := hE.const_add 1
    rw [add_zero] at h3
    apply h3.congr'
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    rw [W299_key e x hx]

lemma W299_real (y a : ℝ) (hy : 0 < y) (ha : a = Real.log y) (ha3 : 3 ≤ a)
    (hc : 24 * a ^ 3 < y) :
    |2 * Real.sqrt (y ^ 2) * Real.log (Real.sqrt (y ^ 2)) /
        Real.log (Real.log (Real.sqrt (y ^ 2)))| <
      y ^ 2 / (2 * Real.log (y ^ 2) * (1 + Real.log (y ^ 2))) := by
  rw [Real.sqrt_sq hy.le, Real.log_pow, ← ha]
  have hla : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this; linarith
  have hf0 : 0 ≤ 2 * y * a / Real.log a := by positivity
  rw [abs_of_nonneg hf0]
  have hf1 : 2 * y * a / Real.log a ≤ 2 * y * a := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hy (by linarith : (0 : ℝ) < a)]
  have hpos : 0 < 2 * ((2 : ℕ) : ℝ) * a * (1 + (2 : ℕ) * a) := by push_cast; positivity
  rw [← mul_assoc]
  calc 2 * y * a / Real.log a ≤ 2 * y * a := hf1
    _ < y ^ 2 / (2 * ((2 : ℕ) : ℝ) * a * (1 + (2 : ℕ) * a)) := by
      rw [lt_div_iff₀ hpos]
      push_cast
      have h1 : 1 ≤ a := by linarith
      have : 8 * a ^ 2 * (1 + 2 * a) ≤ 24 * a ^ 3 := by nlinarith [sq_nonneg a]
      have : 2 * y * a * (2 * 2 * a * (1 + 2 * a)) = y * (8 * a ^ 2 * (1 + 2 * a)) := by ring
      rw [this]
      have hlt : 8 * a ^ 2 * (1 + 2 * a) < y := by linarith
      nlinarith [mul_lt_mul_of_pos_left hlt hy]

lemma W299_ev : ∀ᶠ n : ℕ in Filter.atTop,
    |OMA.S_mo_462661.claimedAsymptotic n| <
      (n : ℝ) / (2 * Real.log n * (1 + Real.log n)) := by
  have h1 : ∀ᶠ y : ℝ in Filter.atTop, 0 < y ∧ 3 ≤ Real.log y ∧ 24 * Real.log y ^ 3 < y := by
    have hA := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (3 : ℝ))
    have hB := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num))
    filter_upwards [hA, hB, Filter.eventually_gt_atTop (0 : ℝ)] with y hA hB hy
    refine ⟨hy, hA, ?_⟩
    simp only [one_mul, add_zero] at hB
    rw [div_lt_iff₀ hy] at hB
    linarith
  have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1] with n hn
  obtain ⟨hy, ha3, hc⟩ := hn
  have := W299_real (Real.sqrt n) _ hy rfl ha3 hc
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at this
  unfold OMA.S_mo_462661.claimedAsymptotic
  exact this

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_462661.main := by
  intro α hα _hlim
  by_contra hne
  push Not at hne
  set e1 : ℝ → ℝ := fun _ => 1 / 2 with he1
  set e2 : ℝ → ℝ := fun x => if ∃ p : ℕ, p.Prime ∧ (p : ℝ) = x then 1 else 1 / 2 with he2
  have v1 : ∀ x, 0 < e1 x ∧ e1 x ≤ 1 := fun x => by rw [he1]; norm_num
  have v2 : ∀ x, 0 < e2 x ∧ e2 x ≤ 1 := fun x => by rw [he2]; dsimp only; split_ifs <;> norm_num
  have E1 := hne (W299G e1) (W299_valid e1 v1).1 (W299_valid e1 v1).2
  have E2 := hne (W299G e2) (W299_valid e2 v2).1 (W299_valid e2 v2).2
  have hlo := E1.isLittleO.sub E2.isLittleO
  have hb := hlo.bound one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb.and (hα.and W299_ev))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 2)
  obtain ⟨hb1, ⟨hα1, _⟩, hev⟩ := hN p (by omega)
  simp only [Pi.sub_apply, one_mul, Real.norm_eq_abs] at hb1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hL : 0 < Real.log p := Real.log_pos hp1
  have hsq : 1 ≤ Real.sqrt p := by rw [Real.one_le_sqrt]; exact hp1.le
  have hmem : 1 ∈ Finset.Icc 1 ⌊α p⌋₊ := by
    rw [Finset.mem_Icc]; refine ⟨le_rfl, ?_⟩
    rw [Nat.one_le_floor_iff]; linarith
  have hdiff : OMA.S_mo_462661.S α (W299G e1) p - OMA.S_mo_462661.S α (W299G e2) p =
      W299G e1 p - W299G e2 p := by
    unfold OMA.S_mo_462661.S
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · simp
    · intro b hb hb1
      have hb0 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have : e2 ((p : ℝ) / (b : ℝ)) = 1 / 2 := by
        rw [he2]
        simp only
        rw [if_neg]
        rintro ⟨q, hq, hqe⟩
        have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0
        have : ((q * b : ℕ) : ℝ) = p := by
          push_cast; rw [hqe]; field_simp
        have hqb : q * b = p := by exact_mod_cast this
        rw [← hqb, Nat.prime_mul_iff] at hp
        rcases hp with ⟨_, h⟩ | ⟨_, h⟩
        · exact hb1 h
        · exact hq.one_lt.ne' h
      unfold W299G
      rw [this, he1]
      ring
    · intro h; exact absurd hmem h
  have he2p : e2 (p : ℝ) = 1 := by
    rw [he2]; simp only; rw [if_pos ⟨p, hp, rfl⟩]
  have hval : W299G e1 p - W299G e2 p = -((p : ℝ) / (2 * Real.log p * (1 + Real.log p))) := by
    unfold W299G
    rw [he2p, he1]
    field_simp
    ring
  have hfin : (p : ℝ) / (2 * Real.log p * (1 + Real.log p)) ≤
      |OMA.S_mo_462661.claimedAsymptotic p| := by
    have := hb1
    rw [sub_sub_sub_cancel_right, hdiff, hval, abs_neg,
      abs_of_pos (by positivity)] at this
    exact this
  linarith


import OMAStatements.S_mo_480365
import Mathlib
-- Credit: @pankajarm

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

open Classical in
noncomputable def smFS (x : ℕ) (y : ℝ) : Finset ℕ := (Finset.Icc 1 x).filter (fun n => IsSmooth y n)

theorem mem_smFS {x : ℕ} {y : ℝ} {n : ℕ} : n ∈ smFS x y ↔ (1 ≤ n ∧ n ≤ x) ∧ IsSmooth y n := by
  classical
  unfold smFS; simp [Finset.mem_filter, Finset.mem_Icc]

theorem covered_vol_le (x : ℕ) (y : ℝ) :
    volume (Covered x y) ≤
      ENNReal.ofReal (((smFS x y).card : ℝ) ^ 2 * (2 * approximationRadius x)) := by
  set S := smFS x y
  set r := approximationRadius x
  have hsub : Covered x y ⊆ ⋃ a ∈ S, ⋃ b ∈ S, Set.Icc ((a : ℝ) / b - r) ((a : ℝ) / b + r) := by
    rintro t ⟨-, q, ⟨⟨a, b, ha, hb, hsa, hsb, rfl⟩, -⟩, hq⟩
    simp only [Set.mem_iUnion, Set.mem_Icc]
    refine ⟨a, mem_smFS.2 ⟨⟨hsa.1, ha⟩, hsa⟩, b, mem_smFS.2 ⟨⟨hsb.1, hb⟩, hsb⟩, ?_, ?_⟩ <;>
      [linarith [neg_abs_le (t - a / b)]; linarith [le_abs_self (t - a / b)]]
  calc volume (Covered x y)
      ≤ volume (⋃ a ∈ S, ⋃ b ∈ S, Set.Icc ((a : ℝ) / b - r) ((a : ℝ) / b + r)) :=
        measure_mono hsub
    _ ≤ ∑ a ∈ S, volume (⋃ b ∈ S, Set.Icc ((a : ℝ) / b - r) ((a : ℝ) / b + r)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, volume (Set.Icc ((a : ℝ) / b - r) ((a : ℝ) / b + r)) :=
        Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _
    _ = ∑ a ∈ S, ∑ b ∈ S, ENNReal.ofReal (2 * r) := by
        simp only [Real.volume_Icc]; congr 1; ext a; congr 1; ext b; congr 1; ring
    _ = ENNReal.ofReal (((S.card : ℝ)) ^ 2 * (2 * r)) := by
        have hr : 0 ≤ 2 * r := by
          have : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
          linarith
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (p := ((S.card : ℝ)) ^ 2) (by positivity),
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ring

/-- the completely multiplicative function n ↦ n^(-σ) -/
noncomputable def rpw (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rpw_apply (σ : ℝ) (n : ℕ) : rpw σ n = (n : ℝ) ^ (-σ) := rfl

theorem sum_rpw_le_prod {σ : ℝ} (hσ : 0 < σ) (y : ℝ) (x : ℕ) :
    ∑ n ∈ smFS x y, (n : ℝ) ^ (-σ) ≤
      ∏ p ∈ (⌊y⌋₊ + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  set N := ⌊y⌋₊ + 1
  have hlt : ∀ {p : ℕ}, p.Prime → ‖rpw σ p‖ < 1 := by
    intro p hp
    rw [rpw_apply, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt N).2
  have hmem : ∀ n ∈ smFS x y, n ∈ N.smoothNumbers := by
    intro n hn
    obtain ⟨⟨h1, -⟩, hs⟩ := mem_smFS.1 hn
    rw [Nat.mem_smoothNumbers']
    intro p hp hpd
    have := hs.2 p hp hpd
    have : p ≤ ⌊y⌋₊ := Nat.le_floor this
    omega
  have e1 : ∑ n ∈ smFS x y, (n : ℝ) ^ (-σ) =
      ∑ m ∈ (smFS x y).subtype (· ∈ N.smoothNumbers), rpw σ (m : ℕ) := by
    rw [Finset.sum_subtype_of_mem (fun n => rpw σ n) hmem]; rfl
  rw [e1]
  refine sum_le_hasSum _ (fun m _ => ?_) H
  rw [rpw_apply]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem bern_step {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (n : ℕ) :
    (1 - σ) * ((n : ℝ) + 1) ^ (-σ) ≤ ((n : ℝ) + 1) ^ (1 - σ) - (n : ℝ) ^ (1 - σ) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  have hm1 : 1 ≤ m := by simp [m]
  have hb := rpow_one_add_le_one_add_mul_self (s := -1 / m) (p := 1 - σ)
    (by rw [neg_div, neg_le_neg_iff, div_le_one hm]; exact hm1) (by linarith) (by linarith)
  have e1 : (n : ℝ) = m * (1 + -1 / m) := by field_simp; simp [m]
  have e2 : (n : ℝ) ^ (1 - σ) = m ^ (1 - σ) * (1 + -1 / m) ^ (1 - σ) := by
    rw [e1, Real.mul_rpow hm.le]
    have : 0 ≤ 1 + -1 / m := by
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hm]; exact hm1
    exact this
  have e3 : m ^ (-σ) = m ^ (1 - σ) / m := by
    rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub hm, Real.rpow_one]
  rw [e2, e3]
  have hp : 0 ≤ m ^ (1 - σ) := Real.rpow_nonneg hm.le _
  calc (1 - σ) * (m ^ (1 - σ) / m) = m ^ (1 - σ) - m ^ (1 - σ) * (1 + (1 - σ) * (-1 / m)) := by
        field_simp; ring
    _ ≤ m ^ (1 - σ) - m ^ (1 - σ) * (1 + -1 / m) ^ (1 - σ) := by
        gcongr

theorem sum_tele {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  | succ N ih =>
    rw [Finset.sum_range_succ, le_div_iff₀ (by linarith), add_mul]
    have := bern_step h0 h1 N
    rw [le_div_iff₀ (by linarith)] at ih
    push_cast
    nlinarith

theorem sum_primes_le {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (N : ℕ) :
    ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  refine le_trans ?_ (sum_tele h0 h1 N)
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (N.primesBelow : Set ℕ) := by
    intro p hp q hq h
    have := (Nat.prime_of_mem_primesBelow hp).one_lt
    have := (Nat.prime_of_mem_primesBelow hq).one_lt
    simp only at h; omega
  have e : ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-σ) =
      ∑ n ∈ N.primesBelow.image (fun p : ℕ => p - 1), ((n : ℝ) + 1) ^ (-σ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (Nat.prime_of_mem_primesBelow hp).one_lt
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  simp only [Finset.mem_image] at hn
  obtain ⟨p, hp, rfl⟩ := hn
  have := Nat.lt_of_mem_primesBelow hp
  simp only [Finset.mem_range]; omega

theorem prod_le_exp {σ : ℝ} (h0 : 0 < σ) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-σ)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have hp := Nat.prime_of_mem_primesBelow hp
    have : (p : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    exact inv_nonneg.2 (by linarith)
  · have hp := Nat.prime_of_mem_primesBelow hp
    set t := (p : ℝ) ^ (-σ)
    have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have ht : t ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
    set c := (2 : ℝ) ^ (-σ)
    have hc : 0 < 1 - c := by linarith
    have ht1 : 0 < 1 - t := by linarith
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀' ht1]
    have : t * (1 - t) ≤ t * (1 - c) ⁻¹ * (1 - c) * (1 - t) := by
      rw [mul_assoc t, inv_mul_cancel₀ hc.ne', mul_one]
    have h3 : (1 - c)⁻¹ * t * (1 - t) ≥ t := by
      have : (1 - c)⁻¹ * (1 - t) ≥ 1 := by
        rw [ge_iff_le, le_inv_mul_iff₀ hc]; linarith
      nlinarith
    nlinarith

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem card_smFS_le {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (x : ℕ) (y : ℝ) :
    ((smFS x y).card : ℝ) ≤ (x : ℝ) ^ σ *
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * (((⌊y⌋₊ + 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ))) := by
  have hC : 0 ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
    have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_nonneg.2 (by linarith)
  calc ((smFS x y).card : ℝ) = ∑ n ∈ smFS x y, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ smFS x y, (x : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨⟨h1n, hnx⟩, -⟩ := mem_smFS.1 hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast h1n
        rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, ← Real.div_rpow (Nat.cast_nonneg _) hn0.le]
        apply Real.one_le_rpow _ h0.le
        rw [one_le_div hn0]; exact_mod_cast hnx
    _ = (x : ℝ) ^ σ * ∑ n ∈ smFS x y, (n : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ (x : ℝ) ^ σ * ∏ p ∈ (⌊y⌋₊ + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
        gcongr; exact sum_rpw_le_prod h0 y x
    _ ≤ _ := by
        gcongr
        refine (prod_le_exp h0 _).trans ?_
        gcongr
        exact sum_primes_le h0 h1 _

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem exp_lin_rpow_tendsto {c D β : ℝ} (hc : 0 < c) (hβ : β < 1) :
    Tendsto (fun L : ℝ => 2 * Real.exp (-c * L + D * L ^ β)) atTop (nhds 0) := by
  have h1 : Tendsto (fun L : ℝ => -c + D * L ^ (-(1 - β))) atTop (nhds (-c + D * 0)) :=
    tendsto_const_nhds.add ((tendsto_rpow_neg_atTop (by linarith)).const_mul D)
  rw [mul_zero, add_zero] at h1
  have h2 : Tendsto (fun L : ℝ => L * (-c + D * L ^ (-(1 - β)))) atTop atBot :=
    Filter.Tendsto.atTop_mul_neg (by linarith) tendsto_id h1
  have h3 : Tendsto (fun L : ℝ => -c * L + D * L ^ β) atTop atBot := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : L ^ (-(1 - β)) * L = L ^ β := by
      rw [← Real.rpow_add_one hL.ne']; ring_nf
    show L * (-c + D * L ^ (-(1 - β))) = -c * L + D * L ^ β
    rw [← this]; ring
  simpa using (Real.tendsto_exp_atBot.comp h3).const_mul 2

theorem part1 : ∀ a : ℝ, 1 < a → a < 200 / 199 →
      Tendsto (fun x : ℕ => volume (Covered x (Real.log x ^ a))) atTop (nhds 0) := by
  intro a ha1 ha2
  set σ : ℝ := (1 - 1 / a + 1 / 200) / 2 with hσ
  have ha0 : 0 < a := by linarith
  have hinv1 : 1 / a < 1 := by rw [div_lt_one ha0]; exact ha1
  have hinv2 : 199 / 200 < 1 / a := by
    rw [lt_div_iff₀ ha0]; linarith
  have h0 : 0 < σ := by rw [hσ]; linarith
  have h1 : σ < 1 := by rw [hσ]; linarith
  have h2 : 2 * σ < 1 / 100 := by rw [hσ]; linarith
  have h3 : a * (1 - σ) < 1 := by
    have : 1 - σ < 1 / a := by rw [hσ]; linarith
    calc a * (1 - σ) < a * (1 / a) := by gcongr
      _ = 1 := by field_simp
  set C := (1 - (2 : ℝ) ^ (-σ))⁻¹ with hCdef
  have hC : 0 ≤ C := by
    have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_nonneg.2 (by linarith)
  set D := 4 * C / (1 - σ)
  have hT := (exp_lin_rpow_tendsto (c := 1 / 100 - 2 * σ) (D := D) (β := a * (1 - σ))
    (by linarith) h3).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hT' := ENNReal.tendsto_ofReal hT
  rw [ENNReal.ofReal_zero] at hT'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  refine (covered_vol_le x _).trans (ENNReal.ofReal_le_ofReal ?_)
  set L := Real.log x
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ x := by exact_mod_cast hx
      linarith
    rw [Real.le_log_iff_exp_le hx0]; exact this
  set y := L ^ a
  have hy1 : 1 ≤ y := Real.one_le_rpow hL1 ha0.le
  have hcard := card_smFS_le h0 h1 x y
  set N : ℕ := ⌊y⌋₊ + 1
  have hN : (N : ℝ) ≤ 2 * y := by
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ y)
    simp only [N]; push_cast; linarith
  have hNpow : (N : ℝ) ^ (1 - σ) ≤ 2 * L ^ (a * (1 - σ)) := by
    calc (N : ℝ) ^ (1 - σ) ≤ (2 * y) ^ (1 - σ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by linarith)
      _ = 2 ^ (1 - σ) * y ^ (1 - σ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 ^ (1 : ℝ) * y ^ (1 - σ) := by
          have : (2:ℝ) ^ (1 - σ) ≤ 2 ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (by linarith) _)
      _ = 2 * L ^ (a * (1 - σ)) := by
          rw [Real.rpow_one, Real.rpow_mul (by linarith)]
  have hxs : (x : ℝ) ^ σ = Real.exp (σ * L) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hr : approximationRadius x = Real.exp (-(1 / 100) * L) := by
    unfold approximationRadius
    rw [Real.rpow_def_of_pos hx0, mul_comm]; congr 1; ring
  set E := Real.exp (C * ((N : ℝ) ^ (1 - σ) / (1 - σ)))
  have hcard0 : (0 : ℝ) ≤ (smFS x y).card := Nat.cast_nonneg _
  have hE : E ≤ Real.exp (D / 2 * L ^ (a * (1 - σ))) := by
    apply Real.exp_le_exp.2
    simp only [D]
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    have : C * (N : ℝ) ^ (1 - σ) ≤ C * (2 * L ^ (a * (1 - σ))) := by gcongr
    have hh : 4 * C / (1 - σ) / 2 * L ^ (a * (1 - σ)) * (1 - σ) = C * (2 * L ^ (a * (1 - σ))) := by
      have hs : (1 - σ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  rw [hr]
  show ((smFS x y).card : ℝ) ^ 2 * (2 * Real.exp (-(1 / 100) * L)) ≤
    2 * Real.exp (-(1 / 100 - 2 * σ) * L + D * L ^ (a * (1 - σ)))
  calc ((smFS x y).card : ℝ) ^ 2 * (2 * Real.exp (-(1 / 100) * L))
      ≤ (Real.exp (σ * L) * Real.exp (D / 2 * L ^ (a * (1 - σ)))) ^ 2 *
          (2 * Real.exp (-(1 / 100) * L)) := by
        gcongr
        rw [← hxs]; exact hcard.trans (by gcongr)
    _ = 2 * Real.exp (-(1 / 100 - 2 * σ) * L + D * L ^ (a * (1 - σ))) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add,
          ← Real.exp_add]
        congr 2; push_cast; ring

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem pigeon_aux {r : ℝ} (hr : 0 < r) (s : Finset ℕ)
    (hpos : ∀ n ∈ s, 1 ≤ n) (hsep : ∀ a ∈ s, ∀ b ∈ s, b < a → (1 + r) * (b : ℝ) ≤ a) :
    ∀ M : ℝ, (∀ n ∈ s, (n : ℝ) ≤ M) → s.Nonempty → (1 + r) ^ (s.card - 1) ≤ M := by
  induction s using Finset.induction_on_max with
  | empty => intro M _ h; exact absurd h (by simp)
  | insert a s hlt ih =>
    intro M hM _
    have haM : (a : ℝ) ≤ M := hM a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem has]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.card_empty, zero_add, tsub_self, pow_zero]
      have : (1 : ℝ) ≤ a := by exact_mod_cast hpos a (by simp)
      linarith
    · have ih' := ih (fun n hn => hpos n (Finset.mem_insert_of_mem hn))
        (fun x hx z hz hxz => hsep x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz) hxz)
        (a / (1 + r)) (fun n hn => by
          rw [le_div_iff₀ (by linarith), mul_comm]
          exact hsep a (Finset.mem_insert_self a s) n (Finset.mem_insert_of_mem hn) (hlt n hn)) hs
      have hc : 1 ≤ s.card := Finset.card_pos.2 hs
      rw [le_div_iff₀ (by linarith)] at ih'
      rw [Nat.add_sub_cancel]
      calc (1 + r) ^ s.card = (1 + r) ^ (s.card - 1) * (1 + r) := by
            rw [← pow_succ]; congr 1; omega
        _ ≤ M := by linarith

theorem pigeon {r X : ℝ} (hr : 0 < r) (s : Finset ℕ) (hpos : ∀ n ∈ s, 1 ≤ n)
    (hX : ∀ n ∈ s, (n : ℝ) ≤ X) (hs : s.Nonempty) (hbig : X < (1 + r) ^ (s.card - 1)) :
    ∃ a ∈ s, ∃ b ∈ s, b < a ∧ (a : ℝ) < (1 + r) * b := by
  by_contra hcon
  push Not at hcon
  have := pigeon_aux hr s hpos hcon X hX hs
  linarith

theorem choose_le_card (x : ℕ) (y : ℝ) (k : ℕ) (hk : ⌊y⌋₊ ^ k ≤ x) :
    (Nat.primeCounting ⌊y⌋₊).choose k ≤ (smFS x y).card := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun s => ∏ p ∈ s, p) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hs.1 hp)
    have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hpr p hp).pos
    rw [Finset.mem_coe, mem_smFS]
    refine ⟨⟨hpos, ?_⟩, hpos, ?_⟩
    · refine le_trans ?_ hk
      rw [← hs.2]
      exact Finset.prod_le_pow_card _ _ _ fun p hp => Nat.le_of_mem_primesLE (hs.1 hp)
    · intro q hq hqd
      obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hqd
      have := (Nat.prime_dvd_prime_iff_eq hq (hpr p hp)).1 hqp
      subst this
      have := Nat.le_of_mem_primesLE (hs.1 hp)
      have hy : (0 : ℝ) ≤ y := by
        by_contra hneg
        push Not at hneg
        have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
        have := hq.two_le
        omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hy)
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
    have h1 := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primesLE (hs.1 hp))
    have h2 := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primesLE (ht.1 hp))
    simp only at hst
    rw [← h1, ← h2, hst]

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem pi_big {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) :
    ∀ᶠ y : ℝ in atTop, 2 * y ^ θ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  have E1 := (isLittleO_log_rpow_atTop (r := 1 - θ) (by linarith)).bound
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have E2 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [E1, E2, eventually_ge_atTop 16] with y h1 h2 h3
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 < Real.log y := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hlog0.le, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at h1
  rw [Real.norm_of_nonneg hlog0.le, id, Real.norm_of_nonneg hy0.le] at h2
  refine le_trans ?_ (Chebyshev.pi_ge' (by linarith))
  rw [le_div_iff₀ hlog0]
  have hyθ : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
  have hprod : y ^ θ * y ^ (1 - θ) = y := by
    rw [← Real.rpow_add hy0]; simp
  have hA : 2 * y ^ θ * Real.log y ≤ y / 4 := by
    have := mul_le_mul_of_nonneg_left h1 hyθ
    nlinarith
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hB : Real.log (y + 2) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  nlinarith

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem one_add_pow_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    Real.exp (n * r / 2) ≤ (1 + r) ^ n := by
  have hl : r / 2 ≤ Real.log (1 + r) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + r by linarith)
    have h2 : r / 2 ≤ 1 - (1 + r)⁻¹ := by
      rw [show 1 - (1 + r)⁻¹ = r / (1 + r) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  rw [← Real.exp_log (show 0 < 1 + r by linarith), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)

theorem key_count {a θ δ L : ℝ} (ha : 1 < a) (hθ1 : θ < 1) (hθa : 1 ≤ a * θ)
    (hδ : δ = θ - 1 / a - 1 / 100) (hL : 3 ≤ L)
    (hpi : 2 * (L ^ a) ^ θ ≤ (Nat.primeCounting ⌊L ^ a⌋₊ : ℝ))
    (hG : a * θ * Real.log L + Real.log 3 + 1 ≤ δ * L)
    (hG2 : 2 * a * Real.log L ≤ L) :
    ∃ k : ℕ, (⌊L ^ a⌋₊ : ℝ) ^ k ≤ Real.exp L ∧
      3 * L * Real.exp (L / 100) ≤ ((Nat.primeCounting ⌊L ^ a⌋₊).choose k : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9; linarith
  set y := L ^ a with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hL0 _
  have hlogy : Real.log y = a * Real.log L := Real.log_rpow hL0 a
  set k := ⌊L / (a * Real.log L)⌋₊ with hk
  have hal : 0 < a * Real.log L := by positivity
  have hk1 : (k : ℝ) ≤ L / (a * Real.log L) := Nat.floor_le (by positivity)
  have hk2 : L / (a * Real.log L) < k + 1 := Nat.lt_floor_add_one _
  have hkL : (k : ℝ) ≤ L := by
    refine hk1.trans ?_
    have : 1 ≤ a * Real.log L := by nlinarith
    rw [div_le_iff₀ hal]; nlinarith
  have hkpos : 1 ≤ k := by
    have : 2 ≤ L / (a * Real.log L) := by rw [le_div_iff₀ hal]; linarith
    have : (1 : ℝ) < k := by linarith
    exact_mod_cast this.le
  refine ⟨k, ?_, ?_⟩
  · have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    calc (⌊y⌋₊ : ℝ) ^ k ≤ y ^ k := by gcongr
      _ = Real.exp (k * Real.log y) := by
          rw [Real.exp_nat_mul, Real.exp_log hy0]
      _ ≤ Real.exp L := by
          apply Real.exp_le_exp.2
          rw [hlogy]
          have := mul_le_mul_of_nonneg_right hk1 hal.le
          rwa [div_mul_cancel₀ _ hal.ne'] at this
  · set m := Nat.primeCounting ⌊y⌋₊
    have hyθ : y ^ θ = L ^ (a * θ) := by rw [hy, ← Real.rpow_mul hL0.le]
    have hLle : L ≤ y ^ θ := by
      rw [hyθ]
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (a * θ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθa
    have hmk : (L ^ (a * θ)) ≤ ((m + 1 - k : ℕ) : ℝ) := by
      have hkm : k ≤ m := by
        have : (k : ℝ) ≤ m := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, ← hyθ]; linarith
    have hkpos' : (0 : ℝ) < k := by exact_mod_cast hkpos
    -- choose lower bound
    have hch : (((m + 1 - k : ℕ) : ℝ) / k) ^ k ≤ (m.choose k : ℝ) := by
      refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k m)
      rw [div_pow]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le_pow k
    have hbase : L ^ (a * θ - 1) ≤ ((m + 1 - k : ℕ) : ℝ) / k := by
      rw [le_div_iff₀ hkpos']
      calc L ^ (a * θ - 1) * k ≤ L ^ (a * θ - 1) * L := by
            gcongr
        _ = L ^ (a * θ) := by rw [← Real.rpow_add_one hL0.ne']; ring_nf
        _ ≤ _ := hmk
    refine le_trans ?_ (le_trans (pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hbase k) hch)
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_nat_mul]
    have e3 : 3 * L * Real.exp (L / 100) = Real.exp (Real.log 3 + Real.log L + L / 100) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hL0]
    rw [e3]
    apply Real.exp_le_exp.2
    have hk3 : (L / (a * Real.log L) - 1) * ((a * θ - 1) * Real.log L) ≤
        k * (Real.log L * (a * θ - 1)) := by
      rw [mul_comm (Real.log L)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    have hk4 : (L / (a * Real.log L) - 1) * ((a * θ - 1) * Real.log L) =
        (θ - 1 / a) * L - (a * θ - 1) * Real.log L := by
      field_simp
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [hk4] at hk3
    rw [hδ] at hG
    nlinarith

end OMA.S_mo_480365

open Filter MeasureTheory Real

namespace OMA.S_mo_480365

theorem part2 : ∀ a : ℝ, 100 / 99 < a →
      ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
        1 < q ∧ q - 1 < approximationRadius x := by
  intro a ha
  have ha1 : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hinv : 1 / a < 99 / 100 := by rw [div_lt_iff₀ ha0]; linarith
  have hinv0 : 0 < 1 / a := by positivity
  set θ : ℝ := (1 + 1 / a + 1 / 100) / 2 with hθ
  set δ : ℝ := θ - 1 / a - 1 / 100 with hδ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hδ0 : 0 < δ := by rw [hδ, hθ]; linarith
  have hθa : 1 ≤ a * θ := by
    have : 1 / a ≤ θ := by rw [hθ]; linarith
    have := mul_le_mul_of_nonneg_left this ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at this
  have hpos : 0 < a * θ := by positivity
  have EL : ∀ᶠ L : ℝ in atTop, 3 ≤ L ∧ 2 * (L ^ a) ^ θ ≤ (Nat.primeCounting ⌊L ^ a⌋₊ : ℝ) ∧
      a * θ * Real.log L + Real.log 3 + 1 ≤ δ * L ∧ 2 * a * Real.log L ≤ L := by
    have P1 := (tendsto_rpow_atTop ha0).eventually (pi_big hθ0 hθ1)
    have B1 := Real.isLittleO_log_id_atTop.bound (show 0 < δ / (4 * (a * θ)) by positivity)
    have B2 := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (2 * a) by positivity)
    filter_upwards [P1, B1, B2, eventually_ge_atTop 3,
      eventually_ge_atTop ((Real.log 3 + 1) * 2 / δ)] with L p1 b1 b2 h3 h4
    have hL0 : 0 < L := by linarith
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog0, id, Real.norm_of_nonneg hL0.le] at b1 b2
    refine ⟨h3, p1, ?_, ?_⟩
    · have e1 : a * θ * Real.log L ≤ δ * L / 4 := by
        have := mul_le_mul_of_nonneg_left b1 hpos.le
        calc a * θ * Real.log L ≤ a * θ * (δ / (4 * (a * θ)) * L) := this
          _ = δ * L / 4 := by field_simp
      have e2 : Real.log 3 + 1 ≤ δ * L / 2 := by
        rw [div_le_iff₀ hδ0] at h4; linarith
      have : 0 ≤ δ * L := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * a by linarith)
      calc 2 * a * Real.log L ≤ 2 * a * (1 / (2 * a) * L) := this
        _ = L := by field_simp
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually EL,
    eventually_ge_atTop 1] with x hx hx1
  obtain ⟨hL3, hpi, hG, hG2⟩ := hx
  simp only [Function.comp] at hL3 hpi hG hG2
  set L := Real.log x
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxL : Real.exp L = x := Real.exp_log hx0
  obtain ⟨k, hk1, hk2⟩ := key_count ha1 hθ1 hθa hδ hL3 hpi hG hG2
  set y := L ^ a
  have hkx : ⌊y⌋₊ ^ k ≤ x := by
    rw [hxL] at hk1; exact_mod_cast hk1
  have hcard := choose_le_card x y k hkx
  set S := smFS x y
  have hcardR : 3 * L * Real.exp (L / 100) ≤ (S.card : ℝ) :=
    hk2.trans (by exact_mod_cast hcard)
  set r := Real.exp (-(1 / 100) * L) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hrr : Real.exp (L / 100) * r = 1 := by
    rw [hr, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hcr : 3 * L ≤ (S.card : ℝ) * r := by
    have := mul_le_mul_of_nonneg_right hcardR hr0.le
    rw [mul_assoc, hrr, mul_one] at this; exact this
  have hc1 : 1 ≤ S.card := by
    have : (0 : ℝ) < S.card := by
      have : 0 < 3 * L * Real.exp (L / 100) := by positivity
      linarith
    exact_mod_cast this
  have hne : S.Nonempty := Finset.card_pos.1 hc1
  have hbig : (x : ℝ) < (1 + r) ^ (S.card - 1) := by
    refine lt_of_lt_of_le ?_ (one_add_pow_ge hr0 hr1 _)
    rw [← hxL]
    apply Real.exp_lt_exp.2
    rw [Nat.cast_sub hc1, Nat.cast_one]
    nlinarith
  obtain ⟨p, hp, q, hq, hqp, hlt⟩ := pigeon hr0 S (fun n hn => (mem_smFS.1 hn).1.1)
    (fun n hn => by exact_mod_cast (mem_smFS.1 hn).1.2) hne hbig
  obtain ⟨⟨hp1, hpx⟩, hps⟩ := mem_smFS.1 hp
  obtain ⟨⟨hq1, hqx⟩, hqs⟩ := mem_smFS.1 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqp' : (q : ℝ) < p := by exact_mod_cast hqp
  have happrox : approximationRadius x = r := by
    unfold approximationRadius
    rw [Real.rpow_def_of_pos hx0, mul_comm, hr]; congr 1; ring
  refine ⟨(p : ℝ) / q, ⟨⟨p, q, hpx, hqx, hps, hqs, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hq0]; linarith
  · rw [div_le_iff₀ hq0]; nlinarith
  · rw [one_lt_div hq0]; exact hqp'
  · rw [happrox, sub_lt_iff_lt_add, div_lt_iff₀ hq0]; linarith

theorem fullClaim :
    (∀ a : ℝ, 1 < a → a < 200 / 199 →
      Tendsto (fun x : ℕ => volume (Covered x (Real.log x ^ a))) atTop (nhds 0)) ∧
    (∀ a : ℝ, 100 / 99 < a →
      ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
        1 < q ∧ q - 1 < approximationRadius x) := ⟨part1, part2⟩

end OMA.S_mo_480365


theorem OMA.solution : type_of% @OMA.S_mo_480365.main := OMA.S_mo_480365.fullClaim

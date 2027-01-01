import OMAStatements.S_mo_511838_c2
import Mathlib

namespace P511838
open OMA.S_mo_511838_c2 Filter

lemma gaps_form (n : ℕ) {x : ℝ} (hx : x ∈ gaps n) :
    ∃ k : ℕ, 1 ≤ k ∧ x = k / (Nat.lcmUpto n : ℝ) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hL : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have h : sumOf c n = ((∑ i ∈ Finset.Icc 2 n, c i * (Nat.lcmUpto n / i) : ℕ) : ℝ) / Nat.lcmUpto n := by
    unfold sumOf
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hd : i ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨by omega, hi.2⟩)
    have hi0 : (i : ℝ) ≠ 0 := by
      have : i ≠ 0 := by omega
      exact_mod_cast this
    rw [Nat.cast_div hd hi0]
    field_simp
  set a := ∑ i ∈ Finset.Icc 2 n, c i * (Nat.lcmUpto n / i)
  rw [h, div_lt_one hL] at hc
  have hc' : a < Nat.lcmUpto n := by exact_mod_cast hc
  refine ⟨Nat.lcmUpto n - a, by omega, ?_⟩
  rw [h, Nat.cast_sub hc'.le, sub_div, div_self hL.ne']

lemma least (n : ℕ) : IsLeast (gaps n) (gap n) := by
  classical
  have hL : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have hne : ∃ k : ℕ, (k / (Nat.lcmUpto n : ℝ)) ∈ gaps n := by
    have h0 : (1 : ℝ) ∈ gaps n := ⟨fun _ => 0, by simp [sumOf], by simp [sumOf]⟩
    obtain ⟨k, -, hk⟩ := gaps_form n h0
    exact ⟨k, hk ▸ h0⟩
  have h : IsLeast (gaps n) ((Nat.find hne : ℕ) / (Nat.lcmUpto n : ℝ)) := by
    refine ⟨Nat.find_spec hne, fun x hx => ?_⟩
    obtain ⟨k, -, rfl⟩ := gaps_form n hx
    have : Nat.find hne ≤ k := Nat.find_min' hne hx
    gcongr
  have h2 : gap n = _ := h.csInf_eq
  rwa [h2]

lemma low (n : ℕ) : 1 / (Nat.lcmUpto n : ℝ) ≤ gap n := by
  obtain ⟨k, hk, h⟩ := gaps_form n (least n).1
  rw [h]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  gcongr

lemma inv_neg {q m : ℕ} (hm : 2 ≤ m) (h : q.Coprime m) : ∃ r < m, m ∣ 1 + r * q := by
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨(-(q : ZMod m)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id, neg_mul, mul_comm, ZMod.coe_mul_inv_eq_one q h]
  simp

/-- Simultaneous partial fractions for pairwise coprime moduli. -/
lemma crt {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 2 ≤ m i) (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (m i).Coprime (m j)) :
    ∃ (r : ι → ℕ) (D : ℕ), 1 ≤ D ∧ D ≤ s.card ∧
      1 + ∑ i ∈ s, r i * ∏ j ∈ s.erase i, m j = (∏ i ∈ s, m i) * D := by
  have h1 : ∀ i, ∃ r : ℕ, i ∈ s → r < m i ∧ m i ∣ 1 + r * ∏ j ∈ s.erase i, m j := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨r, hr, hr'⟩ := inv_neg (q := ∏ j ∈ s.erase i, m j) (hm i hi)
        (Nat.Coprime.prod_left fun j hj => hc j (Finset.mem_of_mem_erase hj) i hi
          (Finset.ne_of_mem_erase hj))
      exact ⟨r, fun _ => ⟨hr, hr'⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using h1
  have hdvd : (∏ i ∈ s, m i) ∣ 1 + ∑ i ∈ s, r i * ∏ j ∈ s.erase i, m j := by
    refine Finset.prod_dvd_of_isRelPrime (fun i hi j hj hij => ?_) fun i hi => ?_
    · exact Nat.coprime_iff_isRelPrime.1 (hc i hi j hj hij)
    · rw [← Finset.add_sum_erase _ _ hi, ← add_assoc]
      refine dvd_add (hr i hi).2 (Finset.dvd_sum fun j hj => ?_)
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, hi⟩)) _
  obtain ⟨D, hD⟩ := hdvd
  have hpos : ∀ i ∈ s, 0 < m i := fun i hi => by have := hm i hi; omega
  have hQ : 0 < ∏ i ∈ s, m i := Finset.prod_pos hpos
  refine ⟨r, D, ?_, ?_, hD⟩
  · rcases Nat.eq_zero_or_pos D with h | h
    · rw [h] at hD; omega
    · exact h
  · have h2 : ∀ i ∈ s, r i * ∏ j ∈ s.erase i, m j + 1 ≤ ∏ j ∈ s, m j := by
      intro i hi
      rw [← Finset.mul_prod_erase s m hi]
      have h3 : 0 < ∏ j ∈ s.erase i, m j :=
        Finset.prod_pos fun j hj => hpos j (Finset.mem_of_mem_erase hj)
      have h4 := (hr i hi).1
      nlinarith
    have h5 := Finset.sum_le_sum h2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one] at h5
    have h6 : 1 ≤ s.card := hs.card_pos
    have h7 : (∏ i ∈ s, m i) * D ≤ (∏ i ∈ s, m i) * s.card := by
      rw [← hD, mul_comm _ s.card]; omega
    exact Nat.le_of_mul_le_mul_left h7 hQ

lemma up (P n : ℕ) (hP : 2 ≤ P) (hn : P * Nat.primeCounting P ≤ n) :
    gap n ≤ 1 / (Nat.lcmUpto P : ℝ) := by
  classical
  set s := Nat.primesLE P with hs
  have hmem : ∀ p ∈ s, p.Prime ∧ p ≤ P := fun p hp =>
    ⟨Nat.prime_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  let m : ℕ → ℕ := fun p => p ^ p.log P
  have hm2 : ∀ p ∈ s, 2 ≤ m p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    calc 2 ≤ p := h1.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ p.log P := Nat.pow_le_pow_right h1.pos (Nat.log_pos h1.one_lt h2)
  have hmP : ∀ p, m p ≤ P := fun p => Nat.pow_log_le_self p (by omega)
  have hsne : s.Nonempty := ⟨2, by rw [hs, Nat.mem_primesLE]; exact ⟨hP, Nat.prime_two⟩⟩
  obtain ⟨r, D, hD1, hD2, hD⟩ := crt s hsne m hm2 (fun p hp q hq hpq =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hmem p hp).1 (hmem q hq).1).2 hpq))
  rw [Nat.primesLE_card_eq_primeCounting] at hD2
  have hL : Nat.lcmUpto P = ∏ p ∈ s, m p := Nat.lcmUpto_eq_prod_pow_log P
  rw [← hL] at hD
  have hL0 : (0 : ℝ) < Nat.lcmUpto P := by exact_mod_cast Nat.lcmUpto_pos P
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hsum : sumOf (fun i => ∑ p ∈ s, if m p * D = i then r p else 0) n =
      1 - 1 / ((Nat.lcmUpto P : ℝ) * D) := by
    have e1 : sumOf (fun i => ∑ p ∈ s, if m p * D = i then r p else 0) n =
        ∑ p ∈ s, (r p : ℝ) / (m p * D) := by
      unfold sumOf
      push_cast
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hin : m p * D ∈ Finset.Icc 2 n := by
        rw [Finset.mem_Icc]
        refine ⟨?_, (Nat.mul_le_mul (hmP p) hD2).trans hn⟩
        have := hm2 p hp
        nlinarith
      rw [Finset.sum_eq_single (m p * D)]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · exact fun h => absurd hin h
    rw [e1]
    have hD' : (1 : ℝ) + ∑ p ∈ s, (r p : ℝ) * ∏ q ∈ s.erase p, (m q : ℝ) = Nat.lcmUpto P * D := by
      exact_mod_cast hD
    have e2 : ∑ p ∈ s, (r p : ℝ) / (m p * D) =
        (∑ p ∈ s, (r p : ℝ) * ∏ q ∈ s.erase p, (m q : ℝ)) / (Nat.lcmUpto P * D) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : (Nat.lcmUpto P : ℝ) = m p * ∏ q ∈ s.erase p, (m q : ℝ) := by
        rw [hL, ← Finset.mul_prod_erase s m hp]; push_cast; rfl
      have h2 : (m p : ℝ) ≠ 0 := by
        have := hm2 p hp
        have : m p ≠ 0 := by omega
        exact_mod_cast this
      have h3 : ∏ q ∈ s.erase p, (m q : ℝ) ≠ 0 := by
        intro h; rw [h, mul_zero] at h1; exact hL0.ne' h1
      rw [h1]
      field_simp
    rw [e2, eq_sub_iff_add_eq, ← add_div, add_comm, hD', div_self (by positivity)]
  have hg : 1 / ((Nat.lcmUpto P : ℝ) * D) ∈ gaps n := by
    refine ⟨fun i => ∑ p ∈ s, if m p * D = i then r p else 0, ?_, ?_⟩
    · rw [hsum]
      have : 0 < 1 / ((Nat.lcmUpto P : ℝ) * D) := by positivity
      linarith
    · rw [hsum]; ring
  refine ((least n).2 hg).trans ?_
  apply one_div_le_one_div_of_le hL0
  have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  nlinarith

lemma asy : ∃ N : ℕ, ∀ n ≥ N, √(n * Real.log n) / 6 ≤ Real.log (1 / gap n) ∧
      Real.log (1 / gap n) ≤ 6 * n := by
  have hlog2 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have A : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1/2) (by norm_num),
      eventually_ge_atTop 2] with x hx h2
    refine hx.trans ?_
    have := Real.log_pos (show (1 : ℝ) < x by linarith)
    gcongr
    linarith
  have B : ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.psi x := by
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_id)).bound (show (0 : ℝ) < 1 / 10 by norm_num)
    filter_upwards [h, eventually_ge_atTop 20] with x hx h2
    simp only [Function.comp, id, Real.norm_eq_abs] at hx
    have h3 := (le_abs_self _).trans hx
    rw [abs_of_nonneg (by linarith)] at h3
    have h4 := Chebyshev.psi_ge' (x := x) (by linarith)
    have h5 := Real.log_two_gt_d9
    nlinarith
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : ∀ᶠ n : ℕ in atTop, 9 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 9
  have hX : ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ √(n * Real.log n) / 3 := by
    filter_upwards [hl] with n hn
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    have : 3 ≤ √(Real.log n) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hT : Tendsto (fun n : ℕ => √(n * Real.log n) / 3) atTop atTop :=
    tendsto_atTop_mono' _ hX (Real.tendsto_sqrt_atTop.comp hnat)
  have := (hT.eventually A).and ((hT.eventually B).and (hX.and (hl.and
    ((hT.eventually_ge_atTop 2).and (eventually_ge_atTop 2)))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 this
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN n hn
  set x := √(n * Real.log n) / 3 with hx
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hx2 : x ^ 2 = n * Real.log n / 9 := by
    rw [hx, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hlx : Real.log n / 2 ≤ Real.log x := by
    rw [← Real.log_sqrt hn0.le]
    exact Real.log_le_log (Real.sqrt_pos.2 hn0) h3
  have hxpos : 0 < x := by linarith
  have hP : ⌊x⌋₊ * Nat.primeCounting ⌊x⌋₊ ≤ n := by
    have : (⌊x⌋₊ : ℝ) * Nat.primeCounting ⌊x⌋₊ ≤ n := by
      calc (⌊x⌋₊ : ℝ) * Nat.primeCounting ⌊x⌋₊ ≤ x * (2 * x / Real.log x) := by
            gcongr
            exact Nat.floor_le hxpos.le
        _ = 2 * x ^ 2 / Real.log x := by ring
        _ ≤ 2 * x ^ 2 / (Real.log n / 2) := by gcongr
        _ = 4 / 9 * n := by rw [hx2]; field_simp; norm_num
        _ ≤ n := by linarith
    exact_mod_cast this
  have hu := up ⌊x⌋₊ n (Nat.le_floor (by exact_mod_cast h5)) hP
  have hlo := low n
  have hL0 : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have hL1 : (0 : ℝ) < Nat.lcmUpto ⌊x⌋₊ := by exact_mod_cast Nat.lcmUpto_pos _
  have hg : 0 < gap n := lt_of_lt_of_le (by positivity) hlo
  constructor
  · have e : Chebyshev.psi x ≤ Real.log (1 / gap n) := by
      rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
      refine Real.log_le_log hL1 ?_
      rw [le_div_iff₀ hg]
      rw [le_div_iff₀ hL1] at hu
      linarith
    have : √(n * Real.log n) / 6 = x / 2 := by rw [hx]; ring
    linarith
  · have e : Real.log (1 / gap n) ≤ Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_log_lcmUpto]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hg]
      rw [div_le_iff₀ hL0] at hlo
      linarith
    have h7 := Chebyshev.psi_le_const_mul_self hn0.le
    nlinarith

end P511838

theorem OMA.solution : type_of% @OMA.S_mo_511838_c2.main :=
  ⟨P511838.least, P511838.low, P511838.up, P511838.asy⟩

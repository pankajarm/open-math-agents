import OMAStatements.S_mo_460457
import Mathlib

namespace OMA_H_S
open OMA.S_mo_460457 Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma alg_dag (a : ℤ → ℚ_[p]) (h : IsAlgLaurent p a) : IsDaggerLaurent p a := by
  obtain ⟨N, hN⟩ := h
  set S : ℝ := ∑ n ∈ Finset.Icc (-(N:ℤ)) N, ‖a n‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(S+1) * 2^N, 1/2, by positivity, by norm_num, by norm_num, fun n => ?_⟩
  by_cases hn : N ≤ n.natAbs
  · rw [hN n hn, norm_zero]; positivity
  · have h1 : ‖a n‖ ≤ S := by
      apply Finset.single_le_sum (f := fun n => ‖a n‖) (fun _ _ => norm_nonneg _)
      rw [Finset.mem_Icc]; omega
    have h2 : (1:ℝ) ≤ 2^N * (1/2)^n.natAbs := by
      have : (1/2 : ℝ)^N ≤ (1/2)^n.natAbs := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc (1:ℝ) = 2^N * (1/2)^N := by rw [← mul_pow]; norm_num
        _ ≤ _ := by gcongr
    calc ‖a n‖ ≤ (S+1) * 1 := by linarith
      _ ≤ (S+1) * (2^N * (1/2)^n.natAbs) := by gcongr
      _ = _ := by ring

lemma dag_tate (a : ℤ → ℚ_[p]) (h : IsDaggerLaurent p a) : IsTateLaurent p a := by
  obtain ⟨C, r, hC, hr, hr1, hb⟩ := h
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hr1
  refine ⟨N, fun n hn => lt_of_le_of_lt (hb n) ?_⟩
  have : r^n.natAbs ≤ r^N := pow_le_pow_of_le_one hr.le hr1.le hn
  have h2 := (lt_div_iff₀ hC).1 (lt_of_le_of_lt this hN)
  linarith

lemma dag_D (a : ℤ → ℚ_[p]) (h : IsDaggerLaurent p a) : IsDaggerLaurent p (OMA.S_mo_460457.logDeriv p a) := by
  obtain ⟨C, r, hC, hr, hr1, hb⟩ := h
  refine ⟨C, r, hC, hr, hr1, fun n => le_trans ?_ (hb n)⟩
  unfold OMA.S_mo_460457.logDeriv
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one n)

noncomputable def prim (g : ℤ → ℚ_[p]) : ℤ → ℚ_[p] := fun n => g n / (n:ℚ_[p])

lemma D_prim (g : ℤ → ℚ_[p]) (n : ℤ) (hn : n ≠ 0) : OMA.S_mo_460457.logDeriv p (prim g) n = g n := by
  have : (n:ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  unfold OMA.S_mo_460457.logDeriv prim; field_simp

lemma D_prim0 (g : ℤ → ℚ_[p]) (h : g 0 = 0) : OMA.S_mo_460457.logDeriv p (prim g) = g := by
  funext n
  by_cases hn : n = 0
  · subst hn; simp [OMA.S_mo_460457.logDeriv, h]
  · exact D_prim g n hn

lemma inv_norm (n : ℤ) : ‖(n:ℚ_[p])‖⁻¹ ≤ (n.natAbs : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  have h0 : (n:ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  have hpos : 0 < ‖(n:ℚ_[p])‖ := norm_pos_iff.2 h0
  have key : ¬ ‖(n:ℚ_[p])‖ < (n.natAbs:ℝ)⁻¹ := by
    intro hlt
    have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
    have e : ‖(n:ℚ_[p])‖ = (p:ℝ)^(-(padicValInt p n : ℤ)) := by
      have := Padic.norm_eq_zpow_neg_valuation h0
      rw [this, Padic.valuation_intCast]
    have hd : (p:ℤ)^(padicValInt p n) ∣ n := padicValInt_dvd n
    have hle : p^(padicValInt p n) ≤ n.natAbs := by
      apply Nat.le_of_dvd (by omega)
      have := Int.natAbs_dvd_natAbs.2 hd
      simpa [Int.natAbs_pow] using this
    rw [e, zpow_neg, zpow_natCast] at hlt
    have hp : (0:ℝ) < (p:ℝ)^(padicValInt p n) := by
      have := (Fact.out : p.Prime).pos
      positivity
    have : (p:ℝ)^(padicValInt p n) ≤ (n.natAbs:ℝ) := by exact_mod_cast hle
    exact absurd hlt (not_lt.2 (inv_anti₀ hp this))
  have := inv_anti₀ (by
    have : 0 < n.natAbs := by omega
    positivity) (not_lt.1 key)
  rwa [inv_inv] at this

lemma dag_prim (g : ℤ → ℚ_[p]) (h : IsDaggerLaurent p g) : IsDaggerLaurent p (prim g) := by
  obtain ⟨C, r, hC, hr, hr1, hb⟩ := h
  set s : ℝ := (1+r)/2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs]; linarith
  have hrs : r/s < 1 := by rw [div_lt_one hs0, hs]; linarith
  have ht := tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr.le hs0.le) hrs
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hM' : ∀ k : ℕ, (k:ℝ) * (r/s)^k ≤ M := fun k => hM ⟨k, rfl⟩
  have hM0 : 0 ≤ M := by simpa using hM' 0
  refine ⟨C*(M+1), s, by positivity, hs0, hs1, fun n => ?_⟩
  unfold prim
  rw [norm_div, div_eq_inv_mul]
  calc ‖(n:ℚ_[p])‖⁻¹ * ‖g n‖ ≤ (n.natAbs:ℝ) * (C * r^n.natAbs) :=
        mul_le_mul (inv_norm n) (hb n) (norm_nonneg _) (by positivity)
    _ = C * ((n.natAbs:ℝ) * (r/s)^n.natAbs) * s^n.natAbs := by
        rw [div_pow]; field_simp
    _ ≤ C*(M+1) * s^n.natAbs := by
        gcongr
        linarith [hM' n.natAbs]

lemma alg_prim (g : ℤ → ℚ_[p]) (h : IsAlgLaurent p g) : IsAlgLaurent p (prim g) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => by simp [prim, hN n hn]⟩

lemma counter : ∃ g, IsTateLaurent p g ∧ g 0 = 0 ∧
        ¬ ∃ f, IsTateLaurent p f ∧ OMA.S_mo_460457.logDeriv p f = g := by
  classical
  have hp := (Fact.out : p.Prime)
  set g : ℤ → ℚ_[p] := fun n => if ∃ k : ℕ, n = (p:ℤ)^k then (n:ℚ_[p]) else 0 with hg
  refine ⟨g, ?_, ?_, ?_⟩
  · intro ε hε
    have hp1 : ((p:ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hp1
    refine ⟨p^K+1, fun n hn => ?_⟩
    simp only [hg]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
      have hk : K ≤ k := by
        by_contra hc
        have : p^k ≤ p^K := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      push_cast
      rw [Padic.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hp1.le hk) hK
    · simpa using hε
  · simp [hg]
  · rintro ⟨f, hf, hD⟩
    obtain ⟨N, hN⟩ := hf 1 one_pos
    have h1 : N ≤ ((p:ℤ)^N).natAbs := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self hp.one_lt).le
    have h2 := congrFun hD ((p:ℤ)^N)
    have h3 : g ((p:ℤ)^N) = (((p:ℤ)^N : ℤ) : ℚ_[p]) := by
      simp only [hg]; rw [if_pos ⟨N, rfl⟩]
    rw [h3] at h2
    unfold OMA.S_mo_460457.logDeriv at h2
    have h4 : (((p:ℤ)^N : ℤ) : ℚ_[p]) ≠ 0 := by
      have : (p:ℤ)^N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      exact_mod_cast this
    have h5 : f ((p:ℤ)^N) = 1 := mul_left_cancel₀ h4 (by rw [h2, mul_one])
    have := hN _ h1
    rw [h5, norm_one] at this
    exact lt_irrefl _ this

variable {K : Type} [Field K] [CharZero K] (a b : K)

lemma dform (R : K[X]) : ellipticDiff a b R =
    derivative R * X^3 + C a * (derivative R * X) + C b * derivative R
      + C (2:K)⁻¹ * (C 3 * (R * X^2) + C a * R) := by
  unfold ellipticDiff ellipticPoly
  simp [derivative_pow]
  ring

lemma coeff_top (R : K[X]) (n k : ℕ) (h : R.natDegree ≤ n) (hk : n+2 ≤ k) :
    (ellipticDiff a b R).coeff k = if k = n+2 then ((n:K) + 3/2) * R.coeff n else 0 := by
  have z : ∀ m, n < m → R.coeff m = 0 := fun m hm => coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  have h1 : (derivative R * X^3).coeff (j+2) = (j:K) * R.coeff j := by
    rw [coeff_mul_X_pow']
    rcases j with _ | j
    · simp
    · rw [if_pos (by omega), show j+1+2-3 = j by omega, coeff_derivative]
      push_cast; ring
  have h2 : (derivative R * X).coeff (j+2) = 0 := by
    rw [coeff_mul_X, coeff_derivative, z _ (by omega), zero_mul]
  have h3 : (derivative R).coeff (j+2) = 0 := by
    rw [coeff_derivative, z _ (by omega), zero_mul]
  rw [dform]
  simp only [coeff_add, coeff_C_mul, h1, h2, h3, coeff_mul_X_pow, z (j+2) (by omega)]
  by_cases hj : j = n
  · subst hj; rw [if_pos rfl]; ring
  · rw [if_neg (by omega), z j (by omega)]; ring

lemma ne32 (n : ℕ) : ((n:K) + 3/2) ≠ 0 := by
  intro h
  have : ((2*n+3 : ℕ) : K) = 0 := by
    push_cast
    linear_combination (2:K) * h
  rw [Nat.cast_eq_zero] at this
  omega

lemma dsub (Q R : K[X]) : ellipticDiff a b (Q - R) = ellipticDiff a b Q - ellipticDiff a b R := by
  unfold ellipticDiff; rw [derivative_sub]; ring

lemma dadd (Q R : K[X]) : ellipticDiff a b (Q + R) = ellipticDiff a b Q + ellipticDiff a b R := by
  unfold ellipticDiff; rw [derivative_add]; ring

lemma ex (d : ℕ) : ∀ P : K[X], (∀ k, d ≤ k → P.coeff k = 0) →
    ∃ c0 c1 : K, ∃ Q : K[X], P = C c0 + C c1 * X + ellipticDiff a b Q := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P hP
    by_cases hd : d ≤ 2
    · refine ⟨P.coeff 0, P.coeff 1, 0, ?_⟩
      have : ellipticDiff a b 0 = 0 := by simp [ellipticDiff]
      rw [this, add_zero]
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [hP _ (by omega)]
        simp [coeff_C, coeff_X]
    · obtain ⟨n, rfl⟩ : ∃ n, d = n+3 := ⟨d-3, by omega⟩
      set c := P.coeff (n+2) / ((n:K)+3/2) with hc
      have hR : (C c * X^n).natDegree ≤ n := natDegree_C_mul_X_pow_le c n
      obtain ⟨c0, c1, Q, hQ⟩ := ih (n+2) (by omega) (P - ellipticDiff a b (C c * X^n)) (by
        intro k hk
        rw [coeff_sub, coeff_top a b _ n k hR hk]
        split_ifs with h
        · subst h
          rw [coeff_C_mul_X_pow, if_pos rfl, hc, mul_div_cancel₀ _ (ne32 n), sub_self]
        · rw [hP k (by omega), sub_zero])
      refine ⟨c0, c1, Q + C c * X^n, ?_⟩
      rw [dadd, ← add_assoc, ← hQ, sub_add_cancel]

lemma inj (R : K[X]) (h : ∀ k, 2 ≤ k → (ellipticDiff a b R).coeff k = 0) : R = 0 := by
  by_contra hR
  have h1 := coeff_top a b R R.natDegree (R.natDegree+2) le_rfl le_rfl
  rw [if_pos rfl, h _ (by omega)] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact ne32 _ h2
  · exact hR (leadingCoeff_eq_zero.1 h2)

end OMA_H_S

open OMA_H_S OMA.S_mo_460457 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_460457.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    refine ⟨alg_dag, dag_tate, ?_, dag_D, ?_, ?_, ?_, counter⟩
    · rintro a ⟨N, hN⟩
      exact ⟨N, fun n hn => by simp [OMA.S_mo_460457.logDeriv, hN n hn]⟩
    · intro g hg
      constructor
      · intro h
        exact ⟨prim g, alg_prim g hg, D_prim0 g h⟩
      · rintro ⟨f, _, rfl⟩
        simp [OMA.S_mo_460457.logDeriv]
    · intro g hg
      constructor
      · intro h
        exact ⟨prim g, dag_prim g hg, D_prim0 g h⟩
      · rintro ⟨f, _, rfl⟩
        simp [OMA.S_mo_460457.logDeriv]
    · intro g hg
      refine ⟨fun n => if n = 0 then g 0 else 0, prim g, ⟨1, fun n hn => ?_⟩, dag_prim g hg, fun n => ?_, by simp⟩
      · have : n ≠ 0 := by omega
        simp [this]
      · by_cases hn : n = 0
        · subst hn; simp [OMA.S_mo_460457.logDeriv]
        · simp [hn, D_prim g n hn]
  · intro K _ _ a b
    constructor
    · unfold ellipticPoly
      simp [derivative_pow]
      simp only [map_ofNat]
      ring
    · intro P
      obtain ⟨c0, c1, Q, hQ⟩ := ex a b (P.natDegree+1) P
        (fun k hk => coeff_eq_zero_of_natDegree_lt (by omega))
      refine ⟨(c0, c1, Q), hQ, ?_⟩
      rintro ⟨d0, d1, R⟩ hR
      simp only at hR
      have e : ellipticDiff a b (R - Q) = C (c0 - d0) + C (c1 - d1) * X := by
        rw [dsub, map_sub, map_sub]
        linear_combination hQ - hR
      have hRQ : R = Q := by
        refine sub_eq_zero.1 (inj a b _ fun k hk => ?_)
        rw [e]
        obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
        simp [coeff_C, coeff_X]
      subst hRQ
      have e2 : C c0 + C c1 * X = C d0 + C d1 * X := by
        linear_combination hR - hQ
      have h0 := congrArg (fun q => coeff q 0) e2
      have h1 := congrArg (fun q => coeff q 1) e2
      simp at h0 h1
      rw [h0, h1]
  · intro K _ HB HG HT HB' HG' HT' _ _ _ _ _ _ _ _ _ _ _ _ i q i' q' fB fG fT hi hq hex hi' hq' hex' c1 c2 hB hT
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : q x = 0 := hT.1 (by rw [← c2, hx, map_zero, map_zero])
      obtain ⟨y, rfl⟩ := (hex x).1 h1
      have h2 : fB y = 0 := hi' (by rw [← c1, hx, map_zero])
      have : y = 0 := hB.1 (by rw [h2, map_zero])
      rw [this, map_zero]
    · intro z
      obtain ⟨t, ht⟩ := hT.2 (q' z)
      obtain ⟨x, rfl⟩ := hq t
      have h1 : q' (z - fG x) = 0 := by rw [map_sub, c2, ht, sub_self]
      obtain ⟨y, hy⟩ := (hex' _).1 h1
      obtain ⟨w, rfl⟩ := hB.2 y
      refine ⟨x + i w, ?_⟩
      rw [map_add, c1, hy, add_sub_cancel]

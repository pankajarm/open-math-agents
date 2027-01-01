import OMAStatements.S_mo_368850_c2
import Mathlib

open Polynomial PowerSeries OMA.S_mo_368850_c2

namespace W4hStir

private noncomputable abbrev u : ℚ[X]⟦X⟧ := 1 - E

private lemma dE : PowerSeries.derivative ℚ[X] E = -E := by
  ext1 n
  rw [PowerSeries.coeff_derivative, map_neg, E, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    show ((n : ℚ[X]) + 1) = Polynomial.C ((n : ℚ) + 1) by simp, ← Polynomial.C_mul,
    ← Polynomial.C_neg]
  congr 1
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma u_dvd : (PowerSeries.X : ℚ[X]⟦X⟧) ∣ u := by
  rw [PowerSeries.X_dvd_iff, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, E,
    PowerSeries.coeff_mk]
  simp

/-- `(1 - e^(-t))^j` is the generating function of the Stirling numbers -/
private lemma coeff_u (m : ℕ) : ∀ j : ℕ, PowerSeries.coeff m (u ^ j) =
    Polynomial.C ((-1) ^ (m + j) * j.factorial * Nat.stirlingSecond m j / m.factorial : ℚ) := by
  induction m with
  | zero =>
    intro j
    rcases j with _ | j
    · simp
    · have : PowerSeries.constantCoeff u = 0 := PowerSeries.X_dvd_iff.mp u_dvd
      simp [this]
  | succ m ih =>
    intro j
    rcases j with _ | j
    · simp [PowerSeries.coeff_one]
    · have h := PowerSeries.coeff_derivative (u ^ (j + 1)) m
      have hd : PowerSeries.derivative ℚ[X] (u ^ (j + 1)) =
          ((j + 1 : ℕ) : ℚ[X]⟦X⟧) * (u ^ j - u ^ (j + 1)) := by
        rw [PowerSeries.derivative_pow, map_sub, dE, Nat.add_sub_cancel,
          show PowerSeries.derivative ℚ[X] (1 : ℚ[X]⟦X⟧) = 0 by
            ext1 n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_one, if_neg (by omega)]; simp]
        simp only [u]; ring
      have hn : ((j + 1 : ℕ) : ℚ[X]⟦X⟧) = PowerSeries.C (Polynomial.C ((j : ℚ) + 1)) := by
        simp
      rw [hd, hn, PowerSeries.coeff_C_mul, map_sub, ih, ih,
        show ((m : ℚ[X]) + 1) = Polynomial.C ((m : ℚ) + 1) by simp,
        ← Polynomial.C_sub, ← Polynomial.C_mul] at h
      have hm : (m : ℚ) + 1 ≠ 0 := by positivity
      have hc : (Polynomial.C ((m : ℚ) + 1)) ≠ 0 := fun h => hm (Polynomial.C_eq_zero.mp h)
      apply mul_right_cancel₀ hc
      rw [← h, ← Polynomial.C_mul]
      congr 1
      have : (m.factorial : ℚ) ≠ 0 := by positivity
      rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring

private noncomputable abbrev w : ℚ[X]⟦X⟧ := 1 - y

private noncomputable def s (N : ℕ) : ℚ[X]⟦X⟧ :=
  ∑ k ∈ Finset.range N, (1 / (k + 1) : ℚ) • (w * u) ^ (k + 1)

private noncomputable def D (N : ℕ) : ℚ[X]⟦X⟧ :=
  ∑ j ∈ Finset.range N, (1 / ((j + 1) * (j + 2)) : ℚ) • (w ^ (j + 1) * u ^ j)

private lemma telescope (N : ℕ) :
    (1 - w * u) * s (N + 1) + w * u ^ 2 * D N + (1 / (N + 1) : ℚ) • (w * u) ^ (N + 2) = w * u := by
  induction N with
  | zero =>
    have h1 : (1 / (((0 : ℕ) : ℚ) + 1)) = 1 := by norm_num
    rw [s, D, Finset.sum_range_one, Finset.sum_range_zero, h1, one_smul, one_smul]
    ring
  | succ N ih =>
    rw [s, Finset.sum_range_succ, ← s, D, Finset.sum_range_succ, ← D]
    have e : (1 / (N + 1) : ℚ) • (w * u) ^ (N + 2) =
        (1 / ((N : ℚ) + 2)) • (w * u) ^ (N + 2) +
          (1 / (((N : ℚ) + 1) * (N + 2))) • (w * u) ^ (N + 2) := by
      rw [← add_smul]; congr 1; field_simp; ring
    rw [e] at ih
    push_cast
    rw [show ((N : ℚ) + 1 + 1) = N + 2 by ring]
    rw [Algebra.smul_def, Algebra.smul_def] at ih
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    generalize s (N + 1) = a at *
    generalize D N = b at *
    generalize algebraMap ℚ ℚ[X]⟦X⟧ (1 / ((N : ℚ) + 2)) = c at *
    generalize algebraMap ℚ ℚ[X]⟦X⟧ (1 / (((N : ℚ) + 1) * (N + 2))) = d at *
    generalize w = v at *
    generalize u = z at *
    linear_combination ih

private lemma wu_dvd (k : ℕ) : (PowerSeries.X : ℚ[X]⟦X⟧) ^ k ∣ (w * u) ^ k :=
  pow_dvd_pow_of_dvd (u_dvd.mul_left _) k

private lemma L_eq : 1 - (y + (1 - y) * E) = w * u := by simp only [w, u]; ring

private lemma log_dvd (N : ℕ) :
    (PowerSeries.X : ℚ[X]⟦X⟧) ^ N ∣ OMA.S_mo_368850_c2.log (y + (1 - y) * E) + s (N + 1) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_add, OMA.S_mo_368850_c2.log, map_neg, PowerSeries.coeff_mk, L_eq, s, map_sum, neg_add_eq_zero]
  refine Finset.sum_subset_zero_on_sdiff (fun k hk => ?_) (fun k hk => ?_) fun k _ => ?_
  · simp only [Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    rw [PowerSeries.coeff_smul, PowerSeries.X_pow_dvd_iff.mp (wu_dvd (k + 1)) m (by omega), smul_zero]
  · rw [PowerSeries.coeff_smul]

private lemma w_pow (j : ℕ) : w ^ j = PowerSeries.C ((1 - Polynomial.X : ℚ[X]) ^ j) := by
  simp [w, y]

private lemma psi_dvd (N : ℕ) : (PowerSeries.X : ℚ[X]⟦X⟧) ^ N ∣
    PowerSeries.derivative ℚ[X] (psi stirlingP) - D N := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_derivative, psi, PowerSeries.coeff_mk, if_neg (by omega),
    D, map_sum, stirlingP]
  have hsub : ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff m
      ((1 / ((j + 1) * (j + 2)) : ℚ) • (w ^ (j + 1) * u ^ j)) =
      ∑ j ∈ Finset.range N, PowerSeries.coeff m
      ((1 / ((j + 1) * (j + 2)) : ℚ) • (w ^ (j + 1) * u ^ j)) := by
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · simp only [Finset.mem_range] at hk ⊢; omega
    · simp only [Finset.mem_range, not_lt] at hk
      rw [PowerSeries.coeff_smul, w_pow, PowerSeries.coeff_C_mul, coeff_u,
        Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp
  rw [← hsub, show ((m : ℚ[X]) + 1) = Polynomial.C ((m : ℚ) + 1) by simp, smul_smul, Finset.smul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_smul, w_pow, PowerSeries.coeff_C_mul, coeff_u, Nat.add_sub_cancel,
    show (Polynomial.X - 1 : ℚ[X]) = (-1) * (1 - Polynomial.X) by ring, mul_pow,
    show ((-1 : ℚ[X]) ^ (j + 1)) = Polynomial.C ((-1 : ℚ) ^ (j + 1)) by simp]
  simp only [Polynomial.smul_eq_C_mul]
  have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((-1 : ℚ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have key : ((-1) ^ (m + 1) / (((m + 1 : ℕ) : ℚ) ^ 2 * (((m + 1 : ℕ) : ℚ) + 1)) *
      (((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) + 1) / (m.factorial : ℚ))) *
      (j.factorial * Nat.stirlingSecond m j / (((j : ℚ) + 1) * (j + 2))) * (-1) ^ (j + 1) *
      ((m : ℚ) + 1) = 1 / (((j : ℚ) + 1) * (j + 2)) *
      ((-1) ^ (m + j) * j.factorial * Nat.stirlingSecond m j / m.factorial) := by
    push_cast
    field_simp
    ring
  have := congrArg (fun q : ℚ => Polynomial.C q * (1 - Polynomial.X : ℚ[X]) ^ (j + 1)) key
  simp only [Polynomial.C_mul] at this ⊢
  linear_combination this

private lemma eq_stirling : IntegrandEq stirlingP := by
  rw [IntegrandEq, ← sub_eq_zero]
  ext1 m
  rw [map_zero]
  refine PowerSeries.X_pow_dvd_iff.mp ?_ m (Nat.lt_succ_self m)
  change PowerSeries.X ^ (m + 1) ∣ _
  generalize m + 1 = N
  obtain ⟨a, ha⟩ := log_dvd N
  obtain ⟨b, hb⟩ := psi_dvd N
  obtain ⟨c, hc⟩ := (pow_dvd_pow PowerSeries.X (show N ≤ N + 2 by omega)).trans (wu_dvd (N + 2))
  have ht := telescope N
  rw [hc, Algebra.smul_def] at ht
  have h1 : y + (1 - y) * E = 1 - w * u := by rw [← L_eq]; ring
  rw [h1] at ha ⊢
  refine ⟨-(b * u ^ 2 * w) + (1 - w * u) * a + algebraMap ℚ _ (1 / (N + 1) : ℚ) * c, ?_⟩
  have ha' := eq_sub_of_add_eq ha
  have hb' := eq_add_of_sub_eq hb
  rw [ha', hb', show (1 - E) = u from rfl, show y - 1 = -w by simp only [w]; ring]
  linear_combination (-1 : ℚ[X]⟦X⟧) * ht

private lemma cne : (1 - E) ^ 2 * (y - 1) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero 2 fun h => ?_) fun h => ?_
  · have := congrArg (PowerSeries.coeff 1) h
    simp [E, PowerSeries.coeff_one] at this
  · have h1 := congrArg (PowerSeries.coeff 0) h
    have h2 : (Polynomial.X - 1 : ℚ[X]) = 0 := by simpa [y] using h1
    exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma monicP (n : ℕ) (hn : 1 ≤ n) :
    (stirlingP n).Monic ∧ (stirlingP n).natDegree = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hx (k : ℕ) : ((Polynomial.X - 1 : ℚ[X]) ^ k).Monic ∧
      ((Polynomial.X - 1 : ℚ[X]) ^ k).natDegree = k := by
    have h1 : (Polynomial.X - 1 : ℚ[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [h1]
    exact ⟨(Polynomial.monic_X_sub_C 1).pow k, by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]⟩
  have hdeg (k : ℕ) : ((Polynomial.X - 1 : ℚ[X]) ^ k).degree = k := by
    rw [Polynomial.degree_eq_natDegree (hx k).1.ne_zero, (hx k).2]
  have e : stirlingP (m + 1) = (Polynomial.X - 1) ^ (m + 1) +
      ((m + 1 : ℕ) * ((m + 1 : ℕ) + 1) / m.factorial : ℚ) • ∑ j ∈ Finset.range m,
        (j.factorial * Nat.stirlingSecond m j / ((j + 1) * (j + 2)) : ℚ) •
          (Polynomial.X - 1 : ℚ[X]) ^ (j + 1) := by
    rw [stirlingP, Finset.sum_range_succ, smul_add, add_comm, Nat.add_sub_cancel, smul_smul,
      Nat.stirlingSecond_self]
    congr 1
    have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
    have : (((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) + 1) / m.factorial *
        (m.factorial * ((1 : ℕ) : ℚ) / ((m + 1) * (m + 2)))) = 1 := by
      push_cast; field_simp; ring
    rw [this, one_smul]
  have hlt : (((m + 1 : ℕ) * ((m + 1 : ℕ) + 1) / m.factorial : ℚ) • ∑ j ∈ Finset.range m,
        (j.factorial * Nat.stirlingSecond m j / ((j + 1) * (j + 2)) : ℚ) •
          (Polynomial.X - 1 : ℚ[X]) ^ (j + 1)).degree <
      ((Polynomial.X - 1 : ℚ[X]) ^ (m + 1)).degree := by
    rw [hdeg]
    refine (Polynomial.degree_smul_le _ _).trans_lt ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    refine (Polynomial.degree_smul_le _ _).trans_lt ?_
    rw [hdeg]
    have := Finset.mem_range.mp hj
    exact_mod_cast Nat.succ_lt_succ this
  rw [e]
  exact ⟨(hx (m + 1)).1.add_of_left hlt, by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      (hx (m + 1)).2]⟩

end W4hStir

open W4hStir in
theorem OMA.solution : type_of% @OMA.S_mo_368850_c2.main := by
  refine ⟨fun P => ⟨fun h n hn => ?_, fun h => ?_⟩, monicP⟩
  · have h1 := mul_right_cancel₀ cne (h.trans eq_stirling.symm)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 := congrArg (PowerSeries.coeff m) h1
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h2
    have h3 : ((m : ℚ[X]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h4 := mul_right_cancel₀ h3 h2
    rw [psi, psi, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega),
      if_neg (by omega)] at h4
    refine smul_right_injective _ ?_ h4
    have : ((-1 : ℚ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    positivity
  · have : psi P = psi stirlingP := by
      ext1 n
      rw [psi, psi, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs with h0
      · rfl
      · rw [h n (by omega)]
    rw [IntegrandEq, this]
    exact eq_stirling

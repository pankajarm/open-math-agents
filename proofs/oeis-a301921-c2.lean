import OMAStatements.S_oeis_a301921_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a301921_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a301921 now on upstream main (the shorter
proof of @PrimordialAA, PR #133604; first proof by @pattie7703, PR #18760), copied below with its
lemmas moved into the namespace `PA301921c2`; its final theorem is `parent_main`. Its Stirling
identity `Q` is restated over ℚ as `Qq` with the same proof. (ii) is `H0_isCF`, (iii) is
`coeff_H0` with `unique`, and (iv) combines (i) and (iii). -/

namespace PA301921c2

open OMA.S_oeis_a301921_c2 Nat Finset

lemma P : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((P n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

lemma Q k : ∀ n j, stirling2 n j * j ! =
    ∑ i ∈ range (j + 1), (-1 : ZMod k) ^ (i + j) * choose j i * i ^ n
  | n, 0 => by cases n <;> simp!
  | 0, j + 1 => by simpa! using sub_pow (1 : ZMod k) 1 (j + 1)
  | n + 1, j + 1 => by
    have g := Q k n (j + 1)
    simp! at *
    rw [add_mul, mul_assoc, g, mul_left_comm, Q]
    simp [sum_range_succ _ (j + 1), mul_add, mul_sum]
    rw [add_right_comm, ← sum_add_distrib]
    congr! 2 with i
    have := congr(($(choose_mul_succ_eq j i) : ZMod k))
    simp_all [le_of_lt]
    grind
    ring

theorem parent_main :
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + Nat.totient k) ≡ a n [MOD k] :=
  fun k u => ⟨k, fun n v => by
  have := P n k _ v dvd_rfl
  simp_all [← ZMod.natCast_eq_natCast_iff, a, Q]
  apply eventually_constant_sum
  intro j _
  cases @dvd_factorial k j u (by lia)
  simp_all [← Q]
  lia⟩

lemma Qq : ∀ n j, (stirling2 n j * j ! : ℚ) =
    ∑ i ∈ range (j + 1), (-1 : ℚ) ^ (i + j) * choose j i * i ^ n
  | n, 0 => by cases n <;> simp!
  | 0, j + 1 => by simpa! using sub_pow (1 : ℚ) 1 (j + 1)
  | n + 1, j + 1 => by
    have g := Qq n (j + 1)
    simp! at *
    rw [add_mul, mul_assoc, g, mul_left_comm, Qq]
    simp [sum_range_succ _ (j + 1), mul_add, mul_sum]
    rw [add_right_comm, ← sum_add_distrib]
    congr! 2 with i
    have := congr(($(choose_mul_succ_eq j i) : ℚ))
    simp_all [le_of_lt]
    grind
    ring

open PowerSeries

noncomputable def U : ℚ⟦X⟧ := exp ℚ - 1

lemma cc_U : constantCoeff U = 0 := by simp [U, constantCoeff_exp]

lemma hasSubst_U : HasSubst U := HasSubst.of_constantCoeff_zero' cc_U

lemma U_eq : U = X * PowerSeries.mk (fun n => (1 : ℚ) / (n + 1)!) := by
  ext n
  rcases n with _ | n
  · simp [U, coeff_exp]
  · rw [coeff_succ_X_mul, coeff_mk]
    simp [U, coeff_one]

lemma coeff_U_pow_of_lt (d n : ℕ) (h : n < d) : coeff n (U ^ d) = 0 := by
  rw [U_eq, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

lemma coeff_U_pow (n d : ℕ) : (n ! : ℚ) * coeff n (U ^ d) = stirling2 n d * d ! := by
  rw [Qq, U, sub_pow]
  simp only [one_pow, mul_one, map_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [exp_pow_eq_rescale_exp]
  have : coeff n ((-1 : ℚ⟦X⟧) ^ (i + d) * rescale (i : ℚ) (exp ℚ) * (d.choose i : ℚ⟦X⟧)) =
      (-1 : ℚ) ^ (i + d) * (d.choose i) * ((i : ℚ) ^ n * (1 / n !)) := by
    rw [show ((-1 : ℚ⟦X⟧) ^ (i + d) * rescale (i : ℚ) (exp ℚ) * (d.choose i : ℚ⟦X⟧)) =
      C ((-1 : ℚ) ^ (i + d) * d.choose i) * rescale (i : ℚ) (exp ℚ) by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring]
    rw [coeff_C_mul, coeff_rescale, coeff_exp]
    simp
  rw [this]
  field_simp

/-- The parent's coefficients satisfy `G m = 1 + X^m * G (m+1) * G m` for `m ≥ 1`. -/
lemma G_eq (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.mk (fun r => (cfCoeff m r : ℚ)) =
      1 + X ^ m * (PowerSeries.mk (fun r => (cfCoeff (m + 1) r : ℚ)) * PowerSeries.mk (fun r => (cfCoeff m r : ℚ))) := by
  ext r
  rcases r with _ | s
  · simp [cfCoeff, show m ≠ 0 by omega]
  · rw [map_add, coeff_X_pow_mul', coeff_one, if_neg (by omega), zero_add, coeff_mk, cfCoeff]
    split_ifs with h1 h2 h2
    · exfalso; omega
    · simp
    · rw [mul_comm (PowerSeries.mk _), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (PowerSeries.mk fun r => (cfCoeff m r : ℚ)) * coeff j (PowerSeries.mk fun r => (cfCoeff (m + 1) r : ℚ)))]
      push_cast
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      simp only [coeff_mk]
      rw [min_eq_left (by omega), mul_comm]
    · exfalso; omega

noncomputable def H0 (m : ℕ) : ℚ⟦X⟧ := (PowerSeries.mk (fun r => (cfCoeff m r : ℚ))).subst U

lemma H0_isCF : IsCF H0 := by
  intro m hm
  have h := congrArg (subst U) (G_eq m hm)
  rw [subst_add hasSubst_U, subst_mul hasSubst_U, subst_mul hasSubst_U, subst_pow hasSubst_U,
    subst_X hasSubst_U, ← coe_substAlgHom hasSubst_U, map_one] at h
  rw [coe_substAlgHom hasSubst_U] at h
  simp only [H0, U] at h ⊢
  linear_combination h

lemma coeff_H0 (n : ℕ) : (n ! : ℚ) * coeff n (H0 1) = a n := by
  unfold H0 a
  rw [coeff_subst' hasSubst_U, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    rw [coeff_mk, smul_eq_mul, mul_left_comm, coeff_U_pow]
    ring
  · intro d hd
    rw [Function.mem_support] at hd
    rw [coe_range, Set.mem_Iio]
    by_contra h
    exact hd (by rw [coeff_U_pow_of_lt d n (by omega), smul_zero])

lemma coeff_mul_congr (P Q P' Q' : ℚ⟦X⟧) (j : ℕ)
    (hP : ∀ i ≤ j, coeff i P = coeff i P') (hQ : ∀ i ≤ j, coeff i Q = coeff i Q') :
    coeff j (P * Q) = coeff j (P' * Q') := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hP p.1 (by omega), hQ p.2 (by omega)]

lemma unique (H H' : ℕ → ℚ⟦X⟧) (hH : IsCF H) (hH' : IsCF H') :
    ∀ r m, 1 ≤ m → coeff r (H m) = coeff r (H' m) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro m hm
    have e : ∀ K : ℕ → ℚ⟦X⟧, IsCF K →
        K m = 1 + X ^ m * ((PowerSeries.mk fun n => (1 : ℚ) / (n + 1)!) ^ m * (K (m + 1) * K m)) := by
      intro K hK
      have := hK m hm
      have hU : (exp ℚ - 1) = X * PowerSeries.mk (fun n => (1 : ℚ) / (n + 1)!) := U_eq
      rw [hU, mul_pow] at this
      linear_combination this
    rw [e H hH, e H' hH', map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
    congr 1
    split_ifs with h
    · apply coeff_mul_congr
      · intro i _; rfl
      · intro j hj
        apply coeff_mul_congr
        · intro i hi; exact ih i (by omega) (m + 1) (by omega)
        · intro i hi; exact ih i (by omega) m hm
    · rfl

end PA301921c2

theorem OMA.solution : type_of% @OMA.S_oeis_a301921_c2.main := by
  have hc : ∀ H : ℕ → PowerSeries ℚ, OMA.S_oeis_a301921_c2.IsCF H → ∀ n : ℕ,
      (OMA.S_oeis_a301921_c2.a n : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n (H 1) := by
    intro H hH n
    rw [← PA301921c2.coeff_H0, PA301921c2.unique _ _ PA301921c2.H0_isCF hH n 1 le_rfl]
  refine ⟨PA301921c2.parent_main, ⟨PA301921c2.H0, PA301921c2.H0_isCF⟩, hc, ?_⟩
  intro H hH k hk
  obtain ⟨N, hN⟩ := PA301921c2.parent_main k hk
  refine ⟨N, fun n hn => ?_⟩
  have h := (Nat.modEq_iff_dvd.1 (hN n hn))
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [← hc H hH, ← hc H hH]
  have hz' : ((OMA.S_oeis_a301921_c2.a n : ℤ) : ℚ) -
      ((OMA.S_oeis_a301921_c2.a (n + Nat.totient k) : ℤ) : ℚ) = ((k * z : ℤ) : ℚ) := by
    rw [← hz]; push_cast; ring
  push_cast at hz' ⊢
  linarith

import OMAStatements.S_oeis_a382319_c2
import Mathlib

/-!
Proof of the completing edition of A382319.
For a series A with A(0) = 0 the coefficient of x^m in the sum of the A(x^(n+1))^3 is
Sum_{d | m} [x^d] A(x)^3 (finitely many terms are nonzero); the name's equation forces A(0) = 0,
and [x^d] A(x)^3 for d ≤ m only sees the coefficients of A below m, because A^3 - A'^3 is
divisible by x^(m+2) when A and A' agree below m and vanish at 0. This gives the former
edition's recursion, hence existence, uniqueness and the coefficients a(n); a solution of the
name of A382318 with sum S makes S a solution of the name of A382319. Part (i) is the
proof of the former edition now on upstream main (proofs/oeis-a382319.lean; PRs #27357 by
@agchua and #111522 by @adamwoodland-personal), copied unchanged up to the namespace.
-/

namespace Q5C
open OMA.S_oeis_a382319_c2 PowerSeries PowerSeries.WithPiTopology Finset

theorem cube_agree (A A' : PowerSeries ℚ) (M : ℕ) (h0 : constantCoeff A = 0)
    (h0' : constantCoeff A' = 0) (hA : ∀ i < M, coeff i A = coeff i A') (d : ℕ) (hd : d ≤ M) :
    coeff d (A ^ 3) = coeff d (A' ^ 3) := by
  have hR : X ^ M ∣ A - A' := by
    rw [X_pow_dvd_iff]; intro i hi; rw [map_sub, hA i hi, sub_self]
  have h1 : X ∣ A := X_dvd_iff.mpr h0
  have h1' : X ∣ A' := X_dvd_iff.mpr h0'
  have hQ : X ^ 2 ∣ A ^ 2 + A * A' + A' ^ 2 := by
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := h1'
    exact ⟨u ^ 2 + u * v + v ^ 2, by rw [hu, hv]; ring⟩
  have hdiv : X ^ (M + 2) ∣ A ^ 3 - A' ^ 3 := by
    rw [show A ^ 3 - A' ^ 3 = (A - A') * (A ^ 2 + A * A' + A' ^ 2) by ring, pow_add]
    exact mul_dvd_mul hR hQ
  have := (X_pow_dvd_iff.mp hdiv) d (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem coeff_cube_expand (A : PowerSeries ℚ) (n m : ℕ) :
    coeff m ((expand (n + 1) (Nat.succ_ne_zero n) A) ^ 3) =
      if (n + 1) ∣ m then coeff (m / (n + 1)) (A ^ 3) else 0 := by
  rw [← map_pow, coeff_expand]

theorem hasSum_cubes (A : PowerSeries ℚ) (h0 : constantCoeff A = 0) :
    HasSum (fun n : ℕ => (expand (n + 1) (Nat.succ_ne_zero n) A) ^ 3)
      (PowerSeries.mk fun m => ∑ d ∈ Nat.divisors m, coeff d (A ^ 3)) := by
  rw [hasSum_iff_hasSum_coeff]
  intro m
  simp only [coeff_cube_expand, coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.divisors_zero, sum_empty, dvd_zero, if_true, Nat.zero_div,
      coeff_zero_eq_constantCoeff, map_pow, h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact hasSum_zero
  · have hs : HasSum (fun n : ℕ => if (n + 1) ∣ m then coeff (m / (n + 1)) (A ^ 3) else 0)
        (∑ n ∈ range m, if (n + 1) ∣ m then coeff (m / (n + 1)) (A ^ 3) else 0) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [mem_range] at hn
      rw [if_neg]
      intro hd
      have := Nat.le_of_dvd hm hd
      omega
    have heq : ∑ d ∈ Nat.divisors m, coeff d (A ^ 3) =
        ∑ n ∈ range m, if (n + 1) ∣ m then coeff (m / (n + 1)) (A ^ 3) else 0 := by
      rw [← Nat.sum_div_divisors, Nat.divisors, sum_filter, sum_Ico_eq_sum_range,
        show m + 1 - 1 = m by omega]
      apply sum_congr rfl
      intro n _
      rw [add_comm 1 n]
    rw [heq]; exact hs

theorem geom_coeff (m : ℕ) : coeff m (X * (1 - X : PowerSeries ℚ)⁻¹) = if m = 0 then 0 else 1 := by
  have h : (1 - X : PowerSeries ℚ)⁻¹ = PowerSeries.mk 1 := by
    symm; rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]; exact mk_one_mul_one_sub_eq_one ℚ
  rw [h]
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul]; simp

theorem const_zero (A : PowerSeries ℚ) (hA : SatisfiesName A) : constantCoeff A = 0 := by
  obtain ⟨T, hT, _⟩ := hA
  have h := (hasSum_iff_hasSum_coeff ℚ).mp hT 0
  simp only [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_expand] at h
  have := (summable_const_iff (β := ℕ) ((constantCoeff A) ^ 3)).mp h.summable
  exact pow_eq_zero_iff (by norm_num) |>.mp this

/-- The characterization of solutions by their coefficients. -/
theorem sat_iff (A : PowerSeries ℚ) : SatisfiesName A ↔ constantCoeff A = 0 ∧
    ∀ m : ℕ, 1 ≤ m → coeff m A = 1 + ∑ d ∈ Nat.divisors m, coeff d (A ^ 3) := by
  constructor
  · intro hA
    have h0 := const_zero A hA
    refine ⟨h0, ?_⟩
    obtain ⟨T, hT, hEq⟩ := hA
    have hT' := hT.unique (hasSum_cubes A h0)
    intro m hm
    have hc := congrArg (coeff m) hEq
    rw [map_add, geom_coeff, if_neg (by omega), hT', coeff_mk] at hc
    exact hc
  · rintro ⟨h0, hrec⟩
    refine ⟨_, hasSum_cubes A h0, ?_⟩
    ext m
    rw [map_add, geom_coeff, coeff_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h0]
    · rw [if_neg (by omega), hrec m hm]


noncomputable def φ : Polynomial ℕ →+* PowerSeries ℚ :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (Nat.castRingHom ℚ))

theorem coeff_φ (Q : Polynomial ℕ) (d : ℕ) : coeff d (φ Q) = (Q.coeff d : ℚ) := by
  simp [φ, Polynomial.coeff_coe]

theorem trunc_link (A : PowerSeries ℚ) (Q : Polynomial ℕ) (M : ℕ) (h0 : constantCoeff A = 0)
    (hQ0 : Q.coeff 0 = 0) (hag : ∀ i < M, coeff i A = (Q.coeff i : ℚ)) (d : ℕ) (hd : d ≤ M) :
    coeff d (A ^ 3) = ((Q ^ 3).coeff d : ℚ) := by
  rw [cube_agree A (φ Q) M h0 (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_φ, hQ0]; simp)
    (fun i hi => by rw [hag i hi, coeff_φ]) d hd, ← map_pow, coeff_φ]

theorem Pfin_coeff (m j : ℕ) :
    (∑ i : Fin (m + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).coeff j =
      if j < m + 1 then a j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => if j = i then a i else 0) (m + 1), sum_ite_eq]
  simp [mem_range]

theorem Prange_coeff (m j : ℕ) :
    (∑ i ∈ range (m + 1), Polynomial.C (a i) * Polynomial.X ^ i).coeff j =
      if j < m + 1 then a j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

theorem a_zero : a 0 = 0 := by rw [a]

theorem rec_link (A : PowerSeries ℚ) (h0 : constantCoeff A = 0) (k : ℕ)
    (hag : ∀ i < k + 1, coeff i A = (a i : ℚ)) :
    ((a (k + 1) : ℕ) : ℚ) = 1 + ∑ d ∈ Nat.divisors (k + 1), coeff d (A ^ 3) := by
  rw [a]
  push_cast
  congr 1
  apply sum_congr rfl
  intro d hd
  have hdk : d ≤ k + 1 := Nat.divisor_le hd
  rw [trunc_link A (∑ i : Fin (k + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) (k + 1) h0
    (by rw [Pfin_coeff, if_pos (by omega), a_zero])
    (fun i hi => by rw [hag i hi, Pfin_coeff, if_pos hi]) d hdk]

theorem coeff_sat (A : PowerSeries ℚ) (hA : SatisfiesName A) : ∀ m, coeff m A = (a m : ℚ) := by
  have h0 := const_zero A hA
  have hrec := ((sat_iff A).mp hA).2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | k
    · rw [coeff_zero_eq_constantCoeff_apply, h0, a_zero]; simp
    · rw [hrec (k + 1) (by omega), rec_link A h0 k (fun i hi => ih i hi)]

theorem exists_sat : ∃ A : PowerSeries ℚ, SatisfiesName A := by
  refine ⟨PowerSeries.mk fun n => (a n : ℚ), (sat_iff _).mpr ⟨?_, ?_⟩⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, a_zero]; simp
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [coeff_mk, rec_link (PowerSeries.mk fun n => (a n : ℚ)) (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, a_zero]; simp) k
      (fun i _ => by rw [coeff_mk])]


theorem mod3 (hpar : ∀ n : ℕ, a n % 3 = A382318 (3 * n) % 3)
    (A : PowerSeries ℚ) (hA : SatisfiesName A) (n : ℕ) : ∃ u v z : ℤ,
      coeff n A = u ∧ coeff (3 * n) (X + A ^ 3 : PowerSeries ℚ) = v ∧ u - v = 3 * z := by
  have h0 := const_zero A hA
  have hc := coeff_sat A hA
  obtain ⟨w, hw⟩ := Nat.ModEq.dvd (hpar n)
  push_cast at hw
  refine ⟨a n, A382318 (3 * n), -w, by rw [hc]; simp, ?_, by linarith⟩
  rw [map_add, coeff_X,
    trunc_link A (∑ i ∈ range (3 * n + 1), Polynomial.C (a i) * Polynomial.X ^ i) (3 * n + 1) h0
      (by rw [Prange_coeff, if_pos (by omega), a_zero])
      (fun i hi => by rw [hc i, Prange_coeff, if_pos hi]) (3 * n) (by omega), A382318]
  push_cast
  split_ifs <;> simp

theorem hasSum_Xpow : HasSum (fun n : ℕ => (X : PowerSeries ℚ) ^ (n + 1)) (X * (1 - X)⁻¹) := by
  rw [hasSum_iff_hasSum_coeff]
  intro m
  simp only [coeff_X_pow, geom_coeff]
  rcases m with _ | k
  · simp only [if_true]
    have : ∀ n : ℕ, (if (0 : ℕ) = n + 1 then (1 : ℚ) else 0) = 0 := fun n => if_neg (by omega)
    simp only [this]
    exact hasSum_zero
  · rw [if_neg (by omega)]
    have : (fun n : ℕ => if k + 1 = n + 1 then (1 : ℚ) else 0) = fun n => if n = k then 1 else 0 := by
      funext n; congr 1; apply propext; omega
    rw [this]
    exact hasSum_ite_eq k 1

theorem expand_B (S : PowerSeries ℚ) (n : ℕ) :
    expand (n + 1) (Nat.succ_ne_zero n) (X + S ^ 3) =
      X ^ (n + 1) + (expand (n + 1) (Nat.succ_ne_zero n) S) ^ 3 := by
  rw [map_add, expand_X, map_pow]

theorem from318 (B : PowerSeries ℚ) (hB : SatisfiesName318 B) :
    ∃ S, SatisfiesName S ∧ B = X + S ^ 3 := by
  obtain ⟨S, hS, hBeq⟩ := hB
  refine ⟨S, ⟨S - X * (1 - X)⁻¹, ?_, by ring⟩, hBeq⟩
  have h := hS.sub hasSum_Xpow
  have heq : (fun n : ℕ => (expand (n + 1) (Nat.succ_ne_zero n) S) ^ 3) =
      fun n : ℕ => expand (n + 1) (Nat.succ_ne_zero n) B - X ^ (n + 1) := by
    funext n
    rw [hBeq, expand_B]
    ring
  rw [heq]
  exact h

theorem exists318 : ∃ B : PowerSeries ℚ, SatisfiesName318 B := by
  obtain ⟨A, T, hT, hEq⟩ := exists_sat
  refine ⟨X + A ^ 3, A, ?_, rfl⟩
  have h := hasSum_Xpow.add hT
  rw [← hEq] at h
  convert h using 1
  funext n
  rw [expand_B]

theorem conj318 (hpar : ∀ n : ℕ, a n % 3 = A382318 (3 * n) % 3)
    (A B : PowerSeries ℚ) (hA : SatisfiesName A) (hB : SatisfiesName318 B) (n : ℕ) :
    ∃ u v z : ℤ, coeff n A = u ∧ coeff (3 * n) B = v ∧ u - v = 3 * z := by
  obtain ⟨S, hS, rfl⟩ := from318 B hB
  obtain ⟨u, v, z, hu, hv, huv⟩ := mod3 hpar S hS n
  refine ⟨u, v, z, ?_, hv, huv⟩
  rw [coeff_sat A hA, ← coeff_sat S hS, hu]

end Q5C

open Polynomial OMA.S_oeis_a382319_c2 in
theorem Q5C.parent_main : ∀ n : ℕ, a n % 3 = A382318 (3 * n) % 3 := fun n =>
  (ZMod.natCast_eq_natCast_iff' ..).1 <| by
    simp [A382318, show ∀ (p : ℕ[X]) k, ((p^3).coeff k : ZMod 3) =
      (expand _ 3 (p.map (algebraMap ℕ _))).coeff k by simp [ZMod.expand_card, ← Polynomial.map_pow]]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a382319_c2.main :=
  ⟨Q5C.parent_main, Q5C.exists_sat, Q5C.coeff_sat, Q5C.mod3 Q5C.parent_main, Q5C.exists318,
    Q5C.conj318 Q5C.parent_main⟩

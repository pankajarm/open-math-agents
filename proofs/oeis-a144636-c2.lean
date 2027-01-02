import OMAStatements.S_oeis_a144636_c2
import Mathlib

-- Problem: OEIS A144636, Peter Bala's %F block (Feb 16 2026): the parity conjecture, the
-- existence and uniqueness of the e.g.f. A with A^3 + 3A^2 + 6A = 6x, the P-recurrence, and the
-- algebraic equation and integrality of (1/6)A(6x).
-- Statement: statements/oeis-a144636-c2.lean (declaration OMA.S_oeis_a144636_c2.main)
-- Credit: conjunct (i) and the lemma `a144636_integral` (used for the integrality in (v)) are the
-- merged parent proof by @Volkopat (PR #35498), copied verbatim below (only its import lines and
-- its final `OMA.solution` line are dropped; its lemma `a144636_core` is the parent's statement).
-- The rescaling step in (v) follows that proof's `a144636_core`. Conjuncts (ii)-(iv) are this
-- edition's own: a Picard iteration for existence, a factorisation for uniqueness, and the
-- differential equation (9x^2+12x+5)A'' + (9x+6)A' - A = 1 for the P-recurrence.


/-! Parity: B = (1/6) A(6X) satisfies B + 3B^2 + 6B^3 = X, has integer coefficients, and mod 2 equals sum of X^(2^k). -/

open PowerSeries

private lemma a144636_mem_mul (S : Subring ℚ) (P Q : ℚ⟦X⟧) (hP : constantCoeff P = 0)
    (hQ : constantCoeff Q = 0) (n : ℕ) (hp : ∀ m < n, coeff m P ∈ S)
    (hq : ∀ m < n, coeff m Q ∈ S) : coeff n (P * Q) ∈ S := by
  rw [coeff_mul]
  refine Subring.sum_mem S (fun x hx => ?_)
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, hP, zero_mul]; exact S.zero_mem
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, hQ, mul_zero]; exact S.zero_mem
  exact S.mul_mem (hp _ (by omega)) (hq _ (by omega))

private lemma a144636_integral (B : ℚ⟦X⟧) (h0 : constantCoeff B = 0)
    (hB : B + 3 * B ^ 2 + 6 * B ^ 3 = X) : ∀ n, ∃ z : ℤ, coeff n B = z := by
  let S := (Int.castRingHom ℚ).range
  have hB' : B = X - 3 * (B * B) - 6 * (B * (B * B)) := by
    rw [← hB]; ring
  have h2 : constantCoeff (B * B) = 0 := by rw [map_mul, h0, zero_mul]
  have key : ∀ n, ∀ m < n, coeff m B ∈ S := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      have hlt : ∀ k < m, coeff k B ∈ S := fun k hk => ih k (by omega)
      have hsq : ∀ k < m, coeff k (B * B) ∈ S := fun k hk =>
        a144636_mem_mul S B B h0 h0 k (fun j hj => hlt j (by omega))
          (fun j hj => hlt j (by omega))
      rw [hB', map_sub, map_sub]
      refine S.sub_mem (S.sub_mem ?_ ?_) ?_
      · rw [coeff_X]
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      · rw [show (3 : ℚ⟦X⟧) = C (3 : ℚ) from (map_ofNat C 3).symm, coeff_C_mul]
        exact S.mul_mem ⟨3, by simp⟩ (a144636_mem_mul S B B h0 h0 m hlt hlt)
      · rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm, coeff_C_mul]
        exact S.mul_mem ⟨6, by simp⟩ (a144636_mem_mul S B (B * B) h0 h2 m hlt hsq)
  intro n
  obtain ⟨z, hz⟩ := key (n + 1) n (by omega)
  exact ⟨z, by rw [← hz]; simp⟩

private lemma a144636_lt2 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private lemma a144636_T (N : ℕ) (h2 : (2 : (ZMod 2)⟦X⟧) = 0) :
    (∑ k ∈ Finset.range N, (X : (ZMod 2)⟦X⟧) ^ (2 ^ k)) +
      (∑ k ∈ Finset.range N, (X : (ZMod 2)⟦X⟧) ^ (2 ^ k)) ^ 2 =
      X + X ^ (2 ^ N) := by
  induction N with
  | zero => simp; linear_combination (-(X : (ZMod 2)⟦X⟧)) * h2
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hx : (X : (ZMod 2)⟦X⟧) ^ (2 ^ (N + 1)) = ((X : (ZMod 2)⟦X⟧) ^ (2 ^ N)) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [hx]
    linear_combination ih + ((X : (ZMod 2)⟦X⟧) ^ (2 ^ N) +
      (∑ k ∈ Finset.range N, (X : (ZMod 2)⟦X⟧) ^ (2 ^ k)) * (X : (ZMod 2)⟦X⟧) ^ (2 ^ N)) * h2

private lemma a144636_coeffT (N n : ℕ) (hn : n < N) :
    (coeff n (∑ k ∈ Finset.range N, (X : (ZMod 2)⟦X⟧) ^ (2 ^ k)) = 1 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  rw [map_sum]
  simp only [coeff_X_pow]
  by_cases h : ∃ k : ℕ, n = 2 ^ k
  · obtain ⟨k, hk⟩ := h
    have hkN : k < N := by have := a144636_lt2 k; omega
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj
      rw [if_neg]
      intro hj'
      exact hj (Nat.pow_right_injective le_rfl (hj'.symm.trans hk))
    · intro hk'; exact absurd (Finset.mem_range.mpr hkN) hk'
  · rw [Finset.sum_eq_zero]
    · simp only [zero_ne_one, false_iff]; exact h
    · intro j _
      rw [if_neg]
      intro hj; exact h ⟨j, hj⟩

private lemma a144636_core : ∀ A : PowerSeries ℚ, constantCoeff A = 0 →
    A ^ 3 + 3 * A ^ 2 + 6 * A = 6 * X →
    ∀ n : ℕ, 1 ≤ n →
      ((∃ m : ℤ, Odd m ∧
          (6 : ℚ) ^ (n - 1) * ((n.factorial : ℚ) * coeff n A) / (n.factorial : ℚ) = m) ↔
        ∃ k : ℕ, n = 2 ^ k) := by
  intro A hA0 hA n hn
  set B : ℚ⟦X⟧ := C (1 / 6 : ℚ) * rescale (6 : ℚ) A with hBdef
  have hR : (rescale (6 : ℚ) A) ^ 3 + 3 * (rescale (6 : ℚ) A) ^ 2 + 6 * rescale (6 : ℚ) A
      = 36 * X := by
    have := congrArg (rescale (6 : ℚ)) hA
    simp only [map_add, map_mul, map_pow, map_ofNat, rescale_X] at this
    rw [this]
    ring
  have hc : C (1 / 6 : ℚ) * (6 : ℚ⟦X⟧) = 1 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm, ← map_mul]
    norm_num
  have hB : B + 3 * B ^ 2 + 6 * B ^ 3 = X := by
    rw [hBdef]
    linear_combination (6 * C (1 / 6 : ℚ) ^ 3) * hR -
      (3 * C (1 / 6 : ℚ) ^ 2 * (rescale (6 : ℚ) A) ^ 2 +
        C (1 / 6 : ℚ) * rescale (6 : ℚ) A * (1 + 6 * C (1 / 6 : ℚ)) -
        X * (1 + 6 * C (1 / 6 : ℚ) + 36 * C (1 / 6 : ℚ) ^ 2)) * hc
  have hB0 : constantCoeff B = 0 := by
    rw [hBdef, map_mul, ← coeff_zero_eq_constantCoeff_apply (φ := rescale _ A), coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hA0]
    simp
  have hcoef : (6 : ℚ) ^ (n - 1) * ((n.factorial : ℚ) * coeff n A) / (n.factorial : ℚ)
      = coeff n B := by
    rw [hBdef, coeff_C_mul, coeff_rescale]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hf : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  have hint := a144636_integral B hB0 hB
  let Z : ℤ⟦X⟧ := PowerSeries.mk (fun n => Classical.choose (hint n))
  have hmap : PowerSeries.map (Int.castRingHom ℚ) Z = B := by
    ext j
    simp only [coeff_map, Z, coeff_mk, eq_intCast]
    exact (Classical.choose_spec (hint j)).symm
  have hZ : Z + 3 * Z ^ 2 + 6 * Z ^ 3 = X := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X, hmap]
    exact hB
  have hZ0 : coeff 0 Z = 0 := by
    have h := congrArg (coeff 0) hmap
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply (φ := B), hB0] at h
    simpa using h
  set W : (ZMod 2)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 2)) Z with hWdef
  have h3 : (3 : (ZMod 2)⟦X⟧) = 1 := by
    rw [show (3 : (ZMod 2)⟦X⟧) = C (3 : ZMod 2) from (map_ofNat C 3).symm,
      show (3 : ZMod 2) = 1 by decide, map_one]
  have h6 : (6 : (ZMod 2)⟦X⟧) = 0 := by
    rw [show (6 : (ZMod 2)⟦X⟧) = C (6 : ZMod 2) from (map_ofNat C 6).symm,
      show (6 : ZMod 2) = 0 by decide, map_zero]
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [show (2 : (ZMod 2)⟦X⟧) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  have hW : W + W ^ 2 = X := by
    have := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hZ
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X] at this
    rw [← hWdef, h3, h6] at this
    simpa using this
  have hW0 : constantCoeff W = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hWdef, coeff_map, hZ0, map_zero]
  set T : (ZMod 2)⟦X⟧ := ∑ k ∈ Finset.range (n + 1), (X : (ZMod 2)⟦X⟧) ^ (2 ^ k) with hTdef
  have hT := a144636_T (n + 1) h2
  rw [← hTdef] at hT
  have hT0 : constantCoeff T = 0 := by
    rw [hTdef, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_pow, constantCoeff_X, zero_pow (by positivity)]
  have hprod : (W - T) * (1 + W + T) = -(X ^ (2 ^ (n + 1))) := by
    linear_combination hW - hT
  have hu : IsUnit (1 + W + T) := by
    rw [isUnit_iff_constantCoeff, map_add, map_add, hW0, hT0]
    simp
  have hdvd : (X : (ZMod 2)⟦X⟧) ^ (2 ^ (n + 1)) ∣ W - T := by
    rw [← hu.dvd_mul_right, hprod]
    exact (dvd_neg).mpr dvd_rfl
  have hWT : coeff n W = coeff n T := by
    have := X_pow_dvd_iff.mp hdvd n (by have := a144636_lt2 (n + 1); omega)
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  have hodd : Odd (coeff n Z) ↔ ∃ k : ℕ, n = 2 ^ k := by
    rw [← ZMod.intCast_eq_one_iff_odd, ← a144636_coeffT (n + 1) n (by omega), ← hTdef,
      ← hWT, hWdef, coeff_map]
    simp
  rw [hcoef, ← hodd, ← hmap, coeff_map]
  simp only [eq_intCast, Int.cast_inj]
  constructor
  · rintro ⟨m, hm, hm'⟩; rw [hm']; exact hm
  · intro h; exact ⟨_, h, rfl⟩


namespace OMA.A144636c2Proof

open PowerSeries

lemma init (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (hA : A ^ 3 + 3 * A ^ 2 + 6 * A = 6 * X) :
    ((Nat.factorial 1 : ℚ) * coeff 1 A = 1) ∧ ((Nat.factorial 2 : ℚ) * coeff 2 A = -1) := by
  have h0 : coeff 0 A = 0 := by simpa using hA0
  have e1 := congrArg (coeff 1) hA
  have e2 := congrArg (coeff 2) hA
  simp [pow_succ, pow_zero, coeff_mul, Finset.Nat.antidiagonal_succ, h0, ← map_ofNat (C : ℚ →+* _), coeff_X] at e1 e2
  constructor
  · simp; linarith
  · simp [Nat.factorial]; rw [e1] at e2; linarith

lemma uniq (A B : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (hA : A ^ 3 + 3 * A ^ 2 + 6 * A = 6 * X)
    (hB0 : constantCoeff B = 0) (hB : B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X) : A = B := by
  have h : (A - B) * (A ^ 2 + A * B + B ^ 2 + 3 * (A + B) + 6) = 0 := by
    linear_combination hA - hB
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    simp [hA0, hB0, ← map_ofNat (C : ℚ →+* _)] at this

/-- Picard map. -/
noncomputable def phi (F : ℚ⟦X⟧) : ℚ⟦X⟧ := X - 3 * F ^ 2 - 6 * F ^ 3

lemma phi_contr (F G : ℚ⟦X⟧) (n : ℕ) (hF : X ∣ F) (hG : X ∣ G) (h : X ^ n ∣ F - G) :
    X ^ (n + 1) ∣ phi F - phi G := by
  obtain ⟨f, rfl⟩ := hF
  obtain ⟨g, rfl⟩ := hG
  obtain ⟨k, hk⟩ := h
  refine ⟨-k * (3 * (f + g) + 6 * X * (f ^ 2 + f * g + g ^ 2)), ?_⟩
  unfold phi
  linear_combination (-(3 * (X * f + X * g) + 6 * (X ^ 2 * f ^ 2 + X * f * X * g + X ^ 2 * g ^ 2))) * hk

lemma phi_X (F : ℚ⟦X⟧) (hF : X ∣ F) : X ∣ phi F := by
  obtain ⟨f, rfl⟩ := hF
  exact ⟨1 - 3 * X * f ^ 2 - 6 * X ^ 2 * f ^ 3, by unfold phi; ring⟩

lemma exists_fix : ∃ B : ℚ⟦X⟧, X ∣ B ∧ phi B = B := by
  let F : ℕ → ℚ⟦X⟧ := fun k => phi^[k] 0
  have hFX : ∀ k, X ∣ F k := by
    intro k; induction k with
    | zero => exact dvd_zero _
    | succ k ih => simp only [F, Function.iterate_succ_apply']; exact phi_X _ ih
  have hstep : ∀ k, X ^ k ∣ F (k + 1) - F k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have := phi_contr _ _ k (hFX (k + 1)) (hFX k) ih
      simpa only [F, Function.iterate_succ_apply'] using this
  have hmono : ∀ k j, X ^ k ∣ F (k + j) - F k := by
    intro k j; induction j with
    | zero => simp
    | succ j ih =>
      have h1 : X ^ k ∣ F (k + j + 1) - F (k + j) :=
        (pow_dvd_pow X (by omega)).trans (hstep (k + j))
      have := dvd_add h1 ih
      rw [show k + (j + 1) = k + j + 1 by omega]
      simpa using this
  let B : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff n (F (n + 1))
  have hBF : ∀ N, X ^ N ∣ B - F N := by
    intro N
    rw [X_pow_dvd_iff]
    intro m hm
    have := X_pow_dvd_iff.mp (hmono (m + 1) (N - (m + 1))) m (by omega)
    rw [show m + 1 + (N - (m + 1)) = N by omega, map_sub] at this
    simp only [B, map_sub, coeff_mk]
    linear_combination -this
  have hB0 : X ∣ B := by
    have := dvd_add (hBF 1) (by simpa using hFX 1)
    simpa using this
  refine ⟨B, hB0, ?_⟩
  ext n
  have h1 := phi_contr _ _ (n + 1) hB0 (hFX (n + 1)) (hBF (n + 1))
  have h2 := hBF (n + 2)
  have h3 : phi (F (n + 1)) = F (n + 2) := by
    simp only [F, Function.iterate_succ_apply']
  rw [h3] at h1
  have := X_pow_dvd_iff.mp (dvd_sub h1 h2) n (by omega)
  simp only [map_sub] at this
  linear_combination this

lemma exists_A : ∃ A : ℚ⟦X⟧, constantCoeff A = 0 ∧ A ^ 3 + 3 * A ^ 2 + 6 * A = 6 * X := by
  obtain ⟨B, hB0, hB⟩ := exists_fix
  refine ⟨6 * rescale (1 / 6 : ℚ) B, ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := hB0
    simp
  · have hR := congrArg (rescale (1 / 6 : ℚ)) hB
    unfold phi at hR
    simp only [map_sub, map_mul, map_pow, map_ofNat, rescale_X] at hR
    have hc : (6 : ℚ⟦X⟧) * C (1 / 6 : ℚ) = 1 := by
      rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm, ← map_mul]; norm_num
    linear_combination (-36 : ℚ⟦X⟧) * hR + 6 * X * hc

lemma precA (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (hA : A ^ 3 + 3 * A ^ 2 + 6 * A = 6 * X) :
    (9 * X ^ 2 + 12 * X + 5) * d⁄dX ℚ (d⁄dX ℚ A) + (9 * X + 6) * d⁄dX ℚ A - A = 1 := by
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  set A1 := d⁄dX ℚ A
  set A2 := d⁄dX ℚ A1
  set D := A ^ 2 + 2 * A + 2 with hD
  have e0 := congrArg (d⁄dX ℚ) hA
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e0
  have e1 : A1 * D = 2 := by
    have : (3 : ℚ⟦X⟧) * (A1 * D) = 3 * 2 := by rw [hD]; linear_combination e0
    exact mul_left_cancel₀ (show (3 : ℚ⟦X⟧) ≠ 0 from fun h => by
      simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) this
  have e2 := congrArg (d⁄dX ℚ) e1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z, hD] at e2
  have hA2 : A2 * D ^ 3 = -8 * (A + 1) := by
    linear_combination D ^ 2 * e2 - 2 * (A + 1) * (A1 * D + 2) * e1
  have hA1 : A1 * D ^ 3 = 2 * D ^ 2 := by linear_combination D ^ 2 * e1
  have hDne : D ^ 3 ≠ 0 := by
    apply pow_ne_zero
    intro h
    have := congrArg constantCoeff h
    simp [hD, hA0, ← map_ofNat (C : ℚ →+* _)] at this
  apply mul_right_cancel₀ hDne
  linear_combination (9 * X ^ 2 + 12 * X + 5) * hA2 + (9 * X + 6) * hA1
    + (-A ^ 4 - 4 * A ^ 3 - 6 * A ^ 2 + 12 * A * X + 4 * A + 12 * X + 4) * hA

lemma rec_of_ode (A : ℚ⟦X⟧)
    (h : (9 * X ^ 2 + 12 * X + 5) * d⁄dX ℚ (d⁄dX ℚ A) + (9 * X + 6) * d⁄dX ℚ A - A = 1) :
    ∀ n : ℕ, 3 ≤ n →
      5 * (n : ℚ) * ((n : ℚ) - 1) * ((n.factorial : ℚ) * coeff n A) =
        -6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (((n - 1).factorial : ℚ) * coeff (n - 1) A)
        - (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) * (n : ℚ) * ((n : ℚ) - 1)
          * (((n - 2).factorial : ℚ) * coeff (n - 2) A) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h' : X * (X * (C 9 * d⁄dX ℚ (d⁄dX ℚ A))) + X * (C 12 * d⁄dX ℚ (d⁄dX ℚ A) + C 9 * d⁄dX ℚ A)
      + (C 5 * d⁄dX ℚ (d⁄dX ℚ A) + C 6 * d⁄dX ℚ A - A) = 1 := by
    simp only [map_ofNat]; linear_combination h
  have hc := congrArg (coeff (m + 1)) h'
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, coeff_one] at hc
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    Nat.factorial_succ]
  have hf : (0 : ℚ) < m.factorial := by positivity
  rcases m with _ | m
  · simp at hc ⊢
    nlinarith [hc]
  · simp only [coeff_succ_X_mul, coeff_C_mul, coeff_derivative] at hc
    simp at hc ⊢
    linear_combination ((m:ℚ) + 4) * ((m:ℚ) + 3) * ((m:ℚ) + 2) * ((m + 1).factorial : ℚ) * hc

lemma rescaled (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (hA : A ^ 3 + 3 * A ^ 2 + 6 * A = 6 * X) :
    constantCoeff (C (1 / 6 : ℚ) * rescale (6 : ℚ) A) = 0 ∧
    C (1 / 6 : ℚ) * rescale (6 : ℚ) A + 3 * (C (1 / 6 : ℚ) * rescale (6 : ℚ) A) ^ 2
      + 6 * (C (1 / 6 : ℚ) * rescale (6 : ℚ) A) ^ 3 = X := by
  set B : ℚ⟦X⟧ := C (1 / 6 : ℚ) * rescale (6 : ℚ) A with hBdef
  have hR : (rescale (6 : ℚ) A) ^ 3 + 3 * (rescale (6 : ℚ) A) ^ 2 + 6 * rescale (6 : ℚ) A
      = 36 * X := by
    have := congrArg (rescale (6 : ℚ)) hA
    simp only [map_add, map_mul, map_pow, map_ofNat, rescale_X] at this
    rw [this]
    ring
  have hc : C (1 / 6 : ℚ) * (6 : ℚ⟦X⟧) = 1 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm, ← map_mul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hBdef, map_mul, ← coeff_zero_eq_constantCoeff_apply (φ := rescale _ A), coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hA0]
    simp
  · rw [hBdef]
    linear_combination (6 * C (1 / 6 : ℚ) ^ 3) * hR -
      (3 * C (1 / 6 : ℚ) ^ 2 * (rescale (6 : ℚ) A) ^ 2 +
        C (1 / 6 : ℚ) * rescale (6 : ℚ) A * (1 + 6 * C (1 / 6 : ℚ)) -
        X * (1 + 6 * C (1 / 6 : ℚ) + 36 * C (1 / 6 : ℚ) ^ 2)) * hc

end OMA.A144636c2Proof

open OMA.A144636c2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a144636_c2.main := by
  refine ⟨a144636_core, exists_A, fun A B hA0 hA hB0 hB => uniq A B hA0 hA hB0 hB, ?_, ?_⟩
  · intro A hA0 hA
    obtain ⟨h1, h2⟩ := init A hA0 hA
    exact ⟨h1, h2, rec_of_ode A (precA A hA0 hA)⟩
  · intro A hA0 hA
    obtain ⟨hB0, hB⟩ := rescaled A hA0 hA
    exact ⟨by linear_combination hB, a144636_integral _ hB0 hB⟩

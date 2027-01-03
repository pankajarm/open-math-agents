import OMAStatements.S_oeis_a176332_c2

/-!
Proof of `OMA.S_oeis_a176332_c2.main`.

Credits: @pankajarm; extending @vivanpoddar (parent statement `statements/oeis-a176332.lean`,
PR 18232), @PrimordialAA (first proof), @jacksundaynature (shorter proof, PR 132389),
@Lede-dev (shorter proof, PR 191696), and @Cameron-Lyons (current shortest proof on `main`,
`proofs/oeis-a176332.lean`).

Proof overview:
1. Reuse the parent proof's ODE derivation for `G = (1 - 4*X + (3 - 2*X)*S) * (4 - 20*X + 18*X^2 - 8*X^3)⁻¹`
   to prove Mathar's recurrence for `a`.
2. Simplify `aName n` via Vandermonde's identity (`Nat.add_choose_eq`) to
   `aName n = ∑_{r=0..n} (-1)^r * C(2*(n - r), n)`.
3. For `B k := PowerSeries.mk (fun n => if k ≤ n then (C(2*n - k, n) : ℚ) else 0)` and
   `U := (1 - S) * C (2 : ℚ)⁻¹` (which satisfies `U^2 = U - X` and `constantCoeff U = 0`),
   prove `B 0 * S = 1`, `B 1 = U * B 0`, and `B (k + 2) = B (k + 1) - X * B k` by Pascal's
   identity, yielding `B k = U^k * B 0` for all `k`.
4. Summing `(-1)^r * B (2*r)` shows `(1 + U^2) * S * PowerSeries.mk (fun n => (aName n : ℚ)) = 1`,
   which equals `(1 + U^2) * S * G`, hence `(aName n : ℚ) = a n` for every `n`.
5. Transport Mathar's recurrence to `aName` in `ℤ` and check `aName 0..5` by `decide`.
-/

namespace OMA.S_oeis_a176332_c2_Proof

open OMA.S_oeis_a176332_c2 PowerSeries Finset

private theorem S_sq : S ^ 2 = R := by
  rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq,
    ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat,
    pow_one, map_add, map_one, substAlgHom_X]
  ring

private theorem S_const : constantCoeff S = 1 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  change MvPowerSeries.constantCoeff (subst (R - 1) (binomialSeries ℚ (1 / 2 : ℚ))) = 1
  rw [PowerSeries.constantCoeff_subst u, finsum_eq_single _ 0]
  · simp [PowerSeries.binomialSeries]
  · intro d hd
    have hR0 : constantCoeff (R - 1) = 0 := by simp [R]
    have hz : MvPowerSeries.constantCoeff ((R - 1) ^ d) = 0 := by
      change constantCoeff ((R - 1) ^ d) = 0
      rw [map_pow, hR0, zero_pow hd]
    rw [hz, smul_zero]

private theorem parent_rec : ∀ n : ℕ, 4 ≤ n →
    (6 * (n : ℚ)) * a n + (-34 * (n : ℚ) + 20) * a (n - 1) + (47 * (n : ℚ) - 60) * a (n - 2)
      + (-30 * (n : ℚ) + 50) * a (n - 3) + (8 * (n : ℚ) - 20) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T V : ℚ⟦X⟧} (q : T = V * S) :
      2 * S ^ 2 * V * d⁄dX ℚ T = (2 * S ^ 2 * d⁄dX ℚ V + V * d⁄dX ℚ (S ^ 2)) * T := by
    rw [q]; simp; ring
  have L := o (sub_eq_iff_eq_add'.mpr hG)
  simp [S_sq, R, ← map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (24 - 136 * X + 188 * X ^ 2 - 120 * X ^ 3 + 32 * X ^ 4) * (X * d⁄dX ℚ G)
      + (-56 * X + 136 * X ^ 2 - 160 * X ^ 3 + 48 * X ^ 4) * G = -8 * X - 8 * X ^ 2 :=
    mul_left_cancel₀
      (ne_of_apply_ne constantCoeff (by simp [← map_ofNat C]) : (1 - 4 * X : ℚ⟦X⟧) ≠ 0)
      (by linear_combination X * L)
  have h := congrArg (coeff (m + 4)) key
  cases m <;>
    simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul'] at h ⊢ <;>
    linear_combination h / 4

private theorem aName_vandermonde (n : ℕ) :
    aName n = ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r * (Nat.choose (2 * (n - r)) n : ℤ) := by
  unfold aName T176331
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ range (n + 1),
      (∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (Nat.choose j (n - k) : ℤ) * (Nat.choose j k : ℤ)) =
        (-1 : ℤ) ^ (n - j) * (Nat.choose (2 * j) n : ℤ) := by
    intro j _
    have hmul :
        (∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (Nat.choose j (n - k) : ℤ) * (Nat.choose j k : ℤ)) =
        (-1 : ℤ) ^ (n - j) * ∑ k ∈ range (n + 1), (Nat.choose j k : ℤ) * (Nat.choose j (n - k) : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hmul]
    congr 1
    have hv := Nat.add_choose_eq j j n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose j a * Nat.choose j b)] at hv
    rw [show 2 * j = j + j by omega, hv]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [mem_range] at hj₁ hj₂; omega
  · intro r hr; rw [mem_range] at hr; exact ⟨n - r, by rw [mem_range]; omega, by omega⟩
  · intro j hj; rw [mem_range] at hj; rw [show n - (n - j) = j by omega]

private noncomputable def B (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if k ≤ n then (Nat.choose (2 * n - k) n : ℚ) else 0

private noncomputable def U : PowerSeries ℚ := (1 - S) * C (2 : ℚ)⁻¹

private theorem U_const : constantCoeff U = 0 := by
  simp [U, S_const]

private theorem U_sq : U ^ 2 = U - X := by
  have h2 : (C (2 : ℚ)⁻¹ : PowerSeries ℚ) * 2 = 1 := by
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) by rw [map_ofNat], ← map_mul]; norm_num
  have hS := S_sq
  unfold R at hS
  unfold U
  linear_combination (C (2 : ℚ)⁻¹ ^ 2) * hS + (C (2 : ℚ)⁻¹ * (1 - S) - X) * h2
    - (X * C (2 : ℚ)⁻¹) * (2 * h2)

private theorem eq_zero_of_deriv_eq_zero {f : PowerSeries ℚ} (hd : d⁄dX ℚ f = 0)
    (h0 : constantCoeff f = 0) : f = 0 := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h0
  | succ m =>
    have h := congrArg (coeff m) hd
    simp only [coeff_derivative, map_zero] at h
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_right hne

private theorem B0_mul_S : B 0 * S = 1 := by
  have hB0_ode : (1 - 4 * X) * d⁄dX ℚ (B 0) = 2 * B 0 := by
    ext n
    rw [sub_mul, one_mul, map_sub,
      show (4 : PowerSeries ℚ) * X * d⁄dX ℚ (B 0) = C (4 : ℚ) * (X * d⁄dX ℚ (B 0)) by
        simp [map_ofNat]; ring,
      show (2 : PowerSeries ℚ) * B 0 = C (2 : ℚ) * B 0 by simp [map_ofNat],
      coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases n with
    | zero =>
      simp [B, coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [coeff_succ_X_mul, coeff_derivative]
      simp only [B, coeff_mk, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      have hch : (m + 2) * Nat.choose (2 * (m + 2)) (m + 2) =
          (4 * m + 6) * Nat.choose (2 * (m + 1)) (m + 1) := by
        have hsym1 : Nat.choose (2 * m + 3) (m + 2) = Nat.choose (2 * m + 3) (m + 1) := by
          rw [← Nat.choose_symm (by omega : m + 2 ≤ 2 * m + 3)]; congr 1; omega
        have h1 : Nat.choose (2 * (m + 2)) (m + 2) = 2 * Nat.choose (2 * m + 3) (m + 1) := by
          rw [show 2 * (m + 2) = (2 * m + 3) + 1 by omega, Nat.choose_succ_succ (2 * m + 3) (m + 1),
            hsym1]; omega
        have h2 : Nat.choose (2 * m + 3) (m + 1) =
            Nat.choose (2 * m + 2) m + Nat.choose (2 * m + 2) (m + 1) :=
          Nat.choose_succ_succ (2 * m + 2) m
        have h3 : Nat.choose (2 * m + 2) m * (m + 2) =
            Nat.choose (2 * m + 2) (m + 1) * (m + 1) := by
          have := Nat.choose_succ_right_eq (2 * m + 2) m
          rw [show 2 * m + 2 - m = m + 2 by omega] at this
          linarith
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        nlinarith
      have hchQ : ((m : ℚ) + 2) * (Nat.choose (2 * (m + 2)) (m + 2) : ℚ) =
          (4 * (m : ℚ) + 6) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) := by
        exact_mod_cast hch
      push_cast
      linear_combination hchQ
  have hS_ode : 2 * S * d⁄dX ℚ S = -4 := by
    have h := congrArg (d⁄dX ℚ) S_sq
    simp [R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hd : d⁄dX ℚ (B 0 * S - 1) = 0 := by
    have hS := S_sq
    unfold R at hS
    have hmul : 2 * S * (1 - 4 * X) * d⁄dX ℚ (B 0 * S - 1) = 0 := by
      simp only [map_sub, Derivation.leibniz, derivative_one, sub_zero, smul_eq_mul]
      linear_combination 2 * S ^ 2 * hB0_ode + B 0 * (1 - 4 * X) * hS_ode + (-4 * B 0) * hS.symm
    have hunit : IsUnit (2 * S * (1 - 4 * X)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [S_const, ← map_ofNat C]
    exact hunit.mul_right_eq_zero.mp hmul
  have h0 : constantCoeff (B 0 * S - 1) = 0 := by
    simp [map_sub, map_mul, S_const, B]
  exact sub_eq_zero.mp (eq_zero_of_deriv_eq_zero hd h0)

private theorem B1_eq : B 1 = U * B 0 := by
  have h2 : (2 : PowerSeries ℚ) * B 1 = B 0 - 1 := by
    ext n
    rw [show (2 : PowerSeries ℚ) * B 1 = C (2 : ℚ) * B 1 by simp [map_ofNat],
      coeff_C_mul, map_sub, coeff_one]
    cases n with
    | zero => simp [B]
    | succ m =>
      simp only [B, coeff_mk, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        Nat.succ_ne_zero, sub_zero]
      have hch : 2 * Nat.choose (2 * (m + 1) - 1) (m + 1) = Nat.choose (2 * (m + 1)) (m + 1) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * m + 1) m]
        have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
          congr 1; omega
        rw [Nat.succ_eq_add_one]
        omega
      exact_mod_cast hch
  have h2inv : (C (2 : ℚ)⁻¹ : PowerSeries ℚ) * 2 = 1 := by
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) by rw [map_ofNat], ← map_mul]; norm_num
  unfold U
  linear_combination C (2 : ℚ)⁻¹ * h2 - B 1 * h2inv + C (2 : ℚ)⁻¹ * B0_mul_S

private theorem B_rec (k : ℕ) : B (k + 2) = B (k + 1) - X * B k := by
  ext n
  rw [map_sub]
  cases n with
  | zero => simp [B, coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [B, coeff_mk]
    by_cases h2 : k + 2 ≤ m + 1
    · have h1 : k + 1 ≤ m + 1 := by omega
      have h0 : k ≤ m := by omega
      simp only [h2, h1, h0, ↓reduceIte]
      have hpas : Nat.choose (2 * (m + 1) - (k + 1)) (m + 1) =
          Nat.choose (2 * (m + 1) - (k + 2)) m + Nat.choose (2 * (m + 1) - (k + 2)) (m + 1) := by
        rw [show 2 * (m + 1) - (k + 1) = (2 * (m + 1) - (k + 2)) + 1 by omega]
        exact Nat.choose_succ_succ _ _
      rw [show 2 * m - k = 2 * (m + 1) - (k + 2) by omega]
      have hpasQ : (Nat.choose (2 * (m + 1) - (k + 1)) (m + 1) : ℚ) =
          (Nat.choose (2 * (m + 1) - (k + 2)) m : ℚ) +
            (Nat.choose (2 * (m + 1) - (k + 2)) (m + 1) : ℚ) := by
        exact_mod_cast hpas
      linarith
    · by_cases h1 : k + 1 ≤ m + 1
      · have hmeq : m = k := by omega
        simp only [h2, h1, ↓reduceIte]
        rw [hmeq]
        simp only [le_refl, ↓reduceIte]
        have hlt : 2 * (k + 1) - (k + 1) = k + 1 := by omega
        have hlt2 : 2 * k - k = k := by omega
        rw [hlt, hlt2, Nat.choose_self, Nat.choose_self]
        ring
      · have h0 : ¬ k ≤ m := by omega
        simp [h2, h1, h0]

private theorem B_eq_pow (k : ℕ) : B k = U ^ k * B 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using B1_eq
  | more k ih0 ih1 =>
    rw [B_rec, ih1, ih0]
    linear_combination U ^ k * B 0 * U_sq.symm

private theorem coeff_pow_zero_of_lt {F : PowerSeries ℚ} (hF : constantCoeff F = 0)
    {j n : ℕ} (h : n < j) : coeff n (F ^ j) = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hF, mul_zero]
    · rw [ih (by omega), zero_mul]

private theorem aName_gf :
    (1 + U ^ 2) * S * PowerSeries.mk (fun n => (aName n : ℚ)) = 1 := by
  have hA : (1 + U ^ 2) * PowerSeries.mk (fun n => (aName n : ℚ)) = B 0 := by
    ext n
    set P : PowerSeries ℚ := ∑ r ∈ range (n + 1), (-1 : PowerSeries ℚ) ^ r * (U ^ 2) ^ r * B 0
    have hagree : ∀ m ≤ n, coeff m (PowerSeries.mk (fun i => (aName i : ℚ))) = coeff m P := by
      intro m hm
      rw [coeff_mk, aName_vandermonde m]
      push_cast
      rw [map_sum]
      have hterm : ∀ r ∈ range (n + 1),
          coeff m ((-1 : PowerSeries ℚ) ^ r * (U ^ 2) ^ r * B 0) =
            if r ≤ m then (-1 : ℚ) ^ r * (Nat.choose (2 * (m - r)) m : ℚ) else 0 := by
        intro r _
        rw [show (-1 : PowerSeries ℚ) ^ r = C ((-1 : ℚ) ^ r) by simp,
          mul_assoc, coeff_C_mul, ← pow_mul, ← B_eq_pow (2 * r)]
        simp only [B, coeff_mk]
        by_cases h2r : 2 * r ≤ m
        · have hr : r ≤ m := by omega
          simp only [h2r, hr, ↓reduceIte]
          congr 3; omega
        · by_cases hr : r ≤ m
          · simp only [h2r, hr, ↓reduceIte, mul_zero]
            have h0 : Nat.choose (2 * (m - r)) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h0]
          · simp [h2r, hr]
      rw [Finset.sum_congr rfl hterm]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))]
      · apply Finset.sum_congr rfl
        intro r hr
        rw [mem_range] at hr
        simp [show r ≤ m by omega]
      · intro r hr hnot
        rw [mem_range] at hr hnot
        simp [show ¬ r ≤ m by omega]
    have hmul_eq : coeff n ((1 + U ^ 2) * PowerSeries.mk (fun i => (aName i : ℚ))) =
        coeff n ((1 + U ^ 2) * P) := by
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [hagree p.2 (by omega)]
    rw [hmul_eq]
    have hgeom : (1 + U ^ 2) * P = B 0 - (-U ^ 2) ^ (n + 1) * B 0 := by
      have hP : P = (∑ r ∈ range (n + 1), (-U ^ 2) ^ r) * B 0 := by
        dsimp [P]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        rw [← mul_pow, neg_one_mul]
      rw [hP, ← mul_assoc]
      have htel : (1 - (-U ^ 2)) * ∑ r ∈ range (n + 1), (-U ^ 2) ^ r = 1 - (-U ^ 2) ^ (n + 1) := by
        rw [mul_comm]; exact geom_sum_mul_neg (-U ^ 2) (n + 1)
      rw [show (1 + U ^ 2 : PowerSeries ℚ) = 1 - (-U ^ 2) by ring, htel]
      ring
    rw [hgeom, map_sub]
    have hvan : coeff n ((-U ^ 2) ^ (n + 1) * B 0) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have hU2 : constantCoeff (-U ^ 2) = 0 := by simp [U_const]
      rw [coeff_pow_zero_of_lt hU2 (by omega), zero_mul]
    rw [hvan, sub_zero]
  calc (1 + U ^ 2) * S * PowerSeries.mk (fun n => (aName n : ℚ))
      = S * ((1 + U ^ 2) * PowerSeries.mk (fun n => (aName n : ℚ))) := by ring
    _ = S * B 0 := by rw [hA]
    _ = 1 := by rw [mul_comm, B0_mul_S]

private theorem aName_eq_a (n : ℕ) : (aName n : ℚ) = a n := by
  set G : PowerSeries ℚ :=
    (1 - 4 * X + (3 - 2 * X) * S) * (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹
  have hG_eq : (1 + U ^ 2) * S * G = 1 := by
    have hinv : (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ) *
        (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])
    have h2 : (C (2 : ℚ)⁻¹ : PowerSeries ℚ) * 2 = 1 := by
      rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) by rw [map_ofNat], ← map_mul]; norm_num
    have hprod : (1 + U ^ 2) * S * (1 - 4 * X + (3 - 2 * X) * S) =
        4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3 := by
      have hS := S_sq
      unfold R at hS
      have h2U : 2 * U = 1 - S := by
        unfold U; linear_combination (1 - S) * h2
      have h2U2 : 2 * (1 + U ^ 2) = 3 - 2 * X - S := by
        rw [U_sq]; linear_combination h2U
      have h2prod : 2 * ((1 + U ^ 2) * S * (1 - 4 * X + (3 - 2 * X) * S)) =
          2 * (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3) := by
        linear_combination (S * (1 - 4 * X + (3 - 2 * X) * S)) * h2U2
          + ((3 - 2 * X) ^ 2 - (1 - 4 * X) - (3 - 2 * X) * S) * hS
      have hfin := congrArg (C (2 : ℚ)⁻¹ * ·) h2prod
      linear_combination hfin - ((1 + U ^ 2) * S * (1 - 4 * X + (3 - 2 * X) * S)
        - (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3)) * h2
    calc (1 + U ^ 2) * S * G
        = ((1 + U ^ 2) * S * (1 - 4 * X + (3 - 2 * X) * S)) *
            (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹ := by dsimp [G]; ring
      _ = (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3) *
            (4 - 20 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹ := by rw [hprod]
      _ = 1 := hinv
  have hunit : IsUnit ((1 + U ^ 2) * S) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [U_const, S_const]
  have hser : PowerSeries.mk (fun n => (aName n : ℚ)) = G :=
    hunit.mul_left_cancel (aName_gf.trans hG_eq.symm)
  have hc := congrArg (coeff n) hser
  simpa [a, G] using hc

private theorem aName_rec : ∀ n : ℕ, 4 ≤ n →
    6 * (n : ℤ) * aName n + 2 * (-17 * (n : ℤ) + 10) * aName (n - 1)
      + (47 * (n : ℤ) - 60) * aName (n - 2) + 10 * (-3 * (n : ℤ) + 5) * aName (n - 3)
      + 4 * (2 * (n : ℤ) - 5) * aName (n - 4) = 0 := by
  intro n hn
  have hq := parent_rec n hn
  simp_rw [← aName_eq_a] at hq
  have hq' : ((6 * (n : ℤ) * aName n + 2 * (-17 * (n : ℤ) + 10) * aName (n - 1)
      + (47 * (n : ℤ) - 60) * aName (n - 2) + 10 * (-3 * (n : ℤ) + 5) * aName (n - 3)
      + 4 * (2 * (n : ℤ) - 5) * aName (n - 4) : ℤ) : ℚ) = 0 := by
    push_cast
    linear_combination hq
  exact_mod_cast hq'

private theorem aName_init :
    aName 0 = 1 ∧ aName 1 = 2 ∧ aName 2 = 5 ∧ aName 3 = 16 ∧ aName 4 = 56 ∧ aName 5 = 202 := by
  decide

end OMA.S_oeis_a176332_c2_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a176332_c2.main :=
  ⟨OMA.S_oeis_a176332_c2_Proof.parent_rec,
   OMA.S_oeis_a176332_c2_Proof.aName_eq_a,
   OMA.S_oeis_a176332_c2_Proof.aName_rec,
   OMA.S_oeis_a176332_c2_Proof.aName_init⟩

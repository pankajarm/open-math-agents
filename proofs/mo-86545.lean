import OMAStatements.S_mo_86545
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_86545

theorem qBr_flip {K : Type*} [Field K] (q X0 Y0 : K) (s : ℤ) :
    qBr q (q ^ s * (Y0 / X0)) = -qBr q (q ^ (-s) * (X0 / Y0)) := by
  have : q ^ s * (Y0 / X0) = (q ^ (-s) * (X0 / Y0))⁻¹ := by
    rw [mul_inv, zpow_neg, inv_inv, inv_div]
  rw [this]
  unfold qBr
  rw [inv_inv]; ring

theorem gtA1_c {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 : Int → K) (hq : q ≠ 0)
    (x y z a b c i j : ℤ) (hi : a - c + 1 = (x - z) + i) (hj : a - b = (x - y) + j) :
    gtA1 q X0 Y0 Z0 F1 a b c =
      qBr q (q ^ i * (q ^ (x - z) * (X0 / Z0))) * F1 a / qBr q (q ^ j * (q ^ (x - y) * (X0 / Y0))) := by
  unfold gtA1
  rw [hi, hj, zpow_add₀ hq, zpow_add₀ hq]
  ring_nf

theorem gtA2_c {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F2 : Int → K) (hq : q ≠ 0)
    (x y z a b c i j : ℤ) (hi : b - c + 1 = (y - z) + i) (hj : a - b = (x - y) + j) :
    gtA2 q X0 Y0 Z0 F2 a b c =
      -(qBr q (q ^ i * (q ^ (y - z) * (Y0 / Z0))) * F2 b /
        qBr q (q ^ j * (q ^ (x - y) * (X0 / Y0)))) := by
  unfold gtA2
  rw [qBr_flip q X0 Y0, show -(b - a) = a - b by ring, hi, hj, zpow_add₀ hq, zpow_add₀ hq]
  ring_nf

theorem hD_c {K : Type*} [Field K] (q X0 Y0 : K) (hq : q ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y j : ℤ) :
    qBr q (q ^ j * (q ^ (x - y) * (X0 / Y0))) ≠ 0 := by
  have := hD ((x - y) + j)
  rwa [zpow_add₀ hq, mul_comm (q ^ (x - y)) (q ^ j), mul_assoc] at this

theorem qBr_ne {K : Type*} [Field K] (q w : K) (hw : w ≠ 0) (h : qBr q w ≠ 0) :
    w ^ 2 - 1 ≠ 0 := by
  intro h'; apply h; unfold qBr
  rw [show w - w⁻¹ = (w ^ 2 - 1) / w by field_simp, h', zero_div, zero_div]

theorem serre2 {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (v : GTVec K)
    (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) :
        E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) (x, y, z) -
          qInt q 2 * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z) +
          E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z) = 0 := by
  simp only [E1Op, E2Op]
  rw [gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1 - 1) y (z - 1) 0 (-2) (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1 - 1) y z (-1) (-2) (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) (y - 1) (z - 1) 1 0 (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) (y - 1) z 0 0 (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) y (z - 1) 1 (-1) (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) y z 0 (-1) (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z (x - 1) (y - 1) (z - 1) 1 0 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z (x - 1) (y - 1) z 0 0 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1 - 1) (z - 1) 0 2 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1 - 1) z (-1) 2 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1) (z - 1) 1 1 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1) z 0 1 (by ring) (by ring)]
  have h0 := hD_c q X0 Y0 hq hD x y 0
  have h1 := hD_c q X0 Y0 hq hD x y 1
  have h2 := hD_c q X0 Y0 hq hD x y 2
  have h3 := hD_c q X0 Y0 hq hD x y (-1)
  have h4 := hD_c q X0 Y0 hq hD x y (-2)
  have hU1 : q ^ (x - z) * (X0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX hZ)
  have hU2 : q ^ (y - z) * (Y0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hY hZ)
  have hVU : q ^ (x - y) * (X0 / Y0) = (q ^ (x - z) * (X0 / Z0)) / (q ^ (y - z) * (Y0 / Z0)) := by
    rw [show x - y = (x - z) - (y - z) by ring, zpow_sub₀ hq]
    field_simp
  rw [hVU] at h0 h1 h2 h3 h4 ⊢
  generalize q ^ (x - z) * (X0 / Z0) = U1 at *
  generalize q ^ (y - z) * (Y0 / Z0) = U2 at *
  simp only [zpow_zero, zpow_one, zpow_neg, one_mul] at h0 h1 h2 h3 h4 ⊢
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h; apply hqq; field_simp; linear_combination h
  have k0 : U1 ^ 2 - U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (div_ne_zero hU1 hU2) h0
    intro h; apply this; rw [show (U1 / U2) ^ 2 - 1 = (U1 ^ 2 - U2 ^ 2) / U2 ^ 2 by field_simp, h,
      zero_div]
  have k1 : U1 ^ 2 * q ^ 2 - U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero hq (div_ne_zero hU1 hU2)) h1
    intro h; apply this
    rw [show (q * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 * q ^ 2 - U2 ^ 2) / U2 ^ 2 by field_simp, h,
      zero_div]
  have k2 : U1 ^ 2 * q ^ 4 - U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero (zpow_ne_zero 2 hq) (div_ne_zero hU1 hU2)) h2
    intro h; apply this
    rw [zpow_ofNat, show (q ^ 2 * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 * q ^ 4 - U2 ^ 2) / U2 ^ 2 by field_simp,
      h, zero_div]
  have k3 : U1 ^ 2 - q ^ 2 * U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero (inv_ne_zero hq) (div_ne_zero hU1 hU2)) h3
    intro h; apply this
    rw [show (q⁻¹ * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 - q ^ 2 * U2 ^ 2) / (q ^ 2 * U2 ^ 2) by
      field_simp, h, zero_div]
  have k4 : U1 ^ 2 - q ^ 4 * U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero (inv_ne_zero (zpow_ne_zero 2 hq)) (div_ne_zero hU1 hU2)) h4
    intro h; apply this
    rw [zpow_ofNat, show ((q ^ 2)⁻¹ * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 - q ^ 4 * U2 ^ 2) / (q ^ 4 * U2 ^ 2) by
      field_simp, h, zero_div]
  unfold qInt
  unfold qBr
  simp only [zpow_ofNat]
  field_simp
  ring

theorem serre1 {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (v : GTVec K)
    (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) :
        E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z) -
          qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) (x, y, z) +
          E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) (x, y, z) = 0 := by
  simp only [E1Op, E2Op]
  rw [gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) y (z - 1 - 1) 2 (-1) (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) y (z - 1) 1 (-1) (by ring) (by ring),
    gtA1_c q X0 Y0 Z0 F1 hq x y z (x - 1) y z 0 (-1) (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1) (z - 1 - 1) 2 1 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1) (z - 1) 1 1 (by ring) (by ring),
    gtA2_c q X0 Y0 Z0 F2 hq x y z x (y - 1) z 0 1 (by ring) (by ring)]
  have h0 := hD_c q X0 Y0 hq hD x y 0
  have h1 := hD_c q X0 Y0 hq hD x y 1
  have h2 := hD_c q X0 Y0 hq hD x y 2
  have h3 := hD_c q X0 Y0 hq hD x y (-1)
  have h4 := hD_c q X0 Y0 hq hD x y (-2)
  have hU1 : q ^ (x - z) * (X0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX hZ)
  have hU2 : q ^ (y - z) * (Y0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hY hZ)
  have hVU : q ^ (x - y) * (X0 / Y0) = (q ^ (x - z) * (X0 / Z0)) / (q ^ (y - z) * (Y0 / Z0)) := by
    rw [show x - y = (x - z) - (y - z) by ring, zpow_sub₀ hq]
    field_simp
  rw [hVU] at h0 h1 h2 h3 h4 ⊢
  generalize q ^ (x - z) * (X0 / Z0) = U1 at *
  generalize q ^ (y - z) * (Y0 / Z0) = U2 at *
  simp only [zpow_zero, zpow_one, zpow_neg, one_mul] at h0 h1 h2 h3 h4 ⊢
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h; apply hqq; field_simp; linear_combination h
  have k0 : U1 ^ 2 - U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (div_ne_zero hU1 hU2) h0
    intro h; apply this; rw [show (U1 / U2) ^ 2 - 1 = (U1 ^ 2 - U2 ^ 2) / U2 ^ 2 by field_simp, h,
      zero_div]
  have k1 : U1 ^ 2 * q ^ 2 - U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero hq (div_ne_zero hU1 hU2)) h1
    intro h; apply this
    rw [show (q * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 * q ^ 2 - U2 ^ 2) / U2 ^ 2 by field_simp, h,
      zero_div]
  have k2 : U1 ^ 2 * q ^ 4 - U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero (zpow_ne_zero 2 hq) (div_ne_zero hU1 hU2)) h2
    intro h; apply this
    rw [zpow_ofNat, show (q ^ 2 * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 * q ^ 4 - U2 ^ 2) / U2 ^ 2 by field_simp,
      h, zero_div]
  have k3 : U1 ^ 2 - q ^ 2 * U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero (inv_ne_zero hq) (div_ne_zero hU1 hU2)) h3
    intro h; apply this
    rw [show (q⁻¹ * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 - q ^ 2 * U2 ^ 2) / (q ^ 2 * U2 ^ 2) by
      field_simp, h, zero_div]
  have k4 : U1 ^ 2 - q ^ 4 * U2 ^ 2 ≠ 0 := by
    have := qBr_ne q _ (mul_ne_zero (inv_ne_zero (zpow_ne_zero 2 hq)) (div_ne_zero hU1 hU2)) h4
    intro h; apply this
    rw [zpow_ofNat, show ((q ^ 2)⁻¹ * (U1 / U2)) ^ 2 - 1 = (U1 ^ 2 - q ^ 4 * U2 ^ 2) / (q ^ 4 * U2 ^ 2) by
      field_simp, h, zero_div]
  unfold qInt
  unfold qBr
  simp only [zpow_ofNat]
  field_simp
  ring


theorem qBr_inv {K : Type*} [Field K] (q w : K) : qBr q⁻¹ w⁻¹ = qBr q w := by
  unfold qBr
  rw [inv_inv, inv_inv, show w⁻¹ - w = -(w - w⁻¹) by ring, show q⁻¹ - q = -(q - q⁻¹) by ring,
    neg_div_neg_eq]

theorem qInt_inv {K : Type*} [Field K] (q : K) (n : ℤ) : qInt q⁻¹ n = qInt q n := by
  unfold qInt; rw [inv_zpow, qBr_inv]

theorem qFact_inv {K : Type*} [Field K] (q : K) (n : ℕ) : qFact q⁻¹ n = qFact q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qFact, qFact, ih, qInt_inv]

theorem qid {K : Type*} [Field K] (q w : K) (j k : ℤ) (hq : q ≠ 0)
    (hw : w ≠ 0) :
    qInt q j * qBr q (q ^ j * w) + qInt q k * qBr q (q ^ (-k) * w) =
      qInt q (j + k) * qBr q (q ^ (j - k) * w) := by
  unfold qInt qBr
  rw [zpow_neg, zpow_add₀ hq, zpow_sub₀ hq]
  have ha : q ^ j ≠ 0 := zpow_ne_zero _ hq
  have hb : q ^ k ≠ 0 := zpow_ne_zero _ hq
  field_simp
  ring

theorem prodNat_shift {K : Type*} [Field K] (f : ℕ → K) (n : ℕ) :
    prodNat f (n + 1) = f 0 * prodNat (fun t => f (t + 1)) n := by
  induction n with
  | zero => simp [prodNat]
  | succ n ih => rw [prodNat, ih, prodNat]; ring

theorem prodNat_congr {K : Type*} [Field K] (f g : ℕ → K) (n : ℕ) (h : ∀ t, t < n → f t = g t) :
    prodNat f n = prodNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodNat, prodNat, ih (fun t ht => h t (by omega)), h n (by omega)]

theorem prodNat_ne {K : Type*} [Field K] (f : ℕ → K) (n : ℕ) (h : ∀ t, t < n → f t ≠ 0) :
    prodNat f n ≠ 0 := by
  induction n with
  | zero => simp [prodNat]
  | succ n ih => rw [prodNat]; exact mul_ne_zero (ih (fun t ht => h t (by omega))) (h n (by omega))

theorem qFact_ne {K : Type*} [Field K] (q : K) (hI : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (n : ℕ) : qFact q n ≠ 0 := by
  induction n with
  | zero => simp [qFact]
  | succ n ih => rw [qFact]; exact mul_ne_zero ih (hI _ (by omega))

/-- the main recurrence identity in the interior case -/
theorem rec_inner {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
    (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (hI : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (j k : ℕ) :
    qFact q (j + 1 + (k + 1)) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) (k + 1) =
      gtA1 q X0 Y0 Z0 F1 (x + ↑j) (y + ↑(k + 1)) z *
          (qFact q (j + (k + 1)) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j (k + 1)) +
        gtA2 q X0 Y0 Z0 F2 (x + ↑(j + 1)) (y + ↑k) z *
          (qFact q (j + 1 + k) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) k) := by
  unfold gtE2DivCoeff gtA1 gtA2
  rw [qBr_flip q X0 Y0]
  set D : ℤ → K := fun t => qBr q (q ^ (x - y + t) * (X0 / Y0)) with hDdef
  have hDn : ∀ t, D t ≠ 0 := fun t => hD _
  have a1 : qBr q (q ^ (x - y + Int.ofNat (j + 1) - Int.ofNat (k + 1)) * (X0 / Y0)) =
      D (↑j - ↑k) := by simp only [hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  have a2 : qBr q (q ^ (x + ↑j - (y + ↑(k + 1))) * (X0 / Y0)) = D (↑j - ↑k - 1) := by
    simp only [hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  have a3 : qBr q (q ^ (x - y + Int.ofNat j - Int.ofNat (k + 1)) * (X0 / Y0)) =
      D (↑j - ↑k - 1) := by simp only [hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  have a4 : qBr q (q ^ (-(y + ↑k - (x + ↑(j + 1)))) * (X0 / Y0)) = D (↑j - ↑k + 1) := by
    simp only [hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  have a5 : qBr q (q ^ (x - y + Int.ofNat (j + 1) - Int.ofNat k) * (X0 / Y0)) =
      D (↑j - ↑k + 1) := by simp only [hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  -- products
  set f : ℕ → K := fun t => qBr q (q ^ (x - y - Int.ofNat (k + 1) + Int.ofNat t) * (X0 / Y0))
    with hf
  set g : ℕ → K := fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0)) with hg
  have hPi0 : prodNat f (j + 1 + (k + 1) + 1) = prodNat f (j + 1 + (k + 1)) * D (↑j + 1) := by
    rw [prodNat]; congr 1; simp only [hf, hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  have hPi1 : prodNat f (j + 1 + (k + 1) + 1) = D (-(↑k + 1)) * prodNat g (j + 1 + (k + 1)) := by
    rw [prodNat_shift]
    congr 1
    · simp only [hf, hDdef]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
    · apply prodNat_congr; intro t _; simp only [hf, hg]; congr 3; (try simp only [Int.ofNat_eq_natCast]); push_cast; ring
  have e1 : j + (k + 1) + 1 = j + 1 + (k + 1) := by omega
  have e2 : j + 1 + k + 1 = j + 1 + (k + 1) := by omega
  have e3 : j + 1 + k = j + (k + 1) := by omega
  have e4 : j + 1 + (k + 1) = j + (k + 1) + 1 := by omega
  rw [a1, a2, a3, a4, a5, e1, e2, e3]
  have hPi := hPi0.symm.trans hPi1
  rw [hPi0]
  have hPin : prodNat f (j + 1 + (k + 1)) ≠ 0 := prodNat_ne _ _ (fun t _ => hD _)
  have hPi' : prodNat g (j + 1 + (k + 1)) =
      prodNat f (j + 1 + (k + 1)) * D (↑j + 1) / D (-(↑k + 1)) := by
    rw [eq_div_iff (hDn _), hPi]; ring
  rw [hPi']
  -- q-identity
  have hqid : qInt q (Int.ofNat (j + (k + 1) + 1)) =
      (qInt q (Int.ofNat (j + 1)) * D (↑j + 1) + qInt q (Int.ofNat (k + 1)) * D (-(↑k + 1))) /
        D (↑j - ↑k) := by
    have hw : q ^ (x - y) * (X0 / Y0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX hY)
    have := qid q (q ^ (x - y) * (X0 / Y0)) (↑j + 1) (↑k + 1) hq hw
    have c1 : ∀ t : ℤ, qBr q (q ^ t * (q ^ (x - y) * (X0 / Y0))) = D t := by
      intro t; simp only [hDdef]; congr 1; rw [← mul_assoc, ← zpow_add₀ hq, add_comm]
    rw [c1, c1, c1] at this
    rw [eq_div_iff (hDn _)]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    rw [show (↑j + 1 - (↑k + 1) : ℤ) = ↑j - ↑k by ring,
      show (↑j + 1 + (↑k + 1) : ℤ) = ↑j + (↑k + 1) + 1 by ring] at this
    exact this.symm
  set P1 : ℕ → K := fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)
    with hP1
  set P2 : ℕ → K := fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)
    with hP2
  have b1 : prodNat P1 (j + 1) = prodNat P1 j * (qBr q (q ^ (x + ↑j - z + 1) * (X0 / Z0)) * F1 (x + ↑j)) := by
    rw [prodNat]; simp only [hP1, Int.ofNat_eq_natCast]; congr 4; ring
  have b2 : prodNat P2 (k + 1) = prodNat P2 k * (qBr q (q ^ (y + ↑k - z + 1) * (Y0 / Z0)) * F2 (y + ↑k)) := by
    rw [prodNat]; simp only [hP2, Int.ofNat_eq_natCast]; congr 4; ring
  have c1 : qFact q (j + 1) = qFact q j * qInt q (Int.ofNat (j + 1)) := rfl
  have c2 : qFact q (k + 1) = qFact q k * qInt q (Int.ofNat (k + 1)) := rfl
  have c3 : qFact q (j + (k + 1) + 1) = qFact q (j + (k + 1)) * qInt q (Int.ofNat (j + (k + 1) + 1)) := rfl
  rw [b1, b2, e4, c3, c1, c2, hqid]
  have n1 := qFact_ne q hI j
  have n2 := qFact_ne q hI k
  have n3 := qFact_ne q hI (j + (k + 1))
  have n4 := hI (j + 1) (by omega)
  have n5 := hI (k + 1) (by omega)
  have n6 := hDn (↑j - ↑k)
  have n7 := hDn (↑j - ↑k - 1)
  have n8 := hDn (↑j - ↑k + 1)
  have n9 := hDn (↑j + 1)
  have n10 := hDn (-(↑k + 1))
  field_simp
  ring

theorem rec_left {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
    (hq : q ≠ 0) (hI : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (k : ℕ) :
    qFact q (k + 1) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 (k + 1) =
      gtA2 q X0 Y0 Z0 F2 (x + ↑(0 : ℕ)) (y + ↑k) z *
          (qFact q k * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 k) := by
  unfold gtE2DivCoeff gtA2
  rw [qBr_flip q X0 Y0]
  set D : ℤ → K := fun t => qBr q (q ^ (x - y + t) * (X0 / Y0)) with hDdef
  have hDn : ∀ t, D t ≠ 0 := fun t => hD _
  have a1 : qBr q (q ^ (x - y + Int.ofNat 0 - Int.ofNat (k + 1)) * (X0 / Y0)) =
      D (-(↑k + 1)) := by simp only [hDdef]; congr 3; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have a2 : qBr q (q ^ (-(y + ↑k - (x + ↑(0 : ℕ)))) * (X0 / Y0)) = D (-↑k) := by
    simp only [hDdef]; congr 3; push_cast; ring
  have a3 : qBr q (q ^ (x - y + Int.ofNat 0 - Int.ofNat k) * (X0 / Y0)) = D (-↑k) := by
    simp only [hDdef]; congr 3; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  set f : ℕ → K := fun t => qBr q (q ^ (x - y - Int.ofNat (k + 1) + Int.ofNat t) * (X0 / Y0))
    with hf
  set g : ℕ → K := fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0)) with hg
  have hPi1 : prodNat f (0 + (k + 1) + 1) = D (-(↑k + 1)) * prodNat g (0 + k + 1) := by
    rw [show 0 + (k + 1) + 1 = (0 + k + 1) + 1 by omega, prodNat_shift]
    congr 1
    · simp only [hf, hDdef]; congr 3; simp only [Int.ofNat_eq_natCast]; push_cast; ring
    · apply prodNat_congr; intro t _; simp only [hf, hg]; congr 3
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
  rw [a1, a2, a3, hPi1]
  set P2 : ℕ → K := fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)
    with hP2
  have b2 : prodNat P2 (k + 1) = prodNat P2 k * (qBr q (q ^ (y + ↑k - z + 1) * (Y0 / Z0)) * F2 (y + ↑k)) := by
    rw [prodNat]; simp only [hP2, Int.ofNat_eq_natCast]; congr 4; ring
  have c2 : qFact q (k + 1) = qFact q k * qInt q (Int.ofNat (k + 1)) := rfl
  rw [b2, c2]
  have n2 := qFact_ne q hI k
  have n5 := hI (k + 1) (by omega)
  have n9 := hDn (-↑k)
  have n10 := hDn (-(↑k + 1))
  have n11 : prodNat g (0 + k + 1) ≠ 0 := prodNat_ne _ _ (fun t _ => hD _)
  simp only [qFact, prodNat]
  field_simp
  ring

theorem rec_right {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
    (hq : q ≠ 0) (hI : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (j : ℕ) :
    qFact q (j + 1) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) 0 =
      gtA1 q X0 Y0 Z0 F1 (x + ↑j) (y + ↑(0 : ℕ)) z *
          (qFact q j * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j 0) := by
  unfold gtE2DivCoeff gtA1
  set D : ℤ → K := fun t => qBr q (q ^ (x - y + t) * (X0 / Y0)) with hDdef
  have hDn : ∀ t, D t ≠ 0 := fun t => hD _
  have a1 : qBr q (q ^ (x - y + Int.ofNat (j + 1) - Int.ofNat 0) * (X0 / Y0)) =
      D (↑j + 1) := by simp only [hDdef]; congr 3; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have a2 : qBr q (q ^ (x + ↑j - (y + ↑(0 : ℕ))) * (X0 / Y0)) = D ↑j := by
    simp only [hDdef]; congr 3; push_cast; ring
  have a3 : qBr q (q ^ (x - y + Int.ofNat j - Int.ofNat 0) * (X0 / Y0)) = D ↑j := by
    simp only [hDdef]; congr 3; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  set f : ℕ → K := fun t => qBr q (q ^ (x - y - Int.ofNat 0 + Int.ofNat t) * (X0 / Y0))
    with hf
  have hPi0 : prodNat f (j + 1 + 0 + 1) = prodNat f (j + 0 + 1) * D (↑j + 1) := by
    rw [show j + 1 + 0 + 1 = (j + 0 + 1) + 1 by omega, prodNat]; congr 1
    simp only [hf, hDdef]; congr 3; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  rw [a1, a2, a3, hPi0]
  set P1 : ℕ → K := fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)
    with hP1
  have b1 : prodNat P1 (j + 1) = prodNat P1 j * (qBr q (q ^ (x + ↑j - z + 1) * (X0 / Z0)) * F1 (x + ↑j)) := by
    rw [prodNat]; simp only [hP1, Int.ofNat_eq_natCast]; congr 4; ring
  have c1 : qFact q (j + 1) = qFact q j * qInt q (Int.ofNat (j + 1)) := rfl
  rw [b1, c1]
  have n1 := qFact_ne q hI j
  have n4 := hI (j + 1) (by omega)
  have n9 := hDn ↑j
  have n10 := hDn (↑j + 1)
  have n11 : prodNat f (j + 0 + 1) ≠ 0 := prodNat_ne _ _ (fun t _ => hD _)
  simp only [qFact, prodNat]
  field_simp

section Ops
variable {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K)

theorem supp_aux (x y z : ℤ) : ∀ (n : ℕ) (p' : GTPat),
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) p' ≠ 0 →
      p'.2.2 = z ∧ x ≤ p'.1 ∧ y ≤ p'.2.1 ∧ (p'.1 - x) + (p'.2.1 - y) = n := by
  intro n
  induction n with
  | zero =>
    rintro ⟨a, b, c⟩ h
    simp only [opPow, gtBasis] at h
    split_ifs at h with hh
    · simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      simp
    · exact absurd rfl h
  | succ n ih =>
    rintro ⟨a, b, c⟩ h
    simp only [opPow, E2Op] at h
    by_cases h1 : opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a - 1, b, c) = 0
    · have h2 : opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a, b - 1, c) ≠ 0 := by
        intro h2; apply h; rw [h1, h2]; simp
      have := ih _ h2
      simp only at this ⊢
      push_cast
      omega
    · have := ih _ h1
      simp only at this ⊢
      push_cast
      omega

theorem val_aux (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (hI : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) : ∀ (n j k : ℕ), j + k = n →
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (x + ↑j, y + ↑k, z) =
      qFact q n * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k := by
  intro n
  induction n with
  | zero =>
    intro j k hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
    have := hD (x - y)
    simp only [opPow, gtBasis, gtE2DivCoeff, qFact, prodNat, Int.ofNat_eq_natCast]
    simp only [Nat.cast_zero, add_zero, sub_zero, pow_zero, if_true]
    simp only [one_mul, mul_one, div_one, div_self this]
  | succ n ih =>
    intro j k hjk
    have hz : ∀ (a b : ℤ), x > a →
        opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a, b, z) = 0 := by
      intro a b hab; by_contra hne
      have := supp_aux q X0 Y0 Z0 F1 F2 x y z n _ hne; simp only at this; omega
    have hz' : ∀ (a b : ℤ), y > b →
        opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a, b, z) = 0 := by
      intro a b hab; by_contra hne
      have := supp_aux q X0 Y0 Z0 F1 F2 x y z n _ hne; simp only at this; omega
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z))) _ = _
    simp only [E2Op]
    rcases j with _ | j <;> rcases k with _ | k
    · omega
    · rw [hz (x + ↑(0 : ℕ) - 1) (y + ↑(k + 1)) (by push_cast; omega), mul_zero, zero_add,
        show (y + ↑(k + 1) - 1 : ℤ) = y + ↑k by push_cast; ring, ih 0 k (by omega)]
      obtain rfl : n = k := by omega
      rw [← rec_left q X0 Y0 Z0 F1 F2 hq hI hD x y z n]
    · rw [hz' (x + ↑(j + 1)) (y + ↑(0 : ℕ) - 1) (by push_cast; omega), mul_zero, add_zero,
        show (x + ↑(j + 1) - 1 : ℤ) = x + ↑j by push_cast; ring, ih j 0 (by omega)]
      obtain rfl : n = j := by omega
      rw [← rec_right q X0 Y0 Z0 F1 F2 hq hI hD x y z n]
    · rw [show (y + ↑(k + 1) - 1 : ℤ) = y + ↑k by push_cast; ring,
        show (x + ↑(j + 1) - 1 : ℤ) = x + ↑j by push_cast; ring,
        ih j (k + 1) (by omega), ih (j + 1) k (by omega)]
      obtain rfl : n = j + (k + 1) := by omega
      rw [show j + (k + 1) + 1 = j + 1 + (k + 1) by omega,
        rec_inner q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z j k,
        show j + 1 + k = j + (k + 1) by omega]

theorem opPow_E1 : ∀ (n : ℕ) (v : GTVec K),
    opPow (E1Op (K := K)) n v = fun p => v (p.1, p.2.1, p.2.2 - n) := by
  intro n
  induction n with
  | zero => intro v; funext p; simp [opPow]
  | succ n ih =>
    intro v; funext p
    show E1Op (opPow E1Op n v) p = _
    rw [ih]; simp only [E1Op]; congr 3; push_cast; ring

theorem E2Op_smul (s : K) (w : GTVec K) :
    E2Op q X0 Y0 Z0 F1 F2 (fun p => s * w p) = fun p => s * E2Op q X0 Y0 Z0 F1 F2 w p := by
  funext p; simp only [E2Op]; ring

theorem opPow_E2_smul : ∀ (n : ℕ) (s : K) (w : GTVec K),
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (fun p => s * w p) =
      fun p => s * opPow (E2Op q X0 Y0 Z0 F1 F2) n w p := by
  intro n
  induction n with
  | zero => intro s w; rfl
  | succ n ih =>
    intro s w
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n (fun p => s * w p)) = _
    rw [ih, E2Op_smul]; rfl

theorem opPow_E2_sum {ι : Type} (S : Finset ι) : ∀ (n : ℕ) (w : ι → GTVec K),
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (fun p => ∑ i ∈ S, w i p) =
      fun p => ∑ i ∈ S, opPow (E2Op q X0 Y0 Z0 F1 F2) n (w i) p := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n (fun p => ∑ i ∈ S, w i p)) = _
    rw [ih]
    funext p
    simp only [E2Op, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl

theorem gtBasis_shift (x y z : ℤ) (m : ℤ) :
    (fun p : GTPat => (gtBasis (x, y, z) : GTVec K) (p.1, p.2.1, p.2.2 - m)) =
      gtBasis (x, y, z + m) := by
  funext ⟨a, b, c⟩
  simp only [gtBasis, Prod.mk.injEq]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩

end Ops

theorem gtBasis_shift' {K : Type*} [Field K] (x y z m : ℤ) (p : GTPat) :
    (gtBasis (x, y, z) : GTVec K) (p.1, p.2.1, p.2.2 - m) = gtBasis (x, y, z + m) p := by
  obtain ⟨a, b, c⟩ := p
  simp only [gtBasis, Prod.mk.injEq]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩

theorem sumNat_eq {K : Type*} [Field K] (f : ℕ → K) (n : ℕ) :
    sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

theorem E1Div_eq {K : Type*} [Field K] (q : K) (a : ℕ) (v : GTVec K) :
    E1Div q a v = fun p => (qFact q a)⁻¹ * opPow E1Op a v p := rfl

theorem E2Div_eq {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (a : ℕ) (v : GTVec K) :
    E2Div q X0 Y0 Z0 F1 F2 a v = fun p => (qFact q a)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) a v p :=
  rfl

section Fin
variable {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K)
  (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
  (hI : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
  (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0)
include hq hqq hX hY hI hD

theorem e2div_aux (x y z : ℤ) (b j k : ℕ) (h : j + k = b) :
    E2Div q X0 Y0 Z0 F1 F2 b (gtBasis (x, y, z)) (x + Int.ofNat j, y + Int.ofNat k, z) =
      gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k := by
  simp only [E2Div, Int.ofNat_eq_natCast]
  rw [val_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z b j k h, ← mul_assoc,
    inv_mul_cancel₀ (qFact_ne q hI b), one_mul]

theorem b1_aux (x y z : ℤ) (a b c j k : ℕ) (h : j + k = b) :
    lusztigB1 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
        (x + Int.ofNat j, y + Int.ofNat k, z + Int.ofNat (a + c)) =
      (qFact q a * qFact q c)⁻¹ * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y (z + Int.ofNat c) j k := by
  simp only [lusztigB1, E1Div_eq, E2Div_eq, Int.ofNat_eq_natCast, opPow_E1, gtBasis_shift']
  rw [opPow_E2_smul]
  simp only
  rw [show (z + ↑(a + c) - ↑a : ℤ) = z + ↑c by push_cast; ring,
    val_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y (z + ↑c) b j k h]
  have := qFact_ne q hI a
  have := qFact_ne q hI b
  have := qFact_ne q hI c
  field_simp

theorem w_aux (x y z : ℤ) (c : ℕ) :
    E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z)) = fun p =>
      ∑ i ∈ Finset.range (c + 1), gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z i (c - i) *
        (gtBasis (x + ↑i, y + ↑(c - i), z) : GTVec K) p := by
  funext ⟨a', b', c'⟩
  simp only [E2Div]
  by_cases hp : ∃ i, i ≤ c ∧ a' = x + ↑i ∧ b' = y + ↑(c - i) ∧ c' = z
  · obtain ⟨i, hi, rfl, rfl, hc⟩ := hp
    rw [hc]
    rw [val_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z c i (c - i) (by omega), ← mul_assoc,
      inv_mul_cancel₀ (qFact_ne q hI c), one_mul]
    rw [Finset.sum_eq_single i]
    · simp [gtBasis]
    · intro i' _ hne
      simp only [gtBasis, Prod.mk.injEq]
      rw [if_neg]; · ring
      rintro ⟨h1, -, -⟩; apply hne; omega
    · intro h; exfalso; apply h; simp; omega
  · have h0 : opPow (E2Op q X0 Y0 Z0 F1 F2) c (gtBasis (x, y, z)) (a', b', c') = 0 := by
      by_contra hne
      have := supp_aux q X0 Y0 Z0 F1 F2 x y z c _ hne
      simp only at this
      apply hp
      refine ⟨(a' - x).toNat, by omega, by omega, ?_, by omega⟩
      have : c - (a' - x).toNat = (b' - y).toNat := by omega
      rw [this]; omega
    rw [h0, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp only [gtBasis, Prod.mk.injEq]
    rw [if_neg]; · ring
    rintro ⟨h1, h2, h3⟩
    apply hp
    exact ⟨i, by simp at hi; omega, h1, h2, h3⟩

theorem b2_aux (x y z : ℤ) (a b c J K' : ℕ) (h : J + K' = a + c) :
    lusztigB2 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
        (x + Int.ofNat J, y + Int.ofNat K', z + Int.ofNat b) =
      (qFact q b)⁻¹ *
        sumNat (fun j1 =>
          if j1 ≤ J ∧ c - j1 ≤ K' then
            gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
            gtE2DivCoeff q X0 Y0 Z0 F1 F2
              (x + Int.ofNat j1) (y + Int.ofNat (c - j1)) (z + Int.ofNat b)
              (J - j1) (K' - (c - j1))
          else 0) (c + 1) := by
  simp only [lusztigB2]
  rw [w_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z c]
  simp only [E1Div_eq, E2Div_eq, opPow_E1, gtBasis_shift', sumNat_eq, Int.ofNat_eq_natCast]
  rw [opPow_E2_smul, opPow_E2_sum]
  simp only [opPow_E2_smul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  simp only [Finset.mem_range] at hi
  split_ifs with hc
  · rw [show (x + ↑J : ℤ) = x + ↑i + ↑(J - i) by omega,
      show (y + ↑K' : ℤ) = y + ↑(c - i) + ↑(K' - (c - i)) by omega,
      val_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD (x + ↑i) (y + ↑(c - i)) (z + ↑b) a (J - i)
        (K' - (c - i)) (by omega)]
    have := qFact_ne q hI a
    have := qFact_ne q hI b
    field_simp
  · have h0 : opPow (E2Op q X0 Y0 Z0 F1 F2) a (gtBasis (x + ↑i, y + ↑(c - i), z + ↑b))
        (x + ↑J, y + ↑K', z + ↑b) = 0 := by
      by_contra hne
      have := supp_aux q X0 Y0 Z0 F1 F2 _ _ _ a _ hne
      simp only at this
      apply hc; omega
    rw [h0]; ring

end Fin

theorem opPow_one' {K : Type*} [Field K] (T : GTVec K → GTVec K) (v : GTVec K) :
    opPow T 1 v = T v := rfl

theorem opPow_two' {K : Type*} [Field K] (T : GTVec K → GTVec K) (v : GTVec K) :
    opPow T 2 v = T (T v) := rfl

theorem E1Op_smul {K : Type*} [Field K] (s : K) (w : GTVec K) :
    E1Op (fun p => s * w p) = fun p => s * E1Op w p := rfl

theorem braid_op {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (v : GTVec K)
    (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (p : GTPat) :
    E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) p =
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) p := by
  obtain ⟨x, y, z⟩ := p
  have h1 := serre2 q X0 Y0 Z0 F1 F2 v hq hqq hX hY hZ hD x y (z - 1)
  have h2 := serre1 q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v) hq hqq hX hY hZ hD x y z
  have h2' : E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z - 1) -
      qInt q 2 * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z - 1) +
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) (x, y, z) = 0 := h2
  show E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) (x, y, z - 1) = _
  linear_combination h1 - h2'

theorem braid_aux {K : Type*} [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (v : GTVec K)
    (hq : q ≠ 0) (hqq : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (hD : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (p : GTPat) :
    lusztigB1 q X0 Y0 Z0 F1 F2 1 2 1 v p = lusztigB2 q X0 Y0 Z0 F1 F2 1 2 1 v p := by
  simp only [lusztigB1, lusztigB2, E1Div_eq, E2Div_eq, opPow_one', opPow_two', E1Op_smul,
    E2Op_smul q X0 Y0 Z0 F1 F2]
  rw [braid_op q X0 Y0 Z0 F1 F2 v hq hqq hX hY hZ hD p]

theorem all_aux : type_of% @main := by
  intro K _ q X0 Y0 Z0 F1 F2 hq hqq hX hY hZ hI hD
  refine ⟨⟨qBr_inv q, qInt_inv q, qFact_inv q, fun n k => ?_,
    fun w j k hw => qid q w j k hq hw⟩, fun v p => ?_,
    fun x y z b j k h => e2div_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z b j k h,
    ⟨fun x y z a b c j k h => b1_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z a b c j k h,
     fun x y z a b c J K' h => b2_aux q X0 Y0 Z0 F1 F2 hq hqq hX hY hI hD x y z a b c J K' h⟩,
    fun v p => braid_aux q X0 Y0 Z0 F1 F2 v hq hqq hX hY hZ hD p⟩
  · unfold qBinom; rw [qFact_inv, qFact_inv, qFact_inv]
  · obtain ⟨x, y, z⟩ := p
    exact ⟨serre1 q X0 Y0 Z0 F1 F2 v hq hqq hX hY hZ hD x y z,
      serre2 q X0 Y0 Z0 F1 F2 v hq hqq hX hY hZ hD x y z⟩

end OMA.S_mo_86545

theorem OMA.solution : type_of% @OMA.S_mo_86545.main := OMA.S_mo_86545.all_aux

import OMAStatements.S_oeis_a243585_c2
import Mathlib

-- Part (i) is the proof now on upstream main (proofs/oeis-a243585.lean), moved into a namespace
-- of its own. The former edition and its first solution are by @agchua (PRs #24040, #24275).


open OMA.S_oeis_a243585_c2

namespace A243585c2

def u (m k : ℕ) : ℚ := (Nat.centralBinom k : ℚ) * ((2 * m + 4).choose (m + 2 - k) : ℚ)

def S (x y : ℚ) : ℚ := y * (18 * x ^ 3 + 82 * x ^ 2 + 122 * x + 60) + y ^ 2 * (-9 * x ^ 3 + 62 * x + 62)
  + y ^ 3 * (-24 * x ^ 2 - 50 * x - 24) + y ^ 4 * (-15 * x - 20)

def P0 (x : ℚ) : ℚ := 2 * (x + 2) * (2 * x + 3) * (3 * x + 1)

def P1 (x : ℚ) : ℚ := -123 * (x + 2) ^ 3 + 328 * (x + 2) ^ 2 - 249 * (x + 2) + 60

def P2 (x : ℚ) : ℚ := 50 * (x + 1) * (2 * x + 1) * (3 * x + 4)

def F (x : ℚ) : ℚ := (2 * x + 4) * (2 * x + 3) * (2 * x + 2) * (2 * x + 1)

def G (x : ℚ) : ℚ := 2 * (x + 2) * (2 * x + 3)

def H (x : ℚ) : ℚ := (2 * x + 2) * (2 * x + 1)

theorem L (N j : ℕ) : N.choose j * (N + 1) * (N + 2) = (N + 2).choose (j + 1) * (j + 1) * (N + 1 - j) := by
  have e1 : (N + 2) * (N + 1).choose j = (N + 2).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (N + 1) j
  have e2 : N.choose j * (N + 1) = (N + 1).choose j * (N + 1 - j) := Nat.choose_mul_succ_eq N j
  calc N.choose j * (N + 1) * (N + 2) = (N + 1).choose j * (N + 1 - j) * (N + 2) := by rw [e2]
    _ = (N + 2) * (N + 1).choose j * (N + 1 - j) := by ring
    _ = (N + 2).choose (j + 1) * (j + 1) * (N + 1 - j) := by rw [e1]

theorem iv (m k : ℕ) (hk : k ≤ m) :
    u m (k + 1) * (((k : ℚ) + 1) * ((m : ℚ) + 3 + k)) =
      u m k * (2 * (2 * (k : ℚ) + 1) * ((m : ℚ) + 2 - k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  unfold u
  rw [show k + j + 2 - (k + 1) = j + 1 by omega, show k + j + 2 - k = j + 2 by omega]
  have hc : ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hb0 : (2 * (k + j) + 4).choose (j + 1 + 1) * (j + 1 + 1) =
      (2 * (k + j) + 4).choose (j + 1) * (2 * (k + j) + 4 - (j + 1)) := Nat.choose_succ_right_eq _ _
  rw [show j + 1 + 1 = j + 2 by ring, show 2 * (k + j) + 4 - (j + 1) = 2 * k + j + 3 by omega] at hb0
  have hb : (((2 * (k + j) + 4).choose (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) =
      (((2 * (k + j) + 4).choose (j + 1) : ℕ) : ℚ) * (2 * (k : ℚ) + j + 3) := by
    exact_mod_cast hb0
  push_cast
  linear_combination (((2 * (k + j) + 4).choose (j + 1) : ℕ) : ℚ) * (2 * (k : ℚ) + j + 3) * hc
    - 2 * (2 * (k : ℚ) + 1) * ((k.centralBinom : ℕ) : ℚ) * hb

theorem t1 (m k : ℕ) (hk : k ≤ m) :
    (((2 * k).choose k : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1 - k) : ℕ) : ℚ) *
        ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  unfold u
  rw [show k + j + 1 - k = j + 1 by omega, show k + j + 2 - k = j + 2 by omega,
    Nat.centralBinom_eq_two_mul_choose]
  have h0 := L (2 * (k + j + 1)) (j + 1)
  rw [show 2 * (k + j + 1) + 2 = 2 * (k + j) + 4 by ring, show j + 1 + 1 = j + 2 by ring,
    show 2 * (k + j + 1) + 1 - (j + 1) = 2 * k + j + 2 by omega] at h0
  have h1 : (((2 * (k + j + 1)).choose (j + 1) : ℕ) : ℚ) * (2 * ((k : ℚ) + j + 1) + 1) *
      (2 * ((k : ℚ) + j) + 4) =
      (((2 * (k + j) + 4).choose (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) * (2 * (k : ℚ) + j + 2) := by
    exact_mod_cast h0
  push_cast
  linear_combination (((2 * k).choose k : ℕ) : ℚ) * h1

theorem t0 (m k : ℕ) (hk : k ≤ m) :
    (((2 * k).choose k : ℕ) : ℚ) * (((2 * m).choose (m - k) : ℕ) : ℚ) * F m =
      u m k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 + k) * ((m : ℚ) + 2 + k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  unfold u F
  rw [show k + j - k = j by omega, show k + j + 2 - k = j + 2 by omega,
    Nat.centralBinom_eq_two_mul_choose]
  have h0 := L (2 * (k + j)) j
  rw [show 2 * (k + j) + 1 - j = 2 * k + j + 1 by omega] at h0
  have h0' := L (2 * (k + j) + 2) (j + 1)
  rw [show 2 * (k + j) + 2 + 2 = 2 * (k + j) + 4 by ring, show j + 1 + 1 = j + 2 by ring,
    show 2 * (k + j) + 2 + 1 - (j + 1) = 2 * k + j + 2 by omega] at h0'
  have h1 : (((2 * (k + j)).choose j : ℕ) : ℚ) * (2 * ((k : ℚ) + j) + 1) * (2 * ((k : ℚ) + j) + 2) =
      (((2 * (k + j) + 2).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) * (2 * (k : ℚ) + j + 1) := by
    exact_mod_cast h0
  have h2 : (((2 * (k + j) + 2).choose (j + 1) : ℕ) : ℚ) * (2 * ((k : ℚ) + j) + 2 + 1) *
      (2 * ((k : ℚ) + j) + 4) =
      (((2 * (k + j) + 4).choose (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) * (2 * (k : ℚ) + j + 2) := by
    exact_mod_cast h0'
  push_cast
  linear_combination
    (((2 * k).choose k : ℕ) : ℚ) * (2 * ((k : ℚ) + j) + 3) * (2 * ((k : ℚ) + j) + 4) * h1
      + (((2 * k).choose k : ℕ) : ℚ) * ((j : ℚ) + 1) * (2 * (k : ℚ) + j + 1) * h2

theorem s2 (m : ℕ) : (a (m + 2) : ℚ) = ∑ k ∈ Finset.range (m + 3), u m k := by
  simp only [a, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold u
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 2) = 2 * m + 4 by ring]

theorem s1 (m : ℕ) :
    (a (m + 1) : ℚ) * ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      ∑ k ∈ Finset.range (m + 1), u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k))
        + u m (m + 1) * (2 * (m : ℚ) + 3) := by
  simp only [a, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_range_succ _ (m + 1)]
  have hs : ∑ k ∈ Finset.range (m + 1), (((2 * k).choose k : ℕ) : ℚ) *
        (((2 * (m + 1)).choose (m + 1 - k) : ℕ) : ℚ) * ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      ∑ k ∈ Finset.range (m + 1), u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k)) :=
    Finset.sum_congr rfl (fun k hk => t1 m k (by have := Finset.mem_range.mp hk; omega))
  rw [← Finset.sum_mul] at hs
  have hb : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) *
        (((2 * (m + 1)).choose (m + 1 - (m + 1)) : ℕ) : ℚ) * ((2 * (m : ℚ) + 4) * (2 * m + 3)) =
      u m (m + 1) * (2 * (m : ℚ) + 3) := by
    unfold u
    rw [Nat.sub_self, Nat.choose_zero_right, show m + 2 - (m + 1) = 1 by omega, Nat.choose_one_right,
      Nat.centralBinom_eq_two_mul_choose]
    push_cast
    ring
  linear_combination hs + hb

theorem s0 (m : ℕ) :
    (a m : ℚ) * F m =
      ∑ k ∈ Finset.range (m + 1),
        u m k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 + k) * ((m : ℚ) + 2 + k)) := by
  simp only [a, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k hk => t0 m k (by have := Finset.mem_range.mp hk; omega))

theorem tele (m k : ℕ) (hk : k ≤ m) :
    G m * F m * P0 m * u m k + G m * H m * P1 m * (u m k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 2 + k)))
      + G m * P2 m * (u m k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 + k) * ((m : ℚ) + 2 + k)))
      = F m * (u m (k + 1) * S m ((k + 1 : ℕ) : ℚ) - u m k * S m k) := by
  have hiv := iv m k hk
  apply mul_left_cancel₀ (show ((k : ℚ) + 1) * ((m : ℚ) + 3 + k) ≠ 0 by positivity)
  linear_combination (norm := skip) (-(F m * S m ((k : ℚ) + 1))) * hiv
  push_cast
  unfold S P0 P1 P2 F G H
  ring

theorem tl (m n : ℕ) :
    ∑ k ∈ Finset.range n,
        (u m (k + 1) * S m ((k + 1 : ℕ) : ℚ) - u m k * S m k) =
      u m n * S m n - u m 0 * S m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem hU (m : ℕ) : u m (m + 1) = (Nat.centralBinom (m + 1) : ℚ) * ((2 * m + 4 : ℕ) : ℚ) := by
  unfold u
  rw [show m + 2 - (m + 1) = 1 by omega, Nat.choose_one_right]

theorem hUV (m : ℕ) :
    u m (m + 2) * ((m + 2 : ℕ) : ℚ) =
      2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) := by
  unfold u
  rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h : (m + 2).centralBinom * (m + 2) = 2 * (2 * (m + 1) + 1) * (m + 1).centralBinom := by
    rw [mul_comm ((m + 2).centralBinom) (m + 2)]
    exact Nat.succ_mul_centralBinom_succ (m + 1)
  exact_mod_cast h

theorem core (m : ℕ) : P0 m * (a (m + 2) : ℚ) + P1 m * (a (m + 1) : ℚ) + P2 m * (a m : ℚ) = 0 := by
  have h2 := s2 m
  rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)] at h2
  have h1 := s1 m
  have h0 := s0 m
  have htel := Finset.sum_congr (s₁ := Finset.range (m + 1)) rfl
    (fun k hk => tele m k (by have := Finset.mem_range.mp hk; omega))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, tl] at htel
  have hU' := hU m
  have hUV' := hUV m
  push_cast at hU' hUV'
  have hmain : ((m : ℚ) + 2) * G m * F m * (P0 m * (a (m + 2) : ℚ) + P1 m * (a (m + 1) : ℚ) + P2 m * (a m : ℚ)) = 0 := by
    linear_combination (norm := skip)
      ((m : ℚ) + 2) * G m * F m * P0 m * h2 + ((m : ℚ) + 2) * G m * H m * P1 m * h1
      + ((m : ℚ) + 2) * G m * P2 m * h0 + ((m : ℚ) + 2) * htel
      + ((m : ℚ) + 2) * (F m * S m ((m + 1 : ℕ) : ℚ) + G m * F m * P0 m + G m * H m * P1 m * (2 * m + 3)) * hU'
      + G m * F m * P0 m * hUV'
    push_cast
    unfold S P0 P1 P2 F G H
    ring
  have hne : ((m : ℚ) + 2) * G m * F m ≠ 0 := by unfold F G; positivity
  exact (mul_eq_zero.mp hmain).resolve_left hne

theorem part1 : ∀ n : ℕ, 2 ≤ n →
    2 * (n : ℤ) * (2 * n - 1) * (3 * n - 5) * a n
      + (-123 * (n : ℤ) ^ 3 + 328 * n ^ 2 - 249 * n + 60) * a (n - 1)
      + 50 * ((n : ℤ) - 1) * (2 * n - 3) * (3 * n - 2) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have hc := core m
  unfold P0 P1 P2 at hc
  have key : ∀ z : ℤ, (z : ℚ) = 0 → z = 0 := fun z hz => by exact_mod_cast hz
  apply key
  push_cast
  linear_combination hc

end A243585c2

namespace A243585new

open PowerSeries OMA.S_oeis_a243585_c2

noncomputable def K : PowerSeries ℚ := catGF

theorem K_eq : K = 1 + X * K ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hK : PowerSeries.map (Nat.castRingHom ℚ) catalanSeries = K := by
    ext n; simp [K, catGF, catalanSeries]
  simp only [map_add, map_mul, map_pow, map_X, map_one, hK] at h
  conv_lhs => rw [← h]
  ring

noncomputable def s : PowerSeries ℚ := 1 - 2 * X * K

theorem s_sq : s ^ 2 = 1 - 4 * X := by
  unfold s
  linear_combination (-4 * X : PowerSeries ℚ) * K_eq

theorem s_const : constantCoeff s = 1 := by
  simp [s]

theorem part2 (r : PowerSeries ℚ) (hr : r ^ 2 = 1 - 4 * X) (h0 : constantCoeff r = 1) :
    2 * X * catGF = 1 - r := by
  have h1 : (r - s) * (r + s) = 0 := by
    have := s_sq
    linear_combination hr - this
  have h2 : r + s ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_add, h0, s_const] at this
    norm_num at this
  have h3 : r = s := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2)
  rw [h3]; unfold s K; ring

noncomputable def Z : PowerSeries ℚ := mk fun n => (n.centralBinom : ℚ)

theorem Z_eq : derivative ℚ (X * K) = Z := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  simp only [Z, coeff_mk, K, catGF]
  rw [← succ_mul_catalan_eq_centralBinom]
  push_cast; ring

theorem deriv_const (c : ℚ) : derivative ℚ (C c) = 0 := derivative_C

theorem d_ofNat (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  rw [← map_ofNat (C (R := ℚ)) n]; exact derivative_C

theorem ofNat_ne (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  exact absurd this (by norm_num)

theorem sZ : s * Z = 1 := by
  have h := congrArg (derivative ℚ) s_sq
  have e1 : derivative ℚ (s ^ 2) = 2 * s * derivative ℚ s := by
    rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
  have e2 : derivative ℚ s = -2 * Z := by
    have : s = 1 - 2 * (X * K) := by unfold s; ring
    rw [this, map_sub, Derivation.leibniz, derivative_one, d_ofNat, Z_eq]
    simp only [smul_eq_mul]; ring
  have e3 : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
    rw [map_sub, Derivation.leibniz, derivative_one, d_ofNat, derivative_X]
    simp only [smul_eq_mul]; ring
  rw [e1, e2, e3] at h
  have h4 : (4 : PowerSeries ℚ) * (s * Z) = 4 * 1 := by linear_combination -h
  exact mul_left_cancel₀ (ofNat_ne 4) h4

theorem dK : derivative ℚ K = K ^ 2 * Z := by
  have h := congrArg (derivative ℚ) K_eq
  have e : derivative ℚ (1 + X * K ^ 2 : PowerSeries ℚ) = K ^ 2 + 2 * X * K * derivative ℚ K := by
    rw [map_add, derivative_one, Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  rw [e] at h
  have h2 : derivative ℚ K * s = K ^ 2 := by unfold s; linear_combination h
  calc derivative ℚ K = derivative ℚ K * (s * Z) := by rw [sZ, mul_one]
    _ = K ^ 2 * Z := by rw [← mul_assoc, h2]

noncomputable def B : PowerSeries ℚ := K - 1

theorem B_const : constantCoeff B = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [B, K, catGF]

theorem hB : HasSubst B := HasSubst.of_constantCoeff_zero' B_const

theorem B_eq : B = X * K ^ 2 := by
  unfold B; linear_combination K_eq

theorem XdB : X * derivative ℚ B = B * Z := by
  have : derivative ℚ B = derivative ℚ K := by simp [B]
  rw [this, dK, B_eq]; ring

theorem subst_one' : (1 : PowerSeries ℚ).subst B = 1 := by
  rw [← map_one (C (R := ℚ)), subst_C]; rfl

theorem comp_eq : comp = B.subst B := by
  unfold comp
  have : catGF = B + 1 := by simp [B, K]
  rw [show catGF - 1 = B by simp [B, K]]
  conv_lhs => rw [this]
  rw [subst_add hB, subst_one']
  ring

theorem X_dcomp : X * derivative ℚ comp = comp * (Z * Z.subst B) := by
  rw [comp_eq, derivative_subst hB]
  have h1 : B * (derivative ℚ B).subst B = B.subst B * Z.subst B := by
    calc B * (derivative ℚ B).subst B = (X : PowerSeries ℚ).subst B * (derivative ℚ B).subst B := by
          rw [subst_X hB]
      _ = (X * derivative ℚ B).subst B := by rw [subst_mul hB]
      _ = (B * Z).subst B := by rw [XdB]
      _ = B.subst B * Z.subst B := by rw [subst_mul hB]
  calc X * ((derivative ℚ B).subst B * derivative ℚ B)
        = (X * derivative ℚ B) * (derivative ℚ B).subst B := by ring
    _ = Z * (B * (derivative ℚ B).subst B) := by rw [XdB]; ring
    _ = B.subst B * (Z * Z.subst B) := by rw [h1]; ring

noncomputable def y : PowerSeries ℚ := K ^ 2 * (K.subst B) ^ 2

theorem comp_Xy : comp = X * y := by
  have e : (B : PowerSeries ℚ).subst B = (X * K ^ 2 : PowerSeries ℚ).subst B :=
    congrArg (fun f => PowerSeries.subst B f) B_eq
  rw [comp_eq, e, subst_mul hB, subst_pow hB, subst_X hB]
  unfold y; rw [← mul_assoc, ← B_eq]

theorem KB_const : constantCoeff (K.subst B) = 1 := by
  have : K = B + 1 := by simp [B]
  have h : constantCoeff (B.subst B) = 0 := constantCoeff_subst_eq_zero B_const B B_const
  rw [this, subst_add hB, subst_one', map_add, map_one]
  rw [h, zero_add]

theorem K_const : constantCoeff K = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [K, catGF]

theorem y_const : constantCoeff y = 1 := by
  simp [y, K_const, KB_const]

theorem compDivX_eq : compDivX = y := by
  ext n
  simp only [compDivX, coeff_mk]
  rw [comp_Xy, coeff_succ_X_mul]

theorem part3 : X * compDivX = comp ∧ constantCoeff compDivX ≠ 0 ∧
    comp * gf = X * derivative ℚ comp := by
  refine ⟨by rw [compDivX_eq, comp_Xy], by rw [compDivX_eq, y_const]; norm_num, ?_⟩
  have hy : constantCoeff y ≠ 0 := by rw [y_const]; norm_num
  have := PowerSeries.mul_inv_cancel y hy
  unfold gf
  rw [compDivX_eq]
  calc comp * (derivative ℚ comp * y⁻¹) = X * y * (derivative ℚ comp * y⁻¹) := by rw [← comp_Xy]
    _ = X * derivative ℚ comp * (y * y⁻¹) := by ring
    _ = X * derivative ℚ comp := by rw [this, mul_one]

theorem comp_ne : comp ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  rw [comp_Xy, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, y_const, map_zero] at this
  exact one_ne_zero this

theorem gf_eq : gf = Z * Z.subst B := by
  have h1 := part3.2.2
  rw [X_dcomp] at h1
  exact mul_left_cancel₀ comp_ne h1

theorem choose_two (m : ℕ) : ((2 * (m + 1)).choose (m + 1) : ℚ) = 2 * ((2 * m + 1).choose m : ℚ) := by
  have h1 : (2 * (m + 1)).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
    exact Nat.choose_succ_succ' _ _
  rw [h1, Nat.choose_symm_half]
  push_cast; ring

theorem E_coeff : ∀ j : ℕ, (∀ m : ℕ, coeff m (K ^ j * Z) = ((2 * m + j).choose m : ℚ)) ∧
    (∀ m : ℕ, coeff m (K ^ (j + 1) * Z) = ((2 * m + (j + 1)).choose m : ℚ)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨fun m => ?_, fun m => ?_⟩
    · simp [Z, Nat.centralBinom]
    · have h : X * (2 * (K * Z)) = Z - 1 := by
        have := sZ
        unfold s at this
        linear_combination -this
      have h2 := congrArg (coeff (m + 1)) h
      rw [coeff_succ_X_mul, map_sub, coeff_one] at h2
      simp only [show m + 1 ≠ 0 by omega, if_false, sub_zero] at h2
      have h3 : coeff m (2 * (K * Z)) = 2 * coeff m (K * Z) := by
        rw [← map_ofNat (C (R := ℚ)) 2, coeff_C_mul]
      rw [h3] at h2
      have hz : coeff (m + 1) Z = ((2 * (m + 1)).choose (m + 1) : ℚ) := by simp [Z, Nat.centralBinom]
      rw [hz, choose_two] at h2
      rw [pow_one]
      have h4 : coeff m (K * Z) = ((2 * m + 1).choose m : ℚ) := by linarith
      rw [h4]
  | succ j ih =>
    refine ⟨ih.2, fun m => ?_⟩
    have h : X * (K ^ (j + 2) * Z) = K ^ (j + 1) * Z - K ^ j * Z := by
      have := B_eq
      unfold B at this
      linear_combination (-(K ^ j * Z)) * this
    have h2 := congrArg (coeff (m + 1)) h
    rw [coeff_succ_X_mul, map_sub, ih.2, ih.1] at h2
    rw [h2]
    have e : (2 * (m + 1) + (j + 1)).choose (m + 1) = (2 * m + (j + 1 + 1)).choose m + (2 * (m + 1) + j).choose (m + 1) := by
      rw [show 2 * (m + 1) + (j + 1) = (2 * (m + 1) + j) + 1 by ring, Nat.choose_succ_succ']
      rw [show 2 * (m + 1) + j = 2 * m + (j + 1 + 1) by ring]
    rw [e]; push_cast; ring

theorem coeff_term (n k : ℕ) :
    coeff n (Z * B ^ k) = if k ≤ n then ((2 * n).choose (n - k) : ℚ) else 0 := by
  rw [B_eq, mul_pow, ← pow_mul, show Z * (X ^ k * K ^ (2 * k)) = X ^ k * (K ^ (2 * k) * Z) by ring,
    coeff_X_pow_mul']
  split_ifs with h
  · rw [(E_coeff (2 * k)).1]
    congr 2; omega
  · rfl

theorem coeff_tail (n : ℕ) (w : PowerSeries ℚ) : coeff n (Z * (B ^ (n + 1) * w)) = 0 := by
  rw [B_eq, mul_pow, show Z * (X ^ (n + 1) * (K ^ 2) ^ (n + 1) * w) = X ^ (n + 1) * (Z * (K ^ 2) ^ (n + 1) * w) by ring,
    coeff_X_pow_mul']
  simp

theorem trunc_decomp (f : PowerSeries ℚ) (N : ℕ) :
    ∃ ρ : PowerSeries ℚ, f = (∑ k ∈ Finset.range N, coeff k f • (X : PowerSeries ℚ) ^ k) + X ^ N * ρ := by
  have : (X : PowerSeries ℚ) ^ N ∣ f - ∑ k ∈ Finset.range N, coeff k f • (X : PowerSeries ℚ) ^ k := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [map_sum, coeff_X_pow, hm]
  obtain ⟨ρ, hρ⟩ := this
  exact ⟨ρ, by rw [← hρ]; ring⟩

theorem coeff_main (n : ℕ) : coeff n (Z * Z.subst B) = (a n : ℚ) := by
  obtain ⟨ρ, hρ⟩ := trunc_decomp Z (n + 1)
  have hs : Z.subst B = ∑ k ∈ Finset.range (n + 1), coeff k Z • B ^ k + B ^ (n + 1) * ρ.subst B := by
    conv_lhs => rw [hρ]
    rw [← coe_substAlgHom hB]
    simp only [map_add, map_sum, map_smul, map_mul, map_pow, coe_substAlgHom, subst_X hB]
  rw [hs, mul_add, Finset.mul_sum, map_add, map_sum, coeff_tail, add_zero]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [mul_smul_comm, coeff_smul, coeff_term, if_pos (by omega), smul_eq_mul]
  simp [Z, Nat.centralBinom]

end A243585new

theorem OMA.solution : type_of% @OMA.S_oeis_a243585_c2.main := by
  have h4 : ∀ n : ℕ, b n = (a n : ℚ) := fun n => by
    rw [b, A243585new.gf_eq, A243585new.coeff_main]
  refine ⟨A243585c2.part1, A243585new.part2, A243585new.part3, h4, fun n hn => ?_⟩
  have h := A243585c2.part1 n hn
  rw [h4, h4, h4]
  have h' : ((2 * (n : ℤ) * (2 * n - 1) * (3 * n - 5) * a n
        + (-123 * (n : ℤ) ^ 3 + 328 * n ^ 2 - 249 * n + 60) * a (n - 1)
        + 50 * ((n : ℤ) - 1) * (2 * n - 3) * (3 * n - 2) * a (n - 2) : ℤ) : ℚ) = 0 := by
    rw [h]; simp
  push_cast at h'
  exact h'

import OMAStatements.S_oeis_a269400_c2
import Mathlib

namespace F3A269400
open OMA.S_oeis_a269400_c2

def S (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) := {t | ∃ w x y z : ℕ, t = (w, x, y, z) ∧ P n w x y z}

theorem a_eq (n : ℕ) : a n = (S n).ncard := rfl

theorem S_fin (n : ℕ) : (S n).Finite := by
  apply Set.Finite.subset (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet
  rintro t ⟨w, x, y, z, rfl, -, hs, -⟩
  have h1 := Nat.le_self_pow two_ne_zero w
  have h2 := Nat.le_self_pow two_ne_zero x
  have h3 := Nat.le_self_pow two_ne_zero y
  have h4 := Nat.le_self_pow two_ne_zero z
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

def dbl : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (w, x, y, z) => (2 * w, 2 * x, 2 * y, 2 * z)

theorem dbl_inj : Function.Injective dbl := by
  rintro ⟨w, x, y, z⟩ ⟨w', x', y', z'⟩ h
  simp only [dbl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : w = w' := by omega
  have e2 : x = x' := by omega
  have e3 : y = y' := by omega
  have e4 : z = z' := by omega
  rw [e1, e2, e3, e4]

theorem Q_dbl (w x y z : ℕ) :
    6 * (2 * w) ^ 2 * (2 * x) ^ 2 + 12 * (2 * x) ^ 2 * (2 * y) ^ 2 + 52 * (2 * y) ^ 2 * (2 * z) ^ 2 +
      27 * (2 * z) ^ 2 * (2 * w) ^ 2 =
    16 * (6 * w ^ 2 * x ^ 2 + 12 * x ^ 2 * y ^ 2 + 52 * y ^ 2 * z ^ 2 + 27 * z ^ 2 * w ^ 2) := by
  ring

theorem P_dbl {n w x y z : ℕ} (h : P n w x y z) : P (4 * n) (2 * w) (2 * x) (2 * y) (2 * z) := by
  obtain ⟨hz, hs, r, hr⟩ := h
  refine ⟨by omega, by rw [← hs]; ring, ⟨4 * r, ?_⟩⟩
  rw [Q_dbl, hr]
  ring

theorem isSq16 {v : ℕ} (h : IsSquare (16 * v)) : IsSquare v := by
  obtain ⟨r, hr⟩ := h
  have h4 : 4 ∣ r := by
    have : 4 ^ 2 ∣ r ^ 2 := ⟨v, by rw [sq r, ← hr]; norm_num⟩
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨s, rfl⟩ := h4
  refine ⟨s, ?_⟩
  have : 16 * v = 16 * (s * s) := by rw [hr]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

theorem key8 : ∀ a b c d : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
    a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 ∧ d.val % 2 = 0 := by
  decide

theorem all_even {n w x y z : ℕ} (hn : Even n) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 4 * n) :
    2 ∣ w ∧ 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  obtain ⟨m, rfl⟩ := hn
  have h0 : ((w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod 8) = 0 := by
    rw [h, ZMod.natCast_eq_zero_iff]
    exact ⟨m, by ring⟩
  push_cast at h0
  obtain ⟨h1, h2, h3, h4⟩ := key8 _ _ _ _ h0
  rw [ZMod.val_natCast] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem S_four (n : ℕ) (hn : Even n) : S (4 * n) = dbl '' S n := by
  ext t
  constructor
  · rintro ⟨w, x, y, z, rfl, hz, hs, hq⟩
    obtain ⟨⟨w', rfl⟩, ⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := all_even hn hs
    refine ⟨(w', x', y', z'), ⟨w', x', y', z', rfl, by omega, ?_, ?_⟩, rfl⟩
    · have : 4 * (w' ^ 2 + x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * n := by rw [← hs]; ring
      omega
    · rw [Q_dbl] at hq
      exact isSq16 hq
  · rintro ⟨s, ⟨w, x, y, z, rfl, hP⟩, rfl⟩
    exact ⟨_, _, _, _, rfl, P_dbl hP⟩

theorem le_four (n : ℕ) : a n ≤ a (4 * n) := by
  rw [a_eq, a_eq, ← Set.ncard_image_of_injective _ dbl_inj]
  apply Set.ncard_le_ncard _ (S_fin _)
  rintro _ ⟨s, ⟨w, x, y, z, rfl, hP⟩, rfl⟩
  exact ⟨_, _, _, _, rfl, P_dbl hP⟩

theorem eq_four (n : ℕ) (hn : Even n) : a (4 * n) = a n := by
  rw [a_eq, a_eq, S_four n hn, Set.ncard_image_of_injective _ dbl_inj]

def isSqB (v : ℕ) : Bool := Nat.sqrt v * Nat.sqrt v == v

def good (n w x y : ℕ) : Bool :=
  decide (w ^ 2 + x ^ 2 + y ^ 2 < n) &&
    (Nat.sqrt (n - (w ^ 2 + x ^ 2 + y ^ 2)) * Nat.sqrt (n - (w ^ 2 + x ^ 2 + y ^ 2)) ==
      n - (w ^ 2 + x ^ 2 + y ^ 2)) &&
    isSqB (6 * w ^ 2 * x ^ 2 + 12 * x ^ 2 * y ^ 2 +
      52 * y ^ 2 * (Nat.sqrt (n - (w ^ 2 + x ^ 2 + y ^ 2))) ^ 2 +
      27 * (Nat.sqrt (n - (w ^ 2 + x ^ 2 + y ^ 2))) ^ 2 * w ^ 2)

def cntL (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (Nat.sqrt n + 1)).flatMap fun w => (List.range (Nat.sqrt n + 1)).flatMap fun x =>
    (List.range (Nat.sqrt n + 1)).filterMap fun y =>
      if good n w x y then some (w, x, y, Nat.sqrt (n - (w ^ 2 + x ^ 2 + y ^ 2))) else none

theorem mem_cntL {n w x y z : ℕ} (h : P n w x y z) : (w, x, y, z) ∈ cntL n := by
  obtain ⟨hz, hs, r, hr⟩ := h
  have hw : w < Nat.sqrt n + 1 := Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by rw [← hs]; omega))
  have hx : x < Nat.sqrt n + 1 := Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by rw [← hs]; omega))
  have hy : y < Nat.sqrt n + 1 := Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by rw [← hs]; omega))
  have hz2 : 0 < z ^ 2 := by positivity
  have hrem : n - (w ^ 2 + x ^ 2 + y ^ 2) = z ^ 2 := by omega
  have hzq : Nat.sqrt (n - (w ^ 2 + x ^ 2 + y ^ 2)) = z := by rw [hrem, Nat.sqrt_eq']
  simp only [cntL, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  refine ⟨w, hw, x, hx, y, hy, ?_⟩
  have hg : good n w x y = true := by
    simp only [good, isSqB, hrem, Nat.sqrt_eq', hr, Nat.sqrt_eq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    exact ⟨⟨by omega, by ring⟩, trivial⟩
  rw [if_pos hg, hzq]

theorem a_one {n : ℕ} (t0 : ℕ × ℕ × ℕ × ℕ) (hl : cntL n = [t0]) (ht : t0 ∈ S n) : a n = 1 := by
  rw [a_eq, Set.ncard_eq_one]
  refine ⟨t0, Set.eq_singleton_iff_unique_mem.mpr ⟨ht, ?_⟩⟩
  rintro t ⟨w, x, y, z, rfl, hP⟩
  have := mem_cntL hP
  rw [hl, List.mem_singleton] at this
  exact this

theorem c1 : cntL 1 = [(0, 0, 0, 1)] := by decide +kernel
theorem c2 : cntL 2 = [(0, 1, 0, 1)] := by decide +kernel
theorem c4 : cntL 4 = [(0, 0, 0, 2)] := by decide +kernel
theorem c78 : cntL 78 = [(2, 7, 4, 3)] := by decide +kernel
theorem c231 : cntL 231 = [(5, 11, 2, 9)] := by decide +kernel

theorem a1 : a 1 = 1 := a_one _ c1 ⟨0, 0, 0, 1, rfl, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
theorem a2 : a 2 = 1 := a_one _ c2 ⟨0, 1, 0, 1, rfl, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
theorem a4 : a 4 = 1 := a_one _ c4 ⟨0, 0, 0, 2, rfl, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
theorem a78 : a 78 = 1 :=
  a_one _ c78 ⟨2, 7, 4, 3, rfl, by norm_num, by norm_num, ⟨138, by norm_num⟩⟩
theorem a231 : a 231 = 1 :=
  a_one _ c231 ⟨5, 11, 2, 9, rfl, by norm_num, by norm_num, ⟨309, by norm_num⟩⟩

theorem pow_two_fam (k : ℕ) : a (2 ^ k) = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simpa using a1
    | 1, _ => simpa using a2
    | 2, _ => simpa using a4
    | j + 3, ih =>
      have e : 2 ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
      rw [e, eq_four _ ⟨2 ^ j, by ring⟩]
      exact ih (j + 1) (by omega)

theorem fam39 (k : ℕ) : a (2 ^ (2 * k + 1) * 39) = 1 := by
  induction k with
  | zero => simpa using a78
  | succ j ih =>
    have e : 2 ^ (2 * (j + 1) + 1) * 39 = 4 * (2 ^ (2 * j + 1) * 39) := by ring
    rw [e, eq_four _ ⟨2 ^ (2 * j) * 39, by ring⟩, ih]

end F3A269400

theorem OMA.solution : type_of% @OMA.S_oeis_a269400_c2.main :=
  ⟨F3A269400.le_four, F3A269400.eq_four, F3A269400.pow_two_fam, F3A269400.fam39, F3A269400.a231⟩

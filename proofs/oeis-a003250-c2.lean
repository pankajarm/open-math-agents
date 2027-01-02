import OMAStatements.S_oeis_a003250_c2
import Mathlib

/-!
# Completing edition of A003250

Part (i) is the former edition's statement; its proof below is the one on upstream main
(proofs/oeis-a003250.lean, shortened by @Ixionnyu in PR 402580), copied with the namespace
renamed as the lemma `par`. Parts (ii) to (iv) are new: with theta the fractional part of k*phi,
property P of k says exactly that theta*(3-phi) >= 1; the Fibonacci numbers k = F(2j), j >= 2,
have theta = 1 - psi^(2j) and give infinitely many such k. The ceiling formula holds for every
value of B, and 5k - 1 - C(k) = 3k - floor(k*phi) - 1 is the value found in the proof of (i).
-/

open OMA.S_oeis_a003250_c2 Real goldenRatio

namespace OMA.A003250c2

lemma hB (j : ℕ) : (B j : ℤ) = j + ⌊j * φ⌋ := by
  have q := goldenRatio_sq
  rw [B,Int.natCast_floor_eq_floor (by positivity),← Int.floor_natCast_add]
  congr 1;linear_combination j * q

lemma hC (j : ℕ) : (C j : ℤ) = 2 * j + ⌊j * φ⌋ := by
  rw [C,Int.natCast_floor_eq_floor (by positivity),← Int.floor_intCast_add (2 * j)]
  congr 1;push_cast [goldenRatio];ring

theorem par : ∀ n : ℕ, 1 ≤ n →
    (∃! m : ℕ, B m = C (s n)) ∧ (a n : ℤ) = ⌊(3 - Real.goldenRatio) * (s n : ℝ)⌋ := by
  have q := goldenRatio_sq
  have := one_lt_goldenRatio
  have := goldenRatio_lt_two
  have hB (j : ℕ) : (B j : ℤ) = j + ⌊j * φ⌋ := by
    rw [B,Int.natCast_floor_eq_floor (by positivity),← Int.floor_natCast_add]
    congr 1;linear_combination j * q
  have hC (j : ℕ) : (C j : ℤ) = 2 * j + ⌊j * φ⌋ := by
    rw [C,Int.natCast_floor_eq_floor (by positivity),← Int.floor_intCast_add (2 * j)]
    congr 1;push_cast [goldenRatio];ring
  have i : B.Injective := StrictMono.injective fun x y h => by
    have := hB x;have := hB y
    have := Int.floor_le_floor (a := x * φ) (b := y * φ) (by gcongr);omega
  intro n _
  have K m (h : B m = C (s n)) : (∃! m,B m = C (s n)) ∧ (a n : ℤ) = m :=
    ⟨⟨m,h,fun x e => i (e.trans h.symm)⟩,
      congrArg Nat.cast (i ((Nat.sInf_mem (s := {m | B m = C (s n)}) ⟨m,h⟩).trans h.symm))⟩
  by_cases hP : s n = 0
  · simpa [hP] using K 0 (by simp [B,C,hP])
  set k := s n
  obtain ⟨-,hk⟩ : P k := Nat.nth_mem_of_ne_zero hP
  have u := Int.floor_le (k * φ)
  have := Int.lt_floor_add_one (k * φ)
  set F := ⌊k * φ⌋
  have e : (C k : ℝ) = 2 * k + F := by exact_mod_cast hC k
  have : k * φ ^ 2 = k * φ + k := by rw [q];ring
  have : F * φ ^ 2 = F * φ + F := by rw [q];ring
  have f : ⌊(B k : ℝ) * φ⌋ = 2 * F + k := by
    rw [show (B k : ℝ) = k + F by exact_mod_cast hB k,Int.floor_eq_iff];push_cast
    constructor <;> nlinarith
  have b := Int.floor_le ((C k : ℝ) * φ)
  have := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast [hC,hB (C k),f,hB] at this
  have h : (3 * F + k + 1 : ℝ) ≤ (2 * k + F) * φ := by
    rw [← e];exact_mod_cast (by omega : ⌊(C k : ℝ) * φ⌋ = 3 * F + k + 1) ▸ b
  have hm : ⌊(3 - φ) * k⌋ = 3 * k - F - 1 := by
    rw [Int.floor_eq_iff];push_cast
    constructor <;> nlinarith
  obtain ⟨m,g⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (by nlinarith : (0:ℝ) ≤ (3 - φ) * k))
  rw [g] at hm ⊢
  refine K m ?_
  have : ⌊(m : ℝ) * φ⌋ = 2 * F - k + 1 := by
    rw [show (m : ℝ) = 3 * k - F - 1 by exact_mod_cast hm,Int.floor_eq_iff];push_cast
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ φ + 1)]
  have := hB m;have := hC k;omega

/-- For k with property P, floor((3 - phi) k) = 3k - floor(k phi) - 1 (from the proof of (i)). -/
lemma key (k : ℕ) (hk : C (B k) + 1 = B (C k)) : ⌊(3 - φ) * k⌋ = 3 * k - ⌊k * φ⌋ - 1 := by
  have q := goldenRatio_sq
  have := one_lt_goldenRatio
  have := goldenRatio_lt_two
  have u := Int.floor_le (k * φ)
  have := Int.lt_floor_add_one (k * φ)
  set F := ⌊k * φ⌋
  have e : (C k : ℝ) = 2 * k + F := by exact_mod_cast hC k
  have : k * φ ^ 2 = k * φ + k := by rw [q];ring
  have : F * φ ^ 2 = F * φ + F := by rw [q];ring
  have f : ⌊(B k : ℝ) * φ⌋ = 2 * F + k := by
    rw [show (B k : ℝ) = k + F by exact_mod_cast hB k,Int.floor_eq_iff];push_cast
    constructor <;> nlinarith
  have b := Int.floor_le ((C k : ℝ) * φ)
  have := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast [hC,hB (C k),f,hB] at this
  have h : (3 * F + k + 1 : ℝ) ≤ (2 * k + F) * φ := by
    rw [← e];exact_mod_cast (by omega : ⌊(C k : ℝ) * φ⌋ = 3 * F + k + 1) ▸ b
  rw [Int.floor_eq_iff];push_cast
  constructor <;> nlinarith

/-- The ceiling of B(m)/phi^2 is m. -/
lemma ceilB (m : ℕ) : ⌈(1 / φ ^ 2) * (B m : ℝ)⌉ = (m : ℤ) := by
  have q := goldenRatio_sq
  have := one_lt_goldenRatio
  have h0 : (0 : ℝ) ≤ m * φ ^ 2 := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (m * φ ^ 2)
  have hp : (0 : ℝ) < φ ^ 2 := by positivity
  rw [Int.ceil_eq_iff, B]
  constructor
  · rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hp]; push_cast; nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]; push_cast; nlinarith

/-- Fibonacci numbers of even index at least 4 have property P. -/
lemma fibP (j : ℕ) : P (Nat.fib (2 * j + 4)) := by
  set n := 2 * j + 4
  set k := Nat.fib n
  have hk0 : 0 < k := Nat.fib_pos.2 (by omega)
  refine ⟨hk0, ?_⟩
  have q := goldenRatio_sq
  have qc := goldenConj_sq
  have := one_lt_goldenRatio
  have := goldenRatio_lt_two
  have e1 := fib_succ_sub_goldenRatio_mul_fib n
  have s5 : (2.2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hps : ψ = (1 - √5) / 2 := rfl
  have hphi : φ = (1 + √5) / 2 := rfl
  set t := ψ ^ n with ht
  have ht' : t = (ψ ^ 2) ^ (j + 2) := by rw [← pow_mul]; show ψ ^ (2 * j + 4) = _; ring_nf
  have hq0 : 0 < ψ ^ 2 := by nlinarith [goldenConj_neg]
  have hq1 : ψ ^ 2 < 1 := by rw [qc]; linarith [goldenConj_neg]
  have t0 : 0 < t := by rw [ht']; positivity
  have t1 : t ≤ (ψ ^ 2) ^ 2 := by
    rw [ht']; exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have t2 : t ≤ 3 * ψ + 2 := by nlinarith
  have hF : ⌊(k : ℝ) * φ⌋ = (Nat.fib (n + 1) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> nlinarith
  set F := ⌊(k : ℝ) * φ⌋
  have hFr : (F : ℝ) = Nat.fib (n + 1) - 1 := by rw [hF]; push_cast; ring
  have hkφ : (k : ℝ) * φ = F + (1 - t) := by rw [hFr]; linarith
  have f : ⌊((k : ℝ) + F) * φ⌋ = 2 * F + k := by
    rw [Int.floor_eq_iff]; push_cast
    constructor <;> nlinarith
  have g : ⌊(2 * (k : ℝ) + F) * φ⌋ = 3 * F + k + 1 := by
    rw [Int.floor_eq_iff]; push_cast
    constructor <;> nlinarith
  have hb : (B k : ℤ) = k + F := hB k
  have hc : (C k : ℤ) = 2 * k + F := hC k
  have hcb : (C (B k) : ℤ) = 2 * (B k) + ⌊(B k : ℝ) * φ⌋ := hC (B k)
  have hbc : (B (C k) : ℤ) = (C k) + ⌊(C k : ℝ) * φ⌋ := hB (C k)
  have e3 : ((B k : ℕ) : ℝ) = k + F := by exact_mod_cast hb
  have e4 : ((C k : ℕ) : ℝ) = 2 * k + F := by exact_mod_cast hc
  rw [e3, f] at hcb
  rw [e4, g] at hbc
  omega

lemma infP : {k : ℕ | P k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨Nat.fib (2 * N + 4), fibP N, ?_⟩
  have h1 := Nat.le_fib_add_one (2 * N + 4)
  omega

end OMA.A003250c2

open OMA.A003250c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a003250_c2.main := by
  refine ⟨par, infP, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, hm, -⟩ := (par n hn).1
    have : B (a n) = C (s n) := Nat.sInf_mem (s := {m | B m = C (s n)}) ⟨m, hm⟩
    rw [← this, ceilB]
  · intro n hn
    have hP : P (s n) := Nat.nth_mem_of_infinite infP _
    rw [(par n hn).2, key _ hP.2, hC]
    ring

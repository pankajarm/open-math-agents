import OMAStatements.S_oeis_a195538_c2
import Mathlib

/-! Proof of the completing edition of A195538. Part (i) is the proof on upstream main by
@unserus (PR 38914), copied with namespaces renamed. -/

namespace OMAA195538c2H
open OMA.S_oeis_a195538_c2

open OMA.S_oeis_a195538_c2

def st : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => ((st n).1 + 4 * (st n).2, (st n).1 + 5 * (st n).2)

theorem conv (n : ℕ) : convPair n =
    ((4 * (st n).2 + (st n).1, (st n).1), (5 * (st n).2 + (st n).1, (st n).2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [convPair, ih, st]
    simp only [Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩

theorem inv (n : ℕ) : (st n).1 ^ 2 + 4 * (st n).2 * (st n).1 - 4 * (st n).2 ^ 2 = 1 ∧
    Odd (st n).1 ∧ 0 < (st n).1 ∧ 0 < (st n).2 := by
  induction n with
  | zero => norm_num [st]
  | succ n ih =>
    obtain ⟨h1, ⟨m, hm⟩, h3, h4⟩ := ih
    simp only [st]
    refine ⟨by linear_combination h1, ?_, by omega, by omega⟩
    exact ⟨m + 2 * (st n).2, by rw [hm]; ring⟩

def De (s : ℤ × ℤ) : ℤ := (4 * s.2 + s.1) * s.1
def Do (s : ℤ × ℤ) : ℤ := 2 * (5 * s.2 + s.1) * s.2

theorem ratio_even (y v : ℤ) (hJ : y ^ 2 + 4 * v * y - 4 * v ^ 2 = 1) (hodd : Odd y)
    (hy : 0 < y) (hv : 0 < v) :
    ((((((4 * v + y : ℤ) : ℚ) ^ 2 - ((y : ℤ) : ℚ) ^ 2) /
      (2 * ((4 * v + y : ℤ) : ℚ) * ((y : ℤ) : ℚ))).den : ℕ) : ℚ) = (((4 * v + y) * y : ℤ) : ℚ) := by
  have hr : (((4 * v + y : ℤ) : ℚ) ^ 2 - ((y : ℤ) : ℚ) ^ 2) / (2 * ((4 * v + y : ℤ) : ℚ) * ((y : ℤ) : ℚ))
      = ((8 * v ^ 2 + 4 * v * y : ℤ) : ℚ) / (((4 * v + y) * y : ℤ) : ℚ) := by
    have hy' : (y : ℚ) ≠ 0 := by positivity
    have hx' : ((4 * v + y : ℤ) : ℚ) ≠ 0 := by positivity
    push_cast at hx' ⊢
    field_simp
    ring
  have hcop : IsCoprime (8 * v ^ 2 + 4 * v * y) ((4 * v + y) * y) := by
    obtain ⟨m, hm⟩ := hodd
    apply IsCoprime.mul_right
    · obtain ⟨k, hk⟩ : Odd (4 * v + y) := ⟨2 * v + m, by rw [hm]; ring⟩
      refine ⟨-k, 1 + k * (12 * v - 2 * (4 * v + y)), ?_⟩
      linear_combination hk - 2 * k * hJ
    · refine ⟨m, 1 - m * (2 * y + 12 * v), ?_⟩
      linear_combination hm - 2 * m * hJ
  rw [hr]
  have h := Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  exact_mod_cast h

theorem ratio_odd (y v : ℤ) (hJ : y ^ 2 + 4 * v * y - 4 * v ^ 2 = 1)
    (hy : 0 < y) (hv : 0 < v) :
    ((((((5 * v + y : ℤ) : ℚ) ^ 2 - ((v : ℤ) : ℚ) ^ 2) /
      (2 * ((5 * v + y : ℤ) : ℚ) * ((v : ℤ) : ℚ))).den : ℕ) : ℚ) = ((2 * (5 * v + y) * v : ℤ) : ℚ) := by
  have hr : (((5 * v + y : ℤ) : ℚ) ^ 2 - ((v : ℤ) : ℚ) ^ 2) / (2 * ((5 * v + y : ℤ) : ℚ) * ((v : ℤ) : ℚ))
      = ((24 * v ^ 2 + 10 * v * y + y ^ 2 : ℤ) : ℚ) / ((2 * (5 * v + y) * v : ℤ) : ℚ) := by
    push_cast; ring
  have hcop : IsCoprime (24 * v ^ 2 + 10 * v * y + y ^ 2) (2 * (5 * v + y) * v) := by
    apply IsCoprime.mul_right
    apply IsCoprime.mul_right
    · refine ⟨1, -(3 * (5 * v + y) * v - v ^ 2), ?_⟩
      linear_combination hJ
    · refine ⟨-1, 2 * (5 * v + y) - 6 * v, ?_⟩
      linear_combination hJ
    · refine ⟨1, 2 * v - 6 * (5 * v + y), ?_⟩
      linear_combination hJ
  rw [hr]
  have h := Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  exact_mod_cast h

theorem a_even (n : ℕ) : a (2 * n) = (De (st n) : ℚ) := by
  obtain ⟨hJ, hodd, hy, hv⟩ := inv n
  simp only [a, sourceRatio, show 2 * n % 2 = 0 by omega, if_true, show 2 * n / 2 = n by omega,
    conv n, De]
  rw [ratio_even _ _ hJ hodd hy hv]

theorem a_odd (n : ℕ) : a (2 * n + 1) = (Do (st n) : ℚ) := by
  obtain ⟨hJ, -, hy, hv⟩ := inv n
  simp only [a, sourceRatio, show (2 * n + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega,
    if_false, show (2 * n + 1) / 2 = n by omega, conv n, Do]
  rw [ratio_odd _ _ hJ hy hv]

theorem De_r3 : ∀ n : ℕ, (De (st n) : ℚ) = r3 1 5 145 (n + 1)
  | 0 | 1 | 2 => by norm_num [De, st, r3]
  | n + 3 => by
    have h0 := De_r3 n
    have h1 := De_r3 (n + 1)
    have h2 := De_r3 (n + 2)
    rw [show n + 3 + 1 = (n + 1) + 3 by ring, r3, show n + 1 + 2 = n + 2 + 1 by ring, ← h0, ← h1, ← h2]
    simp only [De, st]
    push_cast
    ring

theorem Do_r3 : ∀ n : ℕ, (Do (st n) : ℚ) = r3 0 12 420 (n + 1)
  | 0 | 1 | 2 => by norm_num [Do, st, r3]
  | n + 3 => by
    have h0 := Do_r3 n
    have h1 := Do_r3 (n + 1)
    have h2 := Do_r3 (n + 2)
    rw [show n + 3 + 1 = (n + 1) + 3 by ring, r3, show n + 1 + 2 = n + 2 + 1 by ring, ← h0, ← h1, ← h2]
    simp only [Do, st]
    push_cast
    ring


lemma s8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
lemma s8lo : 2 < Real.sqrt 8 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s8hi : Real.sqrt 8 < 3 := by
  rw [show (3:ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma v_eq : Real.sqrt 8 + Real.sqrt (1 + Real.sqrt 8 ^ 2) = Real.sqrt 8 + 3 := by
  rw [s8, show (1:ℝ) + 8 = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]

noncomputable def α : ℝ := Real.sqrt 8 + 2
noncomputable def β : ℝ := (Real.sqrt 8 + 2) / 4

lemma fl_v : ⌊Real.sqrt 8 + 3⌋ = 5 := by
  rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [s8lo, s8hi]
lemma fr_v : Int.fract (Real.sqrt 8 + 3) = Real.sqrt 8 - 2 := by
  rw [Int.fract, fl_v]; push_cast; ring
lemma fl_α : ⌊α⌋ = 4 := by
  rw [α, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [s8lo, s8hi]
lemma fr_α : Int.fract α = Real.sqrt 8 - 2 := by
  rw [Int.fract, fl_α, α]; push_cast; ring
lemma fl_β : ⌊β⌋ = 1 := by
  rw [β, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [s8lo, s8hi]
lemma fr_β : Int.fract β = (Real.sqrt 8 - 2) / 4 := by
  rw [Int.fract, fl_β, β]; push_cast; ring
lemma inv1 : (Real.sqrt 8 - 2)⁻¹ = β := by
  have h : Real.sqrt 8 - 2 ≠ 0 := by linarith [s8lo]
  rw [β]; field_simp; nlinarith [s8]
lemma inv2 : ((Real.sqrt 8 - 2) / 4)⁻¹ = α := by
  have h : Real.sqrt 8 - 2 ≠ 0 := by linarith [s8lo]
  rw [α, inv_div]; field_simp; nlinarith [s8]
lemma ne1 : Real.sqrt 8 - 2 ≠ 0 := by linarith [s8lo]
lemma ne2 : (Real.sqrt 8 - 2) / 4 ≠ 0 := by have := ne1; positivity

lemma sα_sβ : ∀ n : ℕ,
    (GenContFract.of α).s.get? n = some ⟨1, if n % 2 = 0 then 1 else 4⟩ ∧
    (GenContFract.of β).s.get? n = some ⟨1, if n % 2 = 0 then 4 else 1⟩
  | 0 => by
    constructor
    · show (GenContFract.of α).s.head = _
      rw [GenContFract.of_s_head (by rw [fr_α]; exact ne1), fr_α, inv1, fl_β]; simp
    · show (GenContFract.of β).s.head = _
      rw [GenContFract.of_s_head (by rw [fr_β]; exact ne2), fr_β, inv2, fl_α]; simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sα_sβ n
    rw [GenContFract.of_s_succ, GenContFract.of_s_succ, fr_α, fr_β, inv1, inv2]
    refine ⟨?_, ?_⟩
    · rw [h2]; split_ifs <;> first | rfl | (exfalso; omega)
    · rw [h1]; split_ifs <;> first | rfl | (exfalso; omega)

lemma sv : ∀ n : ℕ, (GenContFract.of (Real.sqrt 8 + 3)).s.get? n =
    some ⟨1, if n % 2 = 0 then 1 else 4⟩
  | 0 => by
    show (GenContFract.of (Real.sqrt 8 + 3)).s.head = _
    rw [GenContFract.of_s_head (by rw [fr_v]; exact ne1), fr_v, inv1, fl_β]; simp
  | n + 1 => by
    rw [GenContFract.of_s_succ, fr_v, inv1, (sα_sβ n).2]
    split_ifs <;> first | rfl | (exfalso; omega)

lemma hv : (GenContFract.of (Real.sqrt 8 + 3)).h = 5 := by
  rw [GenContFract.of_h_eq_floor, fl_v]; norm_num

def bb (m : ℕ) : ℤ := if m % 2 = 0 then 1 else 4

def PQ : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((5, 1), (6, 1))
  | n + 1 => ((PQ n).2, (bb (n + 1) * (PQ n).2.1 + (PQ n).1.1, bb (n + 1) * (PQ n).2.2 + (PQ n).1.2))

lemma numden : ∀ n : ℕ, (GenContFract.of (Real.sqrt 8 + 3)).nums n = ((PQ n).1.1 : ℝ) ∧
    (GenContFract.of (Real.sqrt 8 + 3)).dens n = ((PQ n).1.2 : ℝ) ∧
    (GenContFract.of (Real.sqrt 8 + 3)).nums (n + 1) = ((PQ n).2.1 : ℝ) ∧
    (GenContFract.of (Real.sqrt 8 + 3)).dens (n + 1) = ((PQ n).2.2 : ℝ)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [GenContFract.zeroth_num_eq_h, hv]; simp [PQ]
    · rw [GenContFract.zeroth_den_eq_one]; simp [PQ]
    · rw [GenContFract.first_num_eq (sv 0), hv]; norm_num [PQ]
    · rw [GenContFract.first_den_eq (sv 0)]; norm_num [PQ]
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := numden n
    refine ⟨h3, h4, ?_, ?_⟩
    · rw [GenContFract.nums_recurrence (sv (n + 1)) h1 h3]
      simp only [PQ, bb]; push_cast; split_ifs <;> simp
    · rw [GenContFract.dens_recurrence (sv (n + 1)) h2 h4]
      simp only [PQ, bb]; push_cast; split_ifs <;> simp

lemma PQ_conv (k : ℕ) : PQ (2 * k) = convPair k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, PQ, PQ, ih, convPair]
    simp only [bb, show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega,
      if_true, show (1:ℕ) ≠ 0 by omega, if_false]
    simp only [Prod.mk.injEq, true_and]
    constructor <;> ring

lemma PQ_fst (n : ℕ) : (PQ n).1 = if n % 2 = 0 then (convPair (n / 2)).1 else (convPair (n / 2)).2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [← PQ_conv]; simp [show 2 * k % 2 = 0 by omega]
  · rw [← PQ_conv, show (2 * k + 1) / 2 = k by omega, PQ]
    simp [show (2 * k + 1) % 2 = 1 by omega]

lemma PQ_pos : ∀ n : ℕ, 0 < (PQ n).1.1 ∧ 0 < (PQ n).1.2 ∧ 0 < (PQ n).2.1 ∧ 0 < (PQ n).2.2
  | 0 => by simp [PQ]
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := PQ_pos n
    have hb : 0 < bb (n + 1) := by unfold bb; split_ifs <;> norm_num
    simp only [PQ]
    refine ⟨h3, h4, by nlinarith, by nlinarith⟩

lemma v_eq' : Real.sqrt 8 + Real.sqrt (1 + Real.sqrt 8 ^ 2) = Real.sqrt 8 + 3 := by
  rw [s8, show (1:ℝ) + 8 = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma convRat_eq (n : ℕ) : convRat n = ((PQ n).1.1 : ℚ) / ((PQ n).1.2 : ℚ) := by
  have hc : shiuCF.convs n = (((((PQ n).1.1 : ℚ) / ((PQ n).1.2 : ℚ)) : ℚ) : ℝ) := by
    rw [shiuCF, v_eq', GenContFract.conv_eq_num_div_den, (numden n).1, (numden n).2.1]
    push_cast; rfl
  have hex : ∃ q : ℚ, (q : ℝ) = shiuCF.convs n := ⟨_, hc.symm⟩
  have := Classical.epsilon_spec hex
  rw [convRat]
  exact_mod_cast this.trans hc

lemma pythRatio_eq (c : ℚ) : pythRatio c = (c ^ 2 - 1) / (2 * c) := by
  rw [pythRatio]
  have hd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  by_cases h0 : c = 0
  · subst h0; simp
  · have hn : (c.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr h0
    conv_rhs => rw [← Rat.num_div_den c]
    field_simp

lemma A_eq (n : ℕ) : (A195538 (n + 1) : ℚ) = a n := by
  rw [A195538, a, Nat.add_sub_cancel, sourceRatio, ← PQ_fst, convRat_eq, pythRatio_eq]
  obtain ⟨h1, h2, -, -⟩ := PQ_pos n
  have h1' : ((PQ n).1.1 : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : ((PQ n).1.2 : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
  have : ((((PQ n).1.1 : ℚ) / ((PQ n).1.2 : ℚ)) ^ 2 - 1) / (2 * (((PQ n).1.1 : ℚ) / ((PQ n).1.2 : ℚ)))
      = (((PQ n).1.1 : ℚ) ^ 2 - ((PQ n).1.2 : ℚ) ^ 2) / (2 * ((PQ n).1.1 : ℚ) * ((PQ n).1.2 : ℚ)) := by
    field_simp
  rw [this]



lemma h13 : 1 < 3 := by norm_num

def g : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * Pell.yn h13 k ^ 2 + 1

lemma g_mono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simp [g]
  | succ k =>
    have := Pell.strictMono_y h13 (Nat.lt_succ_self k)
    simp only [g]
    have : Pell.yn h13 k ^ 2 < Pell.yn h13 (k + 1) ^ 2 := by
      exact Nat.pow_lt_pow_left this (by norm_num)
    omega

lemma pell8 (k : ℕ) : (Pell.xn h13 k : ℤ) ^ 2 - 8 * (Pell.yn h13 k : ℤ) ^ 2 = 1 := by
  have h := Pell.pell_eqz h13 k
  have h2 : ((3 * 3 - 1 : ℕ) : ℤ) = 8 := by norm_num
  change Pell.xz h13 k * Pell.xz h13 k - ((3 * 3 - 1 : ℕ) : ℤ) * Pell.yz h13 k * Pell.yz h13 k = 1 at h
  rw [h2] at h
  simp only [Pell.xz, Pell.yz] at h
  linear_combination h

lemma g_mem (k : ℕ) : IsA076218 (g k) := by
  cases k with
  | zero => exact ⟨1, by simp [g]⟩
  | succ k =>
    refine ⟨(Pell.xn h13 k : ℤ) * (2 * Pell.yn h13 k), ?_⟩
    simp only [g]; push_cast
    linear_combination (-(4 * (Pell.yn h13 k : ℤ) ^ 2)) * pell8 k

lemma mem_g (n : ℕ) (hn : IsA076218 n) : ∃ k, g k = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := hn
  have hcop : IsCoprime ((n : ℤ) - 1) (2 * n - 1) := ⟨-2, 1, by ring⟩
  have heq : ((n : ℤ) - 1) * (2 * n - 1) = c ^ 2 := by rw [sq, ← hc]; ring
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (n : ℤ) - 1 = u ^ 2 := by
    obtain ⟨u, hu | hu⟩ := Int.sq_of_isCoprime hcop heq
    · exact ⟨u, hu⟩
    · refine ⟨0, ?_⟩
      have : (1 : ℤ) ≤ n := by exact_mod_cast hpos
      nlinarith [sq_nonneg u]
  have heq2 : (2 * (n : ℤ) - 1) * (n - 1) = c ^ 2 := by rw [← heq]; ring
  obtain ⟨w, hw⟩ : ∃ w : ℤ, 2 * (n : ℤ) - 1 = w ^ 2 := by
    obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime hcop.symm heq2
    · exact ⟨w, hw⟩
    · exfalso
      have : (1 : ℤ) ≤ n := by exact_mod_cast hpos
      nlinarith [sq_nonneg w]
  have hwu : w ^ 2 = 2 * u ^ 2 + 1 := by linear_combination -hw + 2 * hu
  obtain ⟨s, hs⟩ : Even u := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨t, rfl⟩ := hodd
    have hwo : Odd w := by
      by_contra hwe; rw [Int.not_odd_iff_even] at hwe; obtain ⟨r, rfl⟩ := hwe
      have : (2 : ℤ) ∣ 1 := ⟨2 * r ^ 2 - 4 * t ^ 2 - 4 * t - 1, by linear_combination -hwu⟩
      omega
    obtain ⟨r, rfl⟩ := hwo
    have : (4 : ℤ) ∣ 2 := ⟨r ^ 2 + r - 2 * t ^ 2 - 2 * t, by linear_combination -hwu⟩
    omega
  have hP : w.natAbs * w.natAbs - (3 * 3 - 1) * s.natAbs * s.natAbs = 1 := by
    have h1 : ((w.natAbs : ℤ)) ^ 2 = 8 * (s.natAbs : ℤ) ^ 2 + 1 := by
      have hw8 : w ^ 2 = 8 * s ^ 2 + 1 := by rw [hwu, hs]; ring
      linear_combination Int.natAbs_sq w - 8 * Int.natAbs_sq s + hw8
    have h2 : w.natAbs * w.natAbs = 8 * (s.natAbs * s.natAbs) + 1 := by
      have : ((w.natAbs * w.natAbs : ℕ) : ℤ) = ((8 * (s.natAbs * s.natAbs) + 1 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; linear_combination h1
      exact_mod_cast this
    rw [h2, show (3 * 3 - 1) * s.natAbs * s.natAbs = 8 * (s.natAbs * s.natAbs) by ring]; omega
  obtain ⟨k, -, hk⟩ := Pell.eq_pell h13 hP
  refine ⟨k + 1, ?_⟩
  have : ((g (k + 1) : ℕ) : ℤ) = n := by
    simp only [g]; push_cast; rw [← hk]
    linear_combination 4 * Int.natAbs_sq s - hu - (u + s + s) * hs
  exact_mod_cast this

lemma nth_eq_of {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ n, p n ↔ ∃ k, f k = n) :
    Nat.nth p = f := by
  have hset : {n | p n} = Set.range f := by ext n; simp [h n]
  have hinf : {n | p n}.Infinite := by rw [hset]; exact Set.infinite_range_of_injective hf.injective
  have hU : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite {n | p n}, n < hf.toFinset.card } :=
    fun n => fun hfin => absurd hfin hinf
  funext n
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f ?_ ?_ ?_ (hU n)).symm
  · intro x hx
    obtain ⟨k, hk⟩ := (h x).1 hx
    exact ⟨k, hU k, hk⟩
  · intro k _
    exact (h (f k)).2 ⟨k, rfl⟩
  · intro x _ y _ hxy; exact hf hxy

lemma nth_A076218 : Nat.nth IsA076218 = g :=
  nth_eq_of g_mono (fun n => ⟨mem_g n, fun ⟨k, hk⟩ => hk ▸ g_mem k⟩)

lemma g_r3 : ∀ k : ℕ, ((g (k + 1) : ℕ) : ℚ) = r3 1 5 145 k
  | 0 => by simp [g, r3]
  | 1 => by norm_num [g, r3, Pell.yn_succ]
  | 2 => by norm_num [g, r3, Pell.yn_succ, Pell.xn_one]
  | k + 3 => by
    rw [r3, ← g_r3 k, ← g_r3 (k + 1), ← g_r3 (k + 2)]
    have e1 := Pell.yn_succ_succ h13 k
    have e2 := Pell.yn_succ_succ h13 (k + 1)
    have e1' : (Pell.yn h13 (k + 2) : ℚ) = 6 * Pell.yn h13 (k + 1) - Pell.yn h13 k := by
      have : ((Pell.yn h13 (k + 2) + Pell.yn h13 k : ℕ) : ℚ) = ((2 * 3 * Pell.yn h13 (k + 1) : ℕ) : ℚ) := by
        rw [e1]
      push_cast at this; linarith
    have e2' : (Pell.yn h13 (k + 3) : ℚ) = 6 * Pell.yn h13 (k + 2) - Pell.yn h13 (k + 1) := by
      have : ((Pell.yn h13 (k + 1 + 2) + Pell.yn h13 (k + 1) : ℕ) : ℚ) = ((2 * 3 * Pell.yn h13 (k + 1 + 1) : ℕ) : ℚ) := by
        rw [e2]
      push_cast at this; linarith
    simp only [g]; push_cast
    rw [e2', e1']; ring
def XZ : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | j + 1 => (3 * (XZ j).1 + 2 * (XZ j).2 + 1, 4 * (XZ j).1 + 3 * (XZ j).2 + 2)

lemma XZ_eq : ∀ j : ℕ, (XZ j).1 ^ 2 + ((XZ j).1 + 1) ^ 2 = (XZ j).2 ^ 2
  | 0 => by simp [XZ]
  | j + 1 => by
    have h := XZ_eq j
    simp only [XZ]
    have h' : ((XZ j).1 : ℤ) ^ 2 + ((XZ j).1 + 1) ^ 2 = (XZ j).2 ^ 2 := by exact_mod_cast h
    have : (((3 * (XZ j).1 + 2 * (XZ j).2 + 1) ^ 2 + (3 * (XZ j).1 + 2 * (XZ j).2 + 1 + 1) ^ 2 : ℕ) : ℤ)
        = (((4 * (XZ j).1 + 3 * (XZ j).2 + 2) ^ 2 : ℕ) : ℤ) := by
      push_cast; linear_combination h'
    exact_mod_cast this

lemma XZ_mono : StrictMono (fun j => (XZ j).2) := by
  apply strictMono_nat_of_lt_succ
  intro j; simp only [XZ]; omega

lemma descent : ∀ Z X : ℕ, X ^ 2 + (X + 1) ^ 2 = Z ^ 2 → ∃ j, XZ j = (X, Z) := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | _ Z ih =>
  intro X hX
  rcases Nat.eq_zero_or_pos X with rfl | hX0
  · refine ⟨0, ?_⟩
    have : Z ^ 2 = 1 ^ 2 := by simpa using hX.symm
    have := (Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0)) this
    simp [XZ, this]
  have hX3 : 3 ≤ X := by
    by_contra hlt
    have hZ : Z < 4 := by nlinarith
    interval_cases X <;> interval_cases Z <;> simp_all
  have hz : ((X : ℤ)) ^ 2 + (X + 1) ^ 2 = Z ^ 2 := by exact_mod_cast hX
  have h1 : 2 * Z ≤ 3 * X + 1 := by
    have : (2 * (Z : ℤ)) ≤ 3 * X + 1 := by
      by_contra hc; push Not at hc
      have hX3' : (3 : ℤ) ≤ X := by exact_mod_cast hX3
      nlinarith
    exact_mod_cast this
  have h2 : 4 * X + 3 ≤ 3 * Z := by
    have : (4 * (X : ℤ) + 3) ≤ 3 * Z := by
      by_contra hc; push Not at hc
      have hX3' : (3 : ℤ) ≤ X := by exact_mod_cast hX3
      have hZ0 : (0 : ℤ) ≤ Z := by positivity
      nlinarith
    exact_mod_cast this
  have h3 : Z < 2 * X + 1 := by
    have : (Z : ℤ) < 2 * X + 1 := by
      by_contra hc; push Not at hc
      have hX1 : (1 : ℤ) ≤ X := by exact_mod_cast hX0
      nlinarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := ih (3 * Z - (4 * X + 2)) (by omega) (3 * X + 1 - 2 * Z) (by
    have e : (((3 * X + 1 - 2 * Z) ^ 2 + (3 * X + 1 - 2 * Z + 1) ^ 2 : ℕ) : ℤ)
        = (((3 * Z - (4 * X + 2)) ^ 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : 4 * X + 2 ≤ 3 * Z)]
      linear_combination hz
    exact_mod_cast e)
  refine ⟨j + 1, ?_⟩
  simp only [XZ, hj, Prod.mk.injEq]
  omega

lemma nth_Z : Nat.nth IsPythZ = fun j => (XZ j).2 :=
  nth_eq_of XZ_mono (fun n => ⟨fun ⟨X, hX⟩ => (descent n X hX).imp fun j hj => by rw [hj],
    fun ⟨j, hj⟩ => hj ▸ ⟨(XZ j).1, XZ_eq j⟩⟩)

lemma E_r3 : ∀ j : ℕ, (((XZ j).1 * ((XZ j).1 + 1) : ℕ) : ℚ) = r3 0 12 420 j
  | 0 => by simp [XZ, r3]
  | 1 => by norm_num [XZ, r3]
  | 2 => by norm_num [XZ, r3]
  | j + 3 => by
    rw [r3, ← E_r3 j, ← E_r3 (j + 1), ← E_r3 (j + 2)]
    simp only [XZ]; push_cast; ring

lemma A001652_eq : ∀ j : ℕ, A001652 j = (XZ j).1
  | 0 => by simp [XZ, A001652]
  | 1 => by norm_num [XZ, A001652]
  | j + 2 => by
    rw [A001652, A001652_eq j, A001652_eq (j + 1)]
    simp only [XZ]; push_cast; ring


lemma parent_main : ((∀ n : ℕ, a (n+6) = 35*a (n+4)-35*a (n+2)+a n) ∧
      (∀ n : ℕ, a (2*n) = r3 1 5 145 (n+1)) ∧
      (∀ n : ℕ, a (2*n+1) = r3 0 12 420 (n+1))) := by
  have hE : ∀ n : ℕ, a (2 * n) = r3 1 5 145 (n + 1) := fun n => (a_even n).trans (De_r3 n)
  have hO : ∀ n : ℕ, a (2 * n + 1) = r3 0 12 420 (n + 1) := fun n => (a_odd n).trans (Do_r3 n)
  refine ⟨?_, hE, hO⟩
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k + 6 = 2 * (k + 3) by ring, show 2 * k + 4 = 2 * (k + 2) by ring,
      show 2 * k + 2 = 2 * (k + 1) by ring, hE, hE, hE, hE,
      show k + 3 + 1 = (k + 1) + 3 by ring, r3]
  · rw [show 2 * k + 1 + 6 = 2 * (k + 3) + 1 by ring, show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by ring,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, hO, hO, hO, hO,
      show k + 3 + 1 = (k + 1) + 3 by ring, r3]

lemma rec_part : ∀ n : ℕ, 7 ≤ n →
    (A195538 n : ℤ) = 35 * A195538 (n - 2) - 35 * A195538 (n - 4) + A195538 (n - 6) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h := parent_main.1 m
  rw [show m + 7 - 2 = (m + 4) + 1 by omega, show m + 7 - 4 = (m + 2) + 1 by omega,
    show m + 7 - 6 = m + 1 by omega, show m + 7 = (m + 6) + 1 by omega]
  have e : ((A195538 (m + 6 + 1) : ℤ) : ℚ) = ((35 * A195538 (m + 4 + 1) - 35 * A195538 (m + 2 + 1)
      + A195538 (m + 1) : ℤ) : ℚ) := by
    push_cast; rw [A_eq, A_eq, A_eq, A_eq]; exact h
  exact_mod_cast e

lemma odd_part (k : ℕ) : A195538 (2 * k + 1) = Nat.nth IsA076218 (k + 2) := by
  rw [nth_A076218]
  have e : ((A195538 (2 * k + 1) : ℕ) : ℚ) = ((g (k + 1 + 1) : ℕ) : ℚ) := by
    rw [A_eq, parent_main.2.1, g_r3]
  exact_mod_cast e

lemma even_part (k : ℕ) : ∃ X : ℕ, X ^ 2 + (X + 1) ^ 2 = Nat.nth IsPythZ (k + 1) ^ 2 ∧
    (A195538 (2 * k + 2) : ℤ) = A001652 (k + 1) * (X + 1) := by
  refine ⟨(XZ (k + 1)).1, by rw [nth_Z]; exact XZ_eq _, ?_⟩
  rw [A001652_eq]
  have e : ((A195538 (2 * k + 1 + 1) : ℕ) : ℚ) = (((XZ (k + 1)).1 * ((XZ (k + 1)).1 + 1) : ℕ) : ℚ) := by
    rw [A_eq, parent_main.2.2, E_r3]
  have e2 : ((A195538 (2 * k + 2) : ℤ) : ℚ) = ((((XZ (k + 1)).1 : ℤ) * ((XZ (k + 1)).1 + 1) : ℤ) : ℚ) := by
    push_cast; exact_mod_cast e
  exact_mod_cast e2

end OMAA195538c2H

theorem OMA.solution : type_of% @OMA.S_oeis_a195538_c2.main :=
  ⟨OMAA195538c2H.parent_main, OMAA195538c2H.A_eq, OMAA195538c2H.rec_part,
    OMAA195538c2H.odd_part, OMAA195538c2H.even_part⟩

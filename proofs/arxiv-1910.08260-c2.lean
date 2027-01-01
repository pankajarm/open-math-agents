import OMAStatements.S_arxiv_1910_08260_c2
import Mathlib

namespace EchEll
open Filter Topology OMA.S_arxiv_1910_08260_c2

lemma sum_mod (q : ℕ) (hq : 0 < q) (p K : ℤ) (h : IsCoprime p (q : ℤ)) :
    ∑ j ∈ Finset.range q, (K + j * p) % (q : ℤ) = ∑ j ∈ Finset.range q, (j : ℤ) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hmem : ∀ j : ℕ, ((K + j * p) % (q : ℤ)).toNat ∈ Finset.range q := by
    intro j
    have h1 := Int.emod_nonneg (K + j * p) hq'.ne'
    have h2 := Int.emod_lt_of_pos (K + j * p) hq'
    simp only [Finset.mem_range]; omega
  have hinj : Set.InjOn (fun j : ℕ => ((K + j * p) % (q : ℤ)).toNat) (Finset.range q) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 := Int.emod_nonneg (K + i * p) hq'.ne'
    have h2 := Int.emod_nonneg (K + j * p) hq'.ne'
    have h3 : (K + i * p) % (q : ℤ) = (K + j * p) % (q : ℤ) := by
      simp only at hij; omega
    have h4 : (q : ℤ) ∣ (K + j * p) - (K + i * p) := Int.ModEq.dvd h3
    have h5 : (q : ℤ) ∣ ((j : ℤ) - i) * p := by convert h4 using 1; ring
    have h6 : (q : ℤ) ∣ (j : ℤ) - i := h.symm.dvd_of_dvd_mul_right h5
    have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
    omega
  have himg : (Finset.range q).image (fun j : ℕ => ((K + j * p) % (q : ℤ)).toNat) = Finset.range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmem j
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := Int.emod_nonneg (K + j * p) hq'.ne'
  simp [h1]

lemma sum_id (q : ℕ) : ∑ j ∈ Finset.range q, (j : ℝ) = q * (q - 1) / 2 := by
  induction q with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_div (q : ℕ) (hq : 0 < q) (p K : ℤ) (h : IsCoprime p (q : ℤ)) :
    ∑ j ∈ Finset.range q, (((K + j * p) / (q : ℤ) : ℤ) : ℝ) = K + p * (q - 1) / 2 - (q - 1) / 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ∀ j : ℕ, (((K + j * p) / (q : ℤ) : ℤ) : ℝ) =
      ((K + j * p : ℝ) - (((K + j * p) % (q : ℤ) : ℤ) : ℝ)) / q := by
    intro j
    have := Int.emod_add_mul_ediv (K + j * p) (q : ℤ)
    have h2 : (((K + j * p) % (q : ℤ) : ℤ) : ℝ) + q * (((K + j * p) / (q : ℤ) : ℤ) : ℝ) = K + j * p := by
      exact_mod_cast this
    field_simp
    linarith
  have h3 : ∑ j ∈ Finset.range q, (((K + j * p) % (q : ℤ) : ℤ) : ℝ) = q * (q - 1) / 2 := by
    rw [← sum_id, ← Int.cast_sum, sum_mod q hq p K h]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.sum_div, Finset.sum_sub_distrib, h3,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_id]
  simp
  field_simp

lemma block (θ : ℝ) (r : ℚ) (hr : |θ - r| ≤ 1 / (r.den : ℝ) ^ 2) (x : ℝ) :
    |∑ j ∈ Finset.range r.den, (Int.fract (x + j * θ) - 1 / 2)| ≤ 3 := by
  set q := r.den with hqd
  set p := r.num with hpd
  have hq : 0 < q := r.den_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hco : IsCoprime p (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
  have hrr : (r : ℝ) = p / q := by rw [hpd, hqd]; exact_mod_cast (Rat.num_div_den r).symm
  obtain ⟨d, hd⟩ : ∃ d, d = θ - r := ⟨_, rfl⟩
  have hθ : θ = p / q + d := by rw [hd, hrr]; ring
  rw [← hd] at hr
  have hdq : |d| * q ≤ 1 / q := by
    calc |d| * q ≤ 1 / (q : ℝ) ^ 2 * q := by gcongr
      _ = 1 / q := by field_simp
  set N := ⌊q * x⌋ with hN
  have hN1 : (N : ℝ) ≤ q * x := Int.floor_le _
  have hN2 : q * x < N + 1 := Int.lt_floor_add_one _
  have hjd : ∀ j ∈ Finset.range q, |j * d| ≤ 1 / q := by
    intro j hj
    have : (j : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.1 hj).le
    rw [abs_mul, Nat.abs_cast]
    calc (j : ℝ) * |d| ≤ q * |d| := by gcongr
      _ ≤ 1 / q := by linarith
  have hlow : ∀ j ∈ Finset.range q, (((N - 1 + j * p) / (q : ℤ) : ℤ) : ℝ) ≤ ⌊x + j * θ⌋ := by
    intro j hj
    have h := abs_le.1 (hjd j hj)
    norm_cast
    rw [Int.le_floor]
    have h1 : (((N - 1 + j * p) / (q : ℤ) : ℤ) : ℝ) ≤ ((N - 1 + j * p : ℤ) : ℝ) / q := by
      rw [le_div_iff₀ hq']; exact_mod_cast Int.ediv_mul_le _ (by omega)
    refine h1.trans ?_
    have h2 : (((N - 1 + j * p : ℤ)) : ℝ) / q = N / q - 1 / q + j * (p / q) := by push_cast; ring
    have h3 : (N : ℝ) / q ≤ x := by rw [div_le_iff₀ hq']; linarith
    rw [h2, hθ, mul_add]; linarith
  have hupp : ∀ j ∈ Finset.range q, (⌊x + j * θ⌋ : ℝ) ≤ (((N + 2 + j * p) / (q : ℤ) : ℤ) : ℝ) := by
    intro j hj
    have h := abs_le.1 (hjd j hj)
    norm_cast
    rw [Int.le_ediv_iff_mul_le (by omega)]
    have h3 : x < N / q + 1 / q := by rw [← add_div, lt_div_iff₀ hq']; linarith
    have h1 : (⌊x + j * θ⌋ : ℝ) ≤ x + j * θ := Int.floor_le _
    have h4 : (⌊x + j * θ⌋ : ℝ) * q ≤ N + 2 + j * p := by
      have : (⌊x + j * θ⌋ : ℝ) ≤ (N + 2 + j * p) / q := by
        have e : ((N : ℝ) + 2 + j * p) / q = N / q + 1 / q + 1 / q + j * (p / q) := by ring
        rw [e]; refine h1.trans ?_
        rw [hθ, mul_add]; linarith
      rwa [le_div_iff₀ hq'] at this
    exact_mod_cast h4
  have hs1 := Finset.sum_le_sum hlow
  have hs2 := Finset.sum_le_sum hupp
  rw [sum_div q hq p _ hco] at hs1 hs2
  have hsum : ∑ j ∈ Finset.range q, (Int.fract (x + j * θ) - 1 / 2) =
      q * x + (p * (q - 1) / 2 + d * (q * (q - 1) / 2)) - ∑ j ∈ Finset.range q, (⌊x + j * θ⌋ : ℝ) - q / 2 := by
    have : ∀ j ∈ Finset.range q, Int.fract (x + j * θ) - 1 / 2 = x + j * θ - ⌊x + j * θ⌋ - 1 / 2 := by
      intro j _; rw [Int.fract]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_id]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hθ]; field_simp
  have hdb : |d * (q * (q - 1) / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ q * (q - 1) / 2)]
    have : |d| * q * (q - 1) ≤ 1 / q * (q - 1) := by
      apply mul_le_mul_of_nonneg_right hdq; linarith
    have h2 : 1 / (q : ℝ) * (q - 1) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hq']; linarith
    nlinarith
  have hdb' := abs_le.1 hdb
  rw [hsum, abs_le]
  push_cast at hs1 hs2
  constructor <;> linarith

lemma equi (θ : ℝ) (hθ : Irrational θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (n : ℕ),
      |∑ j ∈ Finset.range n, (Int.fract (x + j * θ) - 1 / 2)| ≤ ε * n + C := by
  obtain ⟨D, hD⟩ := exists_nat_gt (3 / ε)
  have hev := hθ.eventually_forall_le_dist_cast_rat_of_den_le D
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n₀, hn₀⟩ := (ht.eventually hev).exists_forall_of_atTop
  set n := n₀ + 1
  have hn := hn₀ n (by omega)
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (n := n) (by omega)
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hrD : D < r.den := by
    by_contra hcon
    have h1 := hn r (by omega)
    rw [Real.dist_eq] at h1
    have hlt : |θ - r| < 1 / ((n : ℝ) + 1) := by
      by_cases h1' : (r.den : ℝ) = 1
      · rw [h1', mul_one] at hr1
        refine lt_of_le_of_ne hr1 ?_
        intro heq
        -- θ would be rational
        have : θ = r + 1 / ((n : ℝ) + 1) ∨ θ = r - 1 / ((n : ℝ) + 1) := by
          rcases abs_choice (θ - r) with h | h
          · left; rw [h] at heq; linarith
          · right; rw [h] at heq; linarith
        rcases this with h | h
        · exact hθ ⟨r + 1 / ((n : ℚ) + 1), by push_cast; exact h.symm⟩
        · exact hθ ⟨r - 1 / ((n : ℚ) + 1), by push_cast; exact h.symm⟩
      · refine lt_of_le_of_lt hr1 ?_
        have : (1 : ℝ) < r.den := lt_of_le_of_ne hden1 (Ne.symm h1')
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hr : |θ - r| ≤ 1 / (r.den : ℝ) ^ 2 := by
    refine hr1.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (r.den : ℝ) ≤ n := by exact_mod_cast hr2
    nlinarith
  set q := r.den
  have hqε : 3 ≤ ε * q := by
    have : (D : ℝ) < q := by exact_mod_cast hrD
    have h3 : 3 / ε < q := hD.trans this
    rw [div_lt_iff₀ hε] at h3; linarith
  have hblocks : ∀ (s : ℕ) (x : ℝ),
      |∑ j ∈ Finset.range (q * s), (Int.fract (x + j * θ) - 1 / 2)| ≤ 3 * s := by
    intro s
    induction s with
    | zero => intro x; simp
    | succ s ih =>
      intro x
      rw [Nat.mul_succ, Finset.sum_range_add]
      have h2 := block θ r hr (x + (q * s : ℕ) * θ)
      have h3 : ∀ j ∈ Finset.range q, Int.fract (x + ((q * s + j : ℕ) : ℝ) * θ) - 1 / 2 =
          Int.fract (x + (q * s : ℕ) * θ + j * θ) - 1 / 2 := by
        intro j _; congr 2; push_cast; ring
      rw [Finset.sum_congr rfl h3]
      refine (abs_add_le _ _).trans ?_
      have := ih x
      push_cast at *
      linarith
  refine ⟨q, hden.le, fun x n => ?_⟩
  have hdm := Nat.div_add_mod n q
  have hml : n % q < q := Nat.mod_lt _ r.den_pos
  rw [← hdm, Finset.sum_range_add]
  refine (abs_add_le _ _).trans ?_
  have h1 := hblocks (n / q) x
  have h2 : |∑ j ∈ Finset.range (n % q), (Int.fract (x + ((q * (n / q) + j : ℕ) : ℝ) * θ) - 1 / 2)| ≤ q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ Finset.range (n % q), |Int.fract (x + ((q * (n / q) + j : ℕ) : ℝ) * θ) - 1 / 2| ≤ 1 := by
      intro j _
      have a1 := Int.fract_nonneg (x + ((q * (n / q) + j : ℕ) : ℝ) * θ)
      have a2 := Int.fract_lt_one (x + ((q * (n / q) + j : ℕ) : ℝ) * θ)
      rw [abs_le]; constructor <;> linarith
    refine (Finset.sum_le_sum this).trans ?_
    simp; exact_mod_cast hml.le
  have h3 : (3 : ℝ) * (n / q : ℕ) ≤ ε * (q * (n / q : ℕ)) := by
    have : (0 : ℝ) ≤ (n / q : ℕ) := Nat.cast_nonneg _
    nlinarith
  have h4 : (0 : ℝ) ≤ ε * (n % q : ℕ) := by positivity
  push_cast at *
  nlinarith

section count
variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

lemma fin (L : ℝ) : {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ L}.Finite := by
  apply ((Finset.range (⌊L / a⌋₊ + 1) ×ˢ Finset.range (⌊L / b⌋₊ + 1)).finite_toSet).subset
  rintro ⟨m, n⟩ h
  simp only [Set.mem_ofPred_eq] at h
  have h1 : (0 : ℝ) ≤ a * m := by positivity
  have h2 : (0 : ℝ) ≤ b * n := by positivity
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  constructor
  · apply Nat.le_floor; rw [le_div_iff₀ ha]; linarith
  · apply Nat.le_floor; rw [le_div_iff₀ hb]; linarith

lemma mono {L L' : ℝ} (h : L ≤ L') : latticeCount a b L ≤ latticeCount a b L' :=
  Set.ncard_le_ncard (fun _ hp => le_trans hp h) (fin ha hb L')

lemma neg {L : ℝ} (h : L < 0) : latticeCount a b L = 0 := by
  rw [latticeCount, Set.ncard_eq_zero (fin ha hb L)]
  ext ⟨m, n⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have h1 : (0 : ℝ) ≤ a * m := by positivity
  have h2 : (0 : ℝ) ≤ b * n := by positivity
  linarith

lemma big (k : ℕ) : k < latticeCount a b (a * k) := by
  have : (((Finset.range (k + 1)).image (fun m => (m, 0)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
      {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ a * k} := by
    intro p hp
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have : (m : ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
    simp; gcongr
  have h := Set.ncard_le_ncard this (fin ha hb _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
    Finset.card_range] at h
  exact h

lemma count_eq {L : ℝ} (hL : 0 ≤ L) :
    (latticeCount a b L : ℝ) = ∑ m ∈ Finset.range (⌊L / a⌋₊ + 1), ((⌊L / b + m * (-(a / b))⌋ : ℝ) + 1) := by
  have hset : {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ L} =
      (((Finset.range (⌊L / a⌋₊ + 1)).sigma (fun m => Finset.range (⌊L / b + m * (-(a / b))⌋₊ + 1))).image
        (fun s => (s.1, s.2)) : Finset (ℕ × ℕ)) := by
    ext ⟨m, n⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_range, Nat.lt_succ_iff, Prod.mk.injEq]
    have h1 : (0 : ℝ) ≤ a * m := by positivity
    have h2 : (0 : ℝ) ≤ b * n := by positivity
    have e : L / b + m * (-(a / b)) = (L - a * m) / b := by field_simp; ring
    constructor
    · intro h
      refine ⟨⟨m, n⟩, ⟨?_, ?_⟩, rfl, rfl⟩
      · apply Nat.le_floor; rw [le_div_iff₀ ha]; linarith
      · apply Nat.le_floor; simp only; rw [e, le_div_iff₀ hb]; linarith
    · rintro ⟨⟨m', n'⟩, ⟨h3, h4⟩, rfl, rfl⟩
      simp only at *
      have h5 := (Nat.le_floor_iff (by positivity)).1 h3
      rw [le_div_iff₀ ha] at h5
      rw [e] at h4
      have h6 := (Nat.le_floor_iff (div_nonneg (by linarith) hb.le)).1 h4
      rw [le_div_iff₀ hb] at h6
      linarith
  rw [latticeCount, hset, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_sigma]
  · push_cast
    apply Finset.sum_congr rfl
    intro m hm
    have h3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have h5 := (Nat.le_floor_iff (by positivity)).1 h3
    rw [le_div_iff₀ ha] at h5
    have e : L / b + m * (-(a / b)) = (L - a * m) / b := by field_simp; ring
    have h6 : 0 ≤ L / b + m * (-(a / b)) := by rw [e]; exact div_nonneg (by linarith) hb.le
    simp only [Finset.card_range]
    push_cast
    rw [natCast_floor_eq_intCast_floor h6]
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp at h
    simp [h.1, h.2]

lemma asym (hirr : Irrational (a / b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L →
      |2 * a * b * (latticeCount a b L : ℝ) - (L ^ 2 + (a + b) * L)| ≤ ε * L + C := by
  obtain ⟨C, hC, h⟩ := equi (-(a / b)) hirr.neg (ε / (2 * b)) (by positivity)
  refine ⟨2 * a * b * (C + ε / (2 * b)) + a ^ 2 + a * b, by positivity, fun L hL => ?_⟩
  rw [count_eq ha hb hL]
  have h1 := h (L / b) (⌊L / a⌋₊ + 1)
  set M := ⌊L / a⌋₊
  have hM1 : (M : ℝ) ≤ L / a := Nat.floor_le (by positivity)
  have hM2 : L / a < M + 1 := Nat.lt_floor_add_one _
  obtain ⟨f, hf⟩ : ∃ f, f = L / a - M := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by linarith
  have hf1 : f < 1 := by linarith
  have hLf : L = a * (M + f) := by rw [hf]; field_simp; ring
  set S := ∑ j ∈ Finset.range (M + 1), (Int.fract (L / b + j * (-(a / b))) - 1 / 2) with hS
  have hsum : ∑ m ∈ Finset.range (M + 1), ((⌊L / b + m * (-(a / b))⌋ : ℝ) + 1) =
      (M + 1) * (L / b) - a / b * ((M + 1) * M / 2) + (M + 1) / 2 - S := by
    have : ∀ m ∈ Finset.range (M + 1), ((⌊L / b + m * (-(a / b))⌋ : ℝ) + 1) =
        L / b + m * (-(a / b)) + 1 / 2 - (Int.fract (L / b + m * (-(a / b))) - 1 / 2) := by
      intro j _; rw [Int.fract]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← hS, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_id]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hmain : 2 * a * b * ∑ m ∈ Finset.range (M + 1), ((⌊L / b + m * (-(a / b))⌋ : ℝ) + 1)
      - (L ^ 2 + (a + b) * L) = a ^ 2 * (f - f ^ 2) + a * b * (1 - f) - 2 * a * b * S := by
    rw [hsum, hLf]; field_simp; ring
  rw [hmain]
  have h2 : 2 * a * b * |S| ≤ 2 * a * b * (ε / (2 * b) * ((M + 1 : ℕ) : ℝ) + C) := by gcongr
  have h3 : 2 * a * b * (ε / (2 * b) * ((M + 1 : ℕ) : ℝ) + C) ≤ ε * L + 2 * a * b * (C + ε / (2 * b)) := by
    have : a * (M : ℝ) ≤ L := by rw [hLf]; nlinarith
    have e : 2 * a * b * (ε / (2 * b) * ((M + 1 : ℕ) : ℝ) + C) =
        ε * (a * M) + 2 * a * b * (C + ε / (2 * b)) := by push_cast; field_simp; ring
    rw [e]; gcongr
  have h4 : |a ^ 2 * (f - f ^ 2) + a * b * (1 - f)| ≤ a ^ 2 + a * b := by
    have i1 : 0 ≤ f - f ^ 2 := by nlinarith
    have i2 : f - f ^ 2 ≤ 1 := by nlinarith
    have i3 : 0 ≤ a ^ 2 * (f - f ^ 2) := by positivity
    have i4 : 0 ≤ a * b * (1 - f) := mul_nonneg (by positivity) (by linarith)
    have i5 : a ^ 2 * (f - f ^ 2) ≤ a ^ 2 * 1 := by gcongr
    have i6 : a * b * (1 - f) ≤ a * b * 1 := by gcongr; linarith
    rw [abs_of_nonneg (by linarith)]; linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a * b)]
  linarith

lemma bdd (k : ℕ) : BddBelow {L : ℝ | k < latticeCount a b L} := by
  refine ⟨0, fun L hL => ?_⟩
  by_contra h
  rw [Set.mem_ofPred_eq, neg ha hb (not_le.1 h)] at hL
  omega

lemma ech_nonneg (k : ℕ) : 0 ≤ ech a b k := by
  refine le_csInf (s := {L : ℝ | k < latticeCount a b L}) ⟨a * k, big ha hb k⟩ ?_
  intro L hL
  by_contra h
  rw [Set.mem_ofPred_eq, neg ha hb (not_le.1 h)] at hL
  omega

lemma lt_count {k : ℕ} {L : ℝ} (h : ech a b k < L) : k < latticeCount a b L := by
  obtain ⟨L', h1, h2⟩ := exists_lt_of_csInf_lt (s := {L : ℝ | k < latticeCount a b L}) ⟨a * k, big ha hb k⟩ h
  exact lt_of_lt_of_le h1 (mono ha hb h2.le)

lemma count_le {k : ℕ} {L : ℝ} (h : L < ech a b k) : latticeCount a b L ≤ k := by
  by_contra h1
  exact absurd (csInf_le (bdd ha hb k) (show L ∈ {L : ℝ | k < latticeCount a b L} from not_le.1 h1)) (not_le.2 h)

lemma ech_asym (hirr : Irrational (a / b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |2 * a * b * (k : ℝ) - ((ech a b k) ^ 2 + (a + b) * ech a b k)| ≤ ε * ech a b k + C := by
  obtain ⟨C, hC, h⟩ := asym ha hb hirr ε hε
  refine ⟨C, hC, fun k => ?_⟩
  have hc := ech_nonneg ha hb k
  set c := ech a b k with hcd
  have hab : 0 < 2 * a * b := by positivity
  rw [abs_le]
  constructor
  · rcases hc.eq_or_lt with h0 | h0
    · rw [← h0]; have : (0 : ℝ) ≤ 2 * a * b * k := by positivity
      simp only [mul_zero]; nlinarith
    · have hcont : Continuous (fun L : ℝ => L ^ 2 + (a + b) * L - (ε * L + C)) := by fun_prop
      have : c ^ 2 + (a + b) * c - (ε * c + C) ≤ 2 * a * b * k := by
        refine le_of_tendsto (hcont.continuousWithinAt (s := Set.Iio c) (x := c)).tendsto ?_
        filter_upwards [Ioo_mem_nhdsLT h0] with L hL
        have h1 := (abs_le.1 (h L hL.1.le)).1
        have h2 : (latticeCount a b L : ℝ) ≤ k := by exact_mod_cast count_le ha hb hL.2
        have h3 : 2 * a * b * (latticeCount a b L : ℝ) ≤ 2 * a * b * k := by gcongr
        linarith
      linarith
  · have hcont : Continuous (fun L : ℝ => L ^ 2 + (a + b) * L + (ε * L + C)) := by fun_prop
    have : 2 * a * b * k ≤ c ^ 2 + (a + b) * c + (ε * c + C) := by
      refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi c) (x := c)).tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with L hL
      have h1 := (abs_le.1 (h L (hc.trans (le_of_lt hL)))).2
      have h2 : (k : ℝ) ≤ latticeCount a b L := by exact_mod_cast (lt_count ha hb hL).le
      have h3 : 2 * a * b * (k : ℝ) ≤ 2 * a * b * (latticeCount a b L : ℝ) := by gcongr
      linarith
    linarith

lemma ech_tendsto (hirr : Irrational (a / b)) : Tendsto (ech a b) atTop atTop := by
  obtain ⟨C, hC, h⟩ := ech_asym ha hb hirr 1 one_pos
  have hab : 0 < 2 * a * b := by positivity
  rw [tendsto_atTop]
  intro R
  have h1 : Tendsto (fun k : ℕ => 2 * a * b * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hab
  filter_upwards [h1.eventually_gt_atTop ((|R|) ^ 2 + (a + b) * |R| + (|R| + C))] with k hk
  by_contra hcon
  have h2 := (abs_le.1 (h k)).2
  have hc := ech_nonneg ha hb k
  have h3 : ech a b k ≤ |R| := (not_le.1 hcon).le.trans (le_abs_self R)
  have h4 : (ech a b k) ^ 2 ≤ |R| ^ 2 := by gcongr
  have h5 : (a + b) * ech a b k ≤ (a + b) * |R| := by gcongr
  linarith

lemma two_sqrt (k : ℕ) : 2 * Real.sqrt (vol a b * k) = Real.sqrt (2 * a * b * k) := by
  rw [show 2 * a * b * (k : ℝ) = 2 ^ 2 * (vol a b * k) by rw [vol]; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]

lemma lim (hirr : Irrational (a / b)) : Tendsto (err a b) atTop (𝓝 (-(1 / 2) * ruelle a b)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨C, hC, h⟩ := ech_asym ha hb hirr (ε / 2) (by positivity)
  have hev := (ech_tendsto ha hb hirr).eventually_gt_atTop (((a + b) ^ 2 / 4 + C) / (ε / 2))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk.le
  have h2 := abs_le.1 (h k)
  set c := ech a b k with hcd
  have hc : 0 < c := lt_of_le_of_lt (by positivity) h1
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [Real.dist_eq, err, two_sqrt ha hb, ruelle, ← hcd]
  set R := Real.sqrt (2 * a * b * k) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 2 * a * b * k := Real.sq_sqrt (by positivity)
  have key : (c + (a + b) / 2 - R) * (c + (a + b) / 2 + R) = (a + b) ^ 2 / 4 -
      (2 * a * b * k - (c ^ 2 + (a + b) * c)) := by rw [← hR2]; ring
  have hpos : c < c + (a + b) / 2 + R := by linarith
  have h3 : |c + (a + b) / 2 - R| * (c + (a + b) / 2 + R) ≤ (a + b) ^ 2 / 4 + (ε / 2 * c + C) := by
    have e0 : |c + (a + b) / 2 - R| * (c + (a + b) / 2 + R) =
        |(c + (a + b) / 2 - R) * (c + (a + b) / 2 + R)| := by rw [abs_mul, abs_of_pos (hc.trans hpos)]
    rw [e0, key]
    rw [abs_le]
    have : 0 ≤ (a + b) ^ 2 / 4 := by positivity
    constructor <;> linarith [h2.1, h2.2]
  rw [show c - R - -(1 / 2) * (a + b) = c + (a + b) / 2 - R by ring]
  by_contra hcon
  have h4 : ε * c ≤ |c + (a + b) / 2 - R| * (c + (a + b) / 2 + R) :=
    mul_le_mul (not_lt.1 hcon) hpos.le hc.le (abs_nonneg _)
  nlinarith

lemma rat_div (hr : ¬ Irrational (a / b)) : ∃ u : ℝ, 0 < u ∧ ∀ k, ∃ z : ℤ, ech a b k = u * z := by
  rw [irrational_iff_ne_rational] at hr
  push_neg at hr
  obtain ⟨p, q, hq0, hpq⟩ := hr
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  refine ⟨b / |(q : ℝ)|, by positivity, fun k => ?_⟩
  obtain ⟨p', q', hq', h'⟩ : ∃ p' q' : ℤ, 0 < (q' : ℝ) ∧ |(q : ℝ)| = q' ∧ a / b = p' / q' := by
    rcases lt_or_gt_of_ne hq with h | h
    · exact ⟨-p, -q, by push_cast; linarith, by rw [abs_of_neg h]; push_cast; rfl, by push_cast; rw [hpq, neg_div_neg_eq]⟩
    · exact ⟨p, q, h, abs_of_pos h, hpq⟩
  obtain ⟨h1, h2⟩ := h'
  rw [h1]
  set u := b / (q' : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hb' : b = u * q' := by rw [hu]; field_simp
  have ha' : a = u * p' := by rw [hu]; field_simp; field_simp at h2; linarith
  have hfl : ∀ L : ℝ, latticeCount a b L = latticeCount a b (u * ⌊L / u⌋) := by
    intro L
    unfold latticeCount
    congr 1
    ext ⟨m, n⟩
    simp only [Set.mem_ofPred_eq]
    have e : a * m + b * n = u * ((p' * m + q' * n : ℤ) : ℝ) := by
      push_cast; rw [ha', hb']; ring
    rw [e, mul_le_mul_iff_right₀ hu0, Int.cast_le, Int.le_floor, le_div_iff₀ hu0, mul_comm]
  refine ⟨⌊ech a b k / u⌋, ?_⟩
  have hge : u * ⌊ech a b k / u⌋ ≤ ech a b k := by
    have := Int.floor_le (ech a b k / u)
    rw [le_div_iff₀ hu0] at this; linarith
  refine le_antisymm ?_ hge
  -- a point slightly above the infimum has the same floor
  have hlt : ech a b k < u * (⌊ech a b k / u⌋ + 1) := by
    have := Int.lt_floor_add_one (ech a b k / u)
    rw [div_lt_iff₀ hu0] at this; linarith
  obtain ⟨L, hL1, hL2⟩ := exists_between hlt
  have h3 := lt_count ha hb hL1
  have h4 : ⌊L / u⌋ = ⌊ech a b k / u⌋ := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hu0]; linarith
    · rw [div_lt_iff₀ hu0]; linarith
  rw [hfl, h4] at h3
  exact csInf_le (bdd ha hb k) h3

lemma rat_div_tendsto (hr : ¬ Irrational (a / b)) (l : ℝ) : ¬ Tendsto (err a b) atTop (𝓝 l) := by
  intro h
  obtain ⟨u, hu, hz⟩ := rat_div ha hb hr
  have hab : 0 < 2 * a * b := by positivity
  have hsq : Tendsto (fun k : ℕ => 2 * Real.sqrt (vol a b * k)) atTop atTop := by
    simp_rw [two_sqrt ha hb]
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hab)
  have hdiff : Tendsto (fun k : ℕ => Real.sqrt (2 * a * b * (k + 1 : ℕ)) - Real.sqrt (2 * a * b * k))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 2 * a * b * (2 * Real.sqrt (vol a b * k))⁻¹) atTop (𝓝 0) := by
      simpa using hsq.inv_tendsto_atTop.const_mul (2 * a * b)
    refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ h1
    · rw [sub_nonneg]; apply Real.sqrt_le_sqrt; push_cast; nlinarith
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [two_sqrt ha hb]
      have hp : 0 < Real.sqrt (2 * a * b * k) := Real.sqrt_pos.2 (by positivity)
      rw [← div_eq_mul_inv, le_div_iff₀ hp]
      have e1 : Real.sqrt (2 * a * b * k) ^ 2 = 2 * a * b * k := Real.sq_sqrt (by positivity)
      have e2 : Real.sqrt (2 * a * b * (k + 1 : ℕ)) ^ 2 = 2 * a * b * (k + 1 : ℕ) := Real.sq_sqrt (by positivity)
      have e3 : Real.sqrt (2 * a * b * k) ≤ Real.sqrt (2 * a * b * (k + 1 : ℕ)) := by
        apply Real.sqrt_le_sqrt; push_cast; nlinarith
      push_cast at e2
      push_cast at e3
      push_cast
      nlinarith
  have h2 : Tendsto (fun k : ℕ => ech a b (k + 1) - ech a b k) atTop (𝓝 0) := by
    have h3 := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add hdiff
    simp only [sub_self, add_zero] at h3
    refine h3.congr (fun k => ?_)
    simp only [Function.comp, err, two_sqrt ha hb]; ring
  obtain ⟨N, hN⟩ := ((Metric.tendsto_atTop.1 h2) u hu)
  have hstep : ∀ k ≥ N, ech a b (k + 1) = ech a b k := by
    intro k hk
    have h4 := hN k hk
    obtain ⟨z, hz1⟩ := hz k
    obtain ⟨w, hw1⟩ := hz (k + 1)
    rw [Real.dist_eq, sub_zero, hz1, hw1, ← mul_sub, abs_mul, abs_of_pos hu] at h4
    have h5 : |(w : ℝ) - z| < 1 := by
      by_contra hc; nlinarith [not_lt.1 hc]
    have h6 : |w - z| < 1 := by exact_mod_cast h5
    rw [Int.abs_lt_one_iff] at h6
    rw [hz1, hw1, show w = z by omega]
  have hconst : ∀ k ≥ N, ech a b k = ech a b N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hstep k hk, ih]
  have hbot : Tendsto (err a b) atTop atBot := by
    have : Tendsto (fun k : ℕ => ech a b N - 2 * Real.sqrt (vol a b * k)) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hsq)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [err, hconst k hk]
  exact not_tendsto_nhds_of_tendsto_atBot hbot l h

end count
end EchEll

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260_c2.main := by
  intro a b ha hb
  refine ⟨EchEll.lim ha hb, ⟨?_, fun h => ⟨_, EchEll.lim ha hb h⟩⟩⟩
  rintro ⟨l, hl⟩
  by_contra h
  exact EchEll.rat_div_tendsto ha hb h l hl

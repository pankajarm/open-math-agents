import OMAStatements.S_mo_98736
import Mathlib

namespace OMA.P98736

noncomputable def g (α : ℝ) (n : ℕ) : ℝ := Int.fract ((n : ℝ) * α)

noncomputable def C (α : ℝ) (N : ℕ) (y : ℝ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => g α n < y)).card

noncomputable def cnt (α : ℝ) (N : ℕ) (x y : ℝ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => x ≤ g α n ∧ g α n < y)).card

theorem g_nonneg (α : ℝ) (n : ℕ) : 0 ≤ g α n := Int.fract_nonneg _
theorem g_lt_one (α : ℝ) (n : ℕ) : g α n < 1 := Int.fract_lt_one _

theorem C_add (α : ℝ) (N : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    C α N y = C α N x + cnt α N x y := by
  unfold C cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union]; constructor
    · rintro ⟨h1, h2⟩
      by_cases h : g α n < x
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, not_lt.mp h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, lt_of_lt_of_le h2 hxy⟩
      · exact ⟨h1, h3⟩
  · rw [Finset.disjoint_filter]; intro n _ h1 h2; linarith [h2.1]

theorem C_mono (α : ℝ) (N : ℕ) {x y : ℝ} (hxy : x ≤ y) : C α N x ≤ C α N y := by
  rw [C_add α N hxy]; omega

theorem C_zero (α : ℝ) (N : ℕ) : C α N 0 = 0 := by
  unfold C
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _; exact not_lt.mpr (g_nonneg α n)

theorem C_big (α : ℝ) (N : ℕ) {y : ℝ} (hy : 1 ≤ y) : C α N y = N := by
  unfold C
  rw [Finset.filter_true_of_mem (fun n _ => lt_of_lt_of_le (g_lt_one α n) hy)]
  simp

theorem g_add (α : ℝ) (m q : ℕ) :
    g α (m + q) = g α m + g α q ∨ g α (m + q) = g α m + g α q - 1 := by
  unfold g
  obtain ⟨z, hz⟩ := Int.fract_add ((m:ℝ) * α) ((q:ℝ) * α)
  have e : ((m + q : ℕ) : ℝ) * α = (m:ℝ) * α + (q:ℝ) * α := by push_cast; ring
  rw [e]
  have h1 := Int.fract_nonneg ((m:ℝ)*α + (q:ℝ)*α)
  have h2 := Int.fract_lt_one ((m:ℝ)*α + (q:ℝ)*α)
  have h3 := Int.fract_nonneg ((m:ℝ)*α)
  have h4 := Int.fract_lt_one ((m:ℝ)*α)
  have h5 := Int.fract_nonneg ((q:ℝ)*α)
  have h6 := Int.fract_lt_one ((q:ℝ)*α)
  have a : -2 < z := by
    have : (-2:ℝ) < z := by linarith
    exact_mod_cast this
  have b : z < 1 := by
    have : (z:ℝ) < 1 := by linarith
    exact_mod_cast this
  have : z = 0 ∨ z = -1 := by omega
  rcases this with rfl | rfl
  · left; push_cast at hz; linarith
  · right; push_cast at hz; linarith

theorem L1 (α : ℝ) (N q : ℕ) {x y : ℝ} (hx : 0 ≤ x) :
    cnt α N (x + g α q) (y + g α q) ≤ cnt α N x y + q := by
  unfold cnt
  calc _ ≤ (Finset.Icc 1 q ∪ ((Finset.Icc 1 N).filter
            (fun n => x ≤ g α n ∧ g α n < y)).image (· + q)).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
        by_cases hnq : n ≤ q
        · left; exact ⟨hn.1.1, hnq⟩
        · right
          refine ⟨n - q, ?_, by omega⟩
          have e : n - q + q = n := by omega
          have hg := g_add α (n - q) q
          rw [e] at hg
          have h0 := g_lt_one α (n - q)
          refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> rcases hg with hg | hg <;> linarith
    _ ≤ (Finset.Icc 1 q).card + (((Finset.Icc 1 N).filter
            (fun n => x ≤ g α n ∧ g α n < y)).image (· + q)).card := Finset.card_union_le _ _
    _ ≤ q + ((Finset.Icc 1 N).filter (fun n => x ≤ g α n ∧ g α n < y)).card := by
        rw [Nat.card_Icc]; have := Finset.card_image_le (s := (Finset.Icc 1 N).filter
            (fun n => x ≤ g α n ∧ g α n < y)) (f := (· + q)); omega
    _ = _ := by ring

theorem L2 (α : ℝ) (N q : ℕ) {x y : ℝ} (hy : y + g α q ≤ 1) :
    cnt α N x y ≤ cnt α N (x + g α q) (y + g α q) + q := by
  unfold cnt
  calc _ ≤ (Finset.Icc (N + 1 - q) N ∪ ((Finset.Icc 1 N).filter
            (fun n => x + g α q ≤ g α n ∧ g α n < y + g α q)).image (· - q)).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
        by_cases hmq : N + 1 - q ≤ m
        · left; exact ⟨hmq, hm.1.2⟩
        · right
          refine ⟨m + q, ?_, by omega⟩
          have hg := g_add α m q
          have h0 := g_nonneg α (m + q)
          refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> rcases hg with hg | hg <;> linarith
    _ ≤ (Finset.Icc (N + 1 - q) N).card + (((Finset.Icc 1 N).filter
            (fun n => x + g α q ≤ g α n ∧ g α n < y + g α q)).image (· - q)).card :=
        Finset.card_union_le _ _
    _ ≤ _ := by
        rw [Nat.card_Icc]; have := Finset.card_image_le (s := (Finset.Icc 1 N).filter
            (fun n => x + g α q ≤ g α n ∧ g α n < y + g α q)) (f := (· - q)); omega

noncomputable def F (α : ℝ) (N q k : ℕ) : ℕ :=
  cnt α N ((k:ℝ) * g α q) ((k:ℝ) * g α q + g α q)

theorem Fup (α : ℝ) (N q : ℕ) : ∀ k : ℕ, (F α N q k : ℝ) ≤ F α N q 0 + k * q := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h := L1 α N q (x := (k:ℝ) * g α q) (y := (k:ℝ) * g α q + g α q)
      (mul_nonneg (Nat.cast_nonneg k) (g_nonneg α q))
    have e1 : ((k+1:ℕ):ℝ) * g α q = (k:ℝ) * g α q + g α q := by push_cast; ring
    have e2 : F α N q (k+1) = cnt α N ((k:ℝ) * g α q + g α q)
        ((k:ℝ) * g α q + g α q + g α q) := by
      unfold F; rw [e1]
    rw [e2]
    have h' : (cnt α N ((k:ℝ) * g α q + g α q) ((k:ℝ) * g α q + g α q + g α q) : ℝ)
        ≤ (F α N q k : ℝ) + q := by unfold F; exact_mod_cast h
    push_cast; linarith

theorem Fdown (α : ℝ) (N q : ℕ) : ∀ k : ℕ, ((k:ℝ) + 1) * g α q ≤ 1 →
    (F α N q 0 : ℝ) ≤ F α N q k + k * q := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hb := g_nonneg α q
    have hk' : ((k:ℝ) + 1) * g α q ≤ 1 := by push_cast at hk; nlinarith
    have h := L2 α N q (x := (k:ℝ) * g α q) (y := (k:ℝ) * g α q + g α q)
      (by push_cast at hk; nlinarith)
    have e1 : ((k+1:ℕ):ℝ) * g α q = (k:ℝ) * g α q + g α q := by push_cast; ring
    have e2 : F α N q (k+1) = cnt α N ((k:ℝ) * g α q + g α q)
        ((k:ℝ) * g α q + g α q + g α q) := by
      unfold F; rw [e1]
    have h' : (F α N q k : ℝ) ≤ (F α N q (k+1) : ℝ) + q := by
      rw [e2]; unfold F; exact_mod_cast h
    have := ih hk'
    push_cast; linarith

theorem Cup (α : ℝ) (N q : ℕ) : ∀ k : ℕ,
    (C α N ((k:ℝ) * g α q) : ℝ) ≤ k * F α N q 0 + q * (k:ℝ)^2 := by
  intro k
  induction k with
  | zero => simp [C_zero]
  | succ k ih =>
    have hb := g_nonneg α q
    have e1 : ((k+1:ℕ):ℝ) * g α q = (k:ℝ) * g α q + g α q := by push_cast; ring
    rw [e1, C_add α N (x := (k:ℝ) * g α q) (by linarith)]
    have := Fup α N q k
    have hq : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hF : (F α N q k : ℝ) = (cnt α N ((k:ℝ) * g α q) ((k:ℝ) * g α q + g α q) : ℝ) := rfl
    push_cast; nlinarith

theorem Cdown (α : ℝ) (N q : ℕ) : ∀ k : ℕ, (k:ℝ) * g α q ≤ 1 →
    (k:ℝ) * F α N q 0 - q * (k:ℝ)^2 ≤ (C α N ((k:ℝ) * g α q) : ℝ) := by
  intro k
  induction k with
  | zero => intro _; simp [C_zero]
  | succ k ih =>
    intro hk
    have hb := g_nonneg α q
    have e1 : ((k+1:ℕ):ℝ) * g α q = (k:ℝ) * g α q + g α q := by push_cast; ring
    rw [e1] at hk ⊢
    rw [C_add α N (x := (k:ℝ) * g α q) (by linarith)]
    have := Fdown α N q k (by linarith)
    have := ih (by linarith)
    have hq : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hF : (F α N q k : ℝ) = (cnt α N ((k:ℝ) * g α q) ((k:ℝ) * g α q + g α q) : ℝ) := rfl
    push_cast; nlinarith

set_option maxHeartbeats 1600000 in
theorem bound (α : ℝ) (q : ℕ) (hq0 : 0 < g α q) (hq1 : g α q ≤ 1 / 2) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : ∃ K0 : ℝ, ∀ N : ℕ,
      |(C α N b : ℝ) - b * N| ≤ 4 * g α q * N + K0 := by
  set β := g α q with hβ
  set J := ⌊1 / β⌋₊ with hJ
  set m := ⌊b / β⌋₊ with hm
  have hJ1 : (J:ℝ) ≤ 1 / β := Nat.floor_le (by positivity)
  have hJ2 : 1 / β < (J:ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : (m:ℝ) ≤ b / β := Nat.floor_le (by positivity)
  have hm2 : b / β < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hmJ : m ≤ J := Nat.floor_le_floor (div_le_div_of_nonneg_right hb1 hq0.le)
  have hmJ' : (m:ℝ) ≤ J := by exact_mod_cast hmJ
  have hJ2' : 2 ≤ J := Nat.le_floor (by rw [le_div_iff₀ hq0]; push_cast; linarith)
  have hJpos : (1:ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  rw [le_div_iff₀ hq0] at hJ1 hm1
  rw [div_lt_iff₀ hq0] at hJ2 hm2
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hQ0 : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  refine ⟨3 * (q:ℝ) * ((J:ℝ) + 1)^2, fun N => ?_⟩
  set F0 : ℝ := (F α N q 0 : ℝ)
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  -- N bounds
  have A1 := Cup α N q (J + 1)
  rw [C_big α N (by push_cast; linarith)] at A1
  push_cast at A1
  have A2 := Cdown α N q J (by linarith)
  have A2' : (C α N ((J:ℝ) * β) : ℝ) ≤ N := by
    have := C_mono α N (x := (J:ℝ) * β) (y := 1) (by linarith)
    rw [C_big α N le_rfl] at this; exact_mod_cast this
  have B1 := Cup α N q (m + 1)
  have B1' : (C α N b : ℝ) ≤ C α N (((m + 1 : ℕ) : ℝ) * β) := by
    exact_mod_cast C_mono α N (by push_cast; linarith)
  push_cast at B1 B1'
  have B2 := Cdown α N q m (by linarith)
  have B2' : (C α N ((m:ℝ) * β) : ℝ) ≤ C α N b := by
    exact_mod_cast C_mono α N (by linarith)
  -- upper
  have U1 : ((m:ℝ) + 1) ≤ (b + 4 * β) * J := by
    have h1 : (b + 4 * β) * (1 - β) ≥ b + β := by nlinarith
    have h2 : (b + 4 * β) * ((J:ℝ) * β) ≥ (b + 4 * β) * (1 - β) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : ((m:ℝ) + 1) * β ≤ ((b + 4 * β) * J) * β := by nlinarith
    exact le_of_mul_le_mul_right h3 hq0
  have U2 : (J:ℝ) * F0 ≤ N + (q:ℝ) * (J:ℝ)^2 := by linarith
  have U3 : (J:ℝ) * (C α N b : ℝ) ≤ (J:ℝ) * ((b + 4 * β) * N + 3 * (q:ℝ) * ((J:ℝ) + 1)^2) := by
    have e1 : ((m:ℝ) + 1) * ((J:ℝ) * F0) ≤ ((m:ℝ) + 1) * (N + (q:ℝ) * (J:ℝ)^2) :=
      mul_le_mul_of_nonneg_left U2 (by linarith)
    have e2 : ((m:ℝ) + 1) * N ≤ (b + 4 * β) * J * N := mul_le_mul_of_nonneg_right U1 hN0
    have e3 : ((m:ℝ) + 1) * ((q:ℝ) * (J:ℝ)^2) ≤ ((J:ℝ) + 1) * ((q:ℝ) * (J:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e4 : (J:ℝ) * ((q:ℝ) * ((m:ℝ) + 1)^2) ≤ (J:ℝ) * ((q:ℝ) * ((J:ℝ) + 1)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ hQ0
      nlinarith
    have e5 : ((J:ℝ) + 1) * ((q:ℝ) * (J:ℝ)^2) ≤ (J:ℝ) * (2 * (q:ℝ) * ((J:ℝ) + 1)^2) := by
      have : (0:ℝ) ≤ (q:ℝ) * (J:ℝ) * ((J:ℝ) + 1) * ((J:ℝ) + 2) := by positivity
      nlinarith
    have e0 : (J:ℝ) * (C α N b : ℝ) ≤ (J:ℝ) * (((m:ℝ) + 1) * F0 + (q:ℝ) * ((m:ℝ) + 1)^2) :=
      mul_le_mul_of_nonneg_left (B1'.trans B1) (by linarith)
    linarith
  have U4 := le_of_mul_le_mul_left U3 (by linarith : (0:ℝ) < J)
  -- lower
  have L1' : (b - 2 * β) * ((J:ℝ) + 1) ≤ m := by
    by_cases hc : b - 2 * β ≤ 0
    · linarith [mul_nonneg (neg_nonneg.mpr hc) (by linarith : (0:ℝ) ≤ (J:ℝ) + 1)]
    · rw [not_le] at hc
      have h1 : (b - 2 * β) * (((J:ℝ) + 1) * β) ≤ (b - 2 * β) * (1 + β) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have h3 : ((b - 2 * β) * ((J:ℝ) + 1)) * β ≤ (m:ℝ) * β := by
        linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - b) hq0.le, sq_nonneg β]
      exact le_of_mul_le_mul_right h3 hq0
  have L2' : ((J:ℝ) + 1) * F0 ≥ N - (q:ℝ) * ((J:ℝ) + 1)^2 := by linarith
  have L3 : ((J:ℝ) + 1) * ((b - 2 * β) * N - 2 * (q:ℝ) * ((J:ℝ) + 1)^2) ≤ ((J:ℝ) + 1) * (C α N b : ℝ) := by
    have e1 : (m:ℝ) * (((J:ℝ) + 1) * F0) ≥ (m:ℝ) * (N - (q:ℝ) * ((J:ℝ) + 1)^2) :=
      mul_le_mul_of_nonneg_left L2' hm0
    have e2 : (m:ℝ) * N ≥ (b - 2 * β) * ((J:ℝ) + 1) * N := mul_le_mul_of_nonneg_right L1' hN0
    have e3 : (m:ℝ) * ((q:ℝ) * ((J:ℝ) + 1)^2) ≤ ((J:ℝ) + 1) * ((q:ℝ) * ((J:ℝ) + 1)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e4 : ((J:ℝ) + 1) * ((q:ℝ) * (m:ℝ)^2) ≤ ((J:ℝ) + 1) * ((q:ℝ) * ((J:ℝ) + 1)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ hQ0
      nlinarith
    have e0 : ((J:ℝ) + 1) * ((m:ℝ) * F0 - (q:ℝ) * (m:ℝ)^2) ≤ ((J:ℝ) + 1) * (C α N b : ℝ) :=
      mul_le_mul_of_nonneg_left (B2.trans B2') (by linarith)
    linarith
  have L4 := le_of_mul_le_mul_left L3 (by linarith : (0:ℝ) < (J:ℝ) + 1)
  have hβN : 0 ≤ β * N := mul_nonneg hq0.le hN0
  rw [abs_le]
  constructor
  · linarith
  · linarith

theorem g_ne_zero (α : ℝ) (hα : Irrational α) {q : ℕ} (hq : q ≠ 0) : g α q ≠ 0 := by
  unfold g
  intro h
  rw [Int.fract, sub_eq_zero] at h
  exact (hα.natCast_mul hq).ne_int _ h

theorem exists_small (α : ℝ) (hα : Irrational α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < g α q ∧ g α q < δ := by
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
  set n : ℕ := ⌈1 / δ'⌉₊ + 1 with hn
  have hn0 : 0 < n := by omega
  have hn1 : 1 / (n + 1 : ℝ) < δ' := by
    have h1 : 1 / δ' ≤ (⌈1 / δ'⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ'0] at h1
    have : (n:ℝ) = (⌈1 / δ'⌉₊ : ℝ) + 1 := by rw [hn]; push_cast; ring
    nlinarith
  obtain ⟨j, k, hk0, _, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hn0
  lift k to ℕ using hk0.le
  have hk0' : k ≠ 0 := by omega
  push_cast at hjk
  set d := (k:ℝ) * α - j with hd
  have hdδ : |d| < δ' := lt_of_le_of_lt hjk hn1
  have hd0 : d ≠ 0 := by
    intro h0
    apply (hα.natCast_mul hk0').ne_int j
    linarith
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · rw [abs_of_neg hneg] at hdδ
    set m := ⌊1 / (-d)⌋₊ with hm
    have hpd : 0 < -d := by linarith
    have hm1 : (m:ℝ) ≤ 1 / (-d) := Nat.floor_le (by positivity)
    have hm2 : 1 / (-d) < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hpd] at hm1
    rw [div_lt_iff₀ hpd] at hm2
    have hm3 : 1 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hpd]; push_cast; linarith)
    have hm3' : (1:ℝ) ≤ m := by exact_mod_cast hm3
    refine ⟨m * k, ?_, ?_⟩
    · exact lt_of_le_of_ne (g_nonneg α _) (Ne.symm (g_ne_zero α hα (by positivity)))
    · have e : g α (m * k) = 1 + m * d := by
        unfold g
        rw [Int.fract_eq_iff]
        refine ⟨by nlinarith, by nlinarith, m * j - 1, ?_⟩
        rw [hd]; push_cast; ring
      rw [e]; nlinarith
  · rw [abs_of_pos hpos] at hdδ
    refine ⟨k, ?_, ?_⟩
    · exact lt_of_le_of_ne (g_nonneg α _) (Ne.symm (g_ne_zero α hα hk0'))
    · have e : g α k = d := by
        unfold g
        rw [Int.fract_eq_iff]
        exact ⟨hpos.le, by linarith, j, by rw [hd]; ring⟩
      rw [e]; linarith

theorem equi (α : ℝ) (hα : Irrational α) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Filter.Tendsto (fun N : ℕ => (C α N b : ℝ) / N) Filter.atTop (nhds b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq0, hq1⟩ := exists_small α hα (lt_min (by norm_num : (0:ℝ) < 1/2) (by positivity : 0 < ε / 8))
  obtain ⟨K0, hK⟩ := bound α q hq0 ((le_of_lt hq1).trans (min_le_left _ _)) hb0 hb1
  have hq2 : g α q < ε / 8 := lt_of_lt_of_le hq1 (min_le_right _ _)
  refine ⟨⌈2 * max K0 0 / ε⌉₊ + 1, fun N hN => ?_⟩
  have hN1 : (⌈2 * max K0 0 / ε⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hN2 : 2 * max K0 0 / ε ≤ (⌈2 * max K0 0 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hNpos : (0:ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * max K0 0 / ε⌉₊]
  have hK0 : K0 < ε / 2 * N := by
    rw [div_le_iff₀ hε] at hN2
    nlinarith [le_max_left K0 0, le_max_right K0 0]
  have := hK N
  rw [Real.dist_eq, show (C α N b : ℝ) / N - b = ((C α N b : ℝ) - b * N) / N by
    field_simp, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  nlinarith

theorem fract_shift (α : ℝ) (n r j : ℕ) :
    g α (n + j * r) = g α n + j * g α r - ⌊g α n + j * g α r⌋ := by
  rw [g, Int.fract_eq_iff]
  refine ⟨?_, ?_, ⌊(n:ℝ) * α⌋ + j * ⌊(r:ℝ) * α⌋ + ⌊g α n + j * g α r⌋, ?_⟩
  · have := Int.fract_nonneg (g α n + j * g α r); rw [Int.fract] at this; exact this
  · have := Int.fract_lt_one (g α n + j * g α r); rw [Int.fract] at this; exact this
  · unfold g; simp only [Int.fract]; push_cast; ring

theorem key (n r : ℕ) (hn : 1 ≤ n) :
    OMA.S_mo_98736.thirdDifference n r = 0 ↔
      (g (Real.sqrt 3) n < max 0 (1 - 3 * g (Real.sqrt 3) r) ∨
        ¬ g (Real.sqrt 3) n < min 1 (3 - 3 * g (Real.sqrt 3) r)) := by
  have hfl : ∀ m : ℕ, (⌊(m:ℝ) * Real.sqrt 3⌋ : ℝ) = m * Real.sqrt 3 - g (Real.sqrt 3) m := by
    intro m; unfold g; rw [Int.fract]; ring
  have h1 := fract_shift (Real.sqrt 3) n r 1
  have h2 := fract_shift (Real.sqrt 3) n r 2
  have h3 := fract_shift (Real.sqrt 3) n r 3
  simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  set f := g (Real.sqrt 3) n with hf
  set s := g (Real.sqrt 3) r with hs
  set c1 := ⌊f + s⌋ with hc1
  set c2 := ⌊f + 2 * s⌋ with hc2
  set c3 := ⌊f + 3 * s⌋ with hc3
  have hTD : OMA.S_mo_98736.thirdDifference n r = -(Real.sqrt 2) *
      (((3 * ((n:ℤ) + r) * c1 - 3 * ((n:ℤ) + 2 * r) * c2 + ((n:ℤ) + 3 * r) * c3 : ℤ)) : ℝ) := by
    unfold OMA.S_mo_98736.thirdDifference OMA.S_mo_98736.sequence
    rw [hfl, hfl, hfl, hfl, h1, h2, h3]
    push_cast; ring
  have hf0 : 0 ≤ f := g_nonneg _ _
  have hf1 : f < 1 := g_lt_one _ _
  have hs0 : 0 ≤ s := g_nonneg _ _
  have hs1 : s < 1 := g_lt_one _ _
  have a1 := Int.floor_le (f + s)
  have b1 := Int.lt_floor_add_one (f + s)
  have a2 := Int.floor_le (f + 2 * s)
  have b2 := Int.lt_floor_add_one (f + 2 * s)
  have a3 := Int.floor_le (f + 3 * s)
  have b3 := Int.lt_floor_add_one (f + 3 * s)
  rw [← hc1] at a1 b1
  rw [← hc2] at a2 b2
  rw [← hc3] at a3 b3
  have i1 : 0 ≤ c1 := by
    have : (-1:ℝ) < c1 := by linarith
    have : (-1:ℤ) < c1 := by exact_mod_cast this
    omega
  have i2 : c1 ≤ 1 := by
    have : (c1:ℝ) < 2 := by linarith
    have : c1 < 2 := by exact_mod_cast this
    omega
  have i3 : c1 ≤ c2 := by
    have : (c1:ℝ) - 1 < c2 := by linarith
    have : c1 - 1 < c2 := by exact_mod_cast this
    omega
  have i4 : c2 ≤ c1 + 1 := by
    have : (c2:ℝ) < c1 + 2 := by linarith
    have : c2 < c1 + 2 := by exact_mod_cast this
    omega
  have i5 : c2 ≤ c3 := by
    have : (c2:ℝ) - 1 < c3 := by linarith
    have : c2 - 1 < c3 := by exact_mod_cast this
    omega
  have i6 : c3 ≤ c2 + 1 := by
    have : (c3:ℝ) < c2 + 2 := by linarith
    have : c3 < c2 + 2 := by exact_mod_cast this
    omega
  have hE : (3 * ((n:ℤ) + r) * c1 - 3 * ((n:ℤ) + 2 * r) * c2 + ((n:ℤ) + 3 * r) * c3 = 0) ↔
      (c3 = 0 ∨ c3 = 3) := by
    have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
    have hr' : (0:ℤ) ≤ r := Int.natCast_nonneg r
    rcases (by omega : c1 = 0 ∨ c1 = 1) with e1 | e1 <;>
    rcases (by omega : c2 = c1 ∨ c2 = c1 + 1) with e2 | e2 <;>
    rcases (by omega : c3 = c2 ∨ c3 = c2 + 1) with e3 | e3 <;>
    · rw [e3, e2, e1]; constructor <;> intro h <;> ring_nf at h ⊢ <;> first | omega | simp
  have hG : (f < max 0 (1 - 3 * s) ∨ ¬ f < min 1 (3 - 3 * s)) ↔ (c3 = 0 ∨ c3 = 3) := by
    rw [lt_max_iff, not_lt, min_le_iff]
    constructor
    · rintro ((h | h) | (h | h))
      · linarith
      · left
        have : (c3:ℝ) < 1 := by linarith
        have : c3 < 1 := by exact_mod_cast this
        have : (-1:ℝ) < c3 := by linarith
        have : (-1:ℤ) < c3 := by exact_mod_cast this
        omega
      · linarith
      · right
        have : (2:ℝ) < c3 := by linarith
        have : (2:ℤ) < c3 := by exact_mod_cast this
        have : (c3:ℝ) < 4 := by linarith
        have : c3 < 4 := by exact_mod_cast this
        omega
    · rintro (h | h)
      · left; right
        have : (c3:ℝ) = 0 := by exact_mod_cast h
        linarith
      · right; right
        have : (c3:ℝ) = 3 := by exact_mod_cast h
        linarith
  rw [hTD, hG, ← hE, mul_eq_zero, Int.cast_eq_zero]
  have : Real.sqrt 2 ≠ 0 := by positivity
  simp [this]

end OMA.P98736

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := by
  intro r hr s
  have hirr : Irrational (Real.sqrt 3) := by
    have := Nat.prime_three.irrational_sqrt; simpa using this
  have hs : s = OMA.P98736.g (Real.sqrt 3) r := rfl
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  set b1 := max 0 (1 - 3 * s) with hb1
  set b2 := min 1 (3 - 3 * s) with hb2
  have hb10 : 0 ≤ b1 := le_max_left _ _
  have hb11 : b1 ≤ 1 := max_le (by norm_num) (by linarith)
  have hb20 : 0 ≤ b2 := le_min (by norm_num) (by linarith)
  have hb21 : b2 ≤ 1 := min_le_left _ _
  have hb12 : b1 ≤ b2 := max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
  have htarget : b1 + max 0 (3 * s - 2) = 1 + b1 - b2 := by
    have : 1 - b2 = max 0 (3 * s - 2) := by
      rw [hb2]; rcases le_total 1 (3 - 3 * s) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    linarith
  rw [htarget]
  have hcount : ∀ N : ℕ, OMA.S_mo_98736.proportion r N =
      ((N:ℝ) + OMA.P98736.C (Real.sqrt 3) N b1 - OMA.P98736.C (Real.sqrt 3) N b2) / N := by
    intro N
    unfold OMA.S_mo_98736.proportion
    congr 1
    rw [Finset.filter_congr (q := fun n => ¬ (b1 ≤ OMA.P98736.g (Real.sqrt 3) n ∧
        OMA.P98736.g (Real.sqrt 3) n < b2)) (fun n hn => by
      rw [Finset.mem_Icc] at hn
      rw [OMA.P98736.key n r hn.1, not_and_or, not_le]
      rfl)]
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (fun n => b1 ≤ OMA.P98736.g (Real.sqrt 3) n ∧ OMA.P98736.g (Real.sqrt 3) n < b2)
    have hC := OMA.P98736.C_add (Real.sqrt 3) N hb12
    unfold OMA.P98736.cnt at hC
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    have : (((Finset.Icc 1 N).filter (fun n => ¬ (b1 ≤ OMA.P98736.g (Real.sqrt 3) n ∧
        OMA.P98736.g (Real.sqrt 3) n < b2))).card : ℝ) + (OMA.P98736.C (Real.sqrt 3) N b2 : ℝ)
        = N + OMA.P98736.C (Real.sqrt 3) N b1 := by
      have : ((Finset.Icc 1 N).filter (fun n => ¬ (b1 ≤ OMA.P98736.g (Real.sqrt 3) n ∧
        OMA.P98736.g (Real.sqrt 3) n < b2))).card + OMA.P98736.C (Real.sqrt 3) N b2
        = N + OMA.P98736.C (Real.sqrt 3) N b1 := by
        convert (congrArg (· + OMA.P98736.C (Real.sqrt 3) N b1) hc).symm.symm using 1 <;> omega
      exact_mod_cast this
    convert (eq_sub_of_add_eq this) using 2
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).add
    (OMA.P98736.equi (Real.sqrt 3) hirr hb10 hb11) |>.sub
    (OMA.P98736.equi (Real.sqrt 3) hirr hb20 hb21)
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  rw [hcount N]
  have : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp


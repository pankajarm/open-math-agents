import OMAStatements.S_mo_128796_c2
import Mathlib

open OMA.S_mo_128796_c2 Set Metric
open scoped BoundedContinuousFunction NNReal

namespace Planets

/-- The comparison series. -/
noncomputable def z (n : ℤ) : ℝ := 1 / (n : ℝ) ^ 2

lemma z_summable : Summable z := Real.summable_one_div_int_pow.2 (by norm_num)

lemma z_nonneg (n : ℤ) : 0 ≤ z n := by unfold z; positivity

noncomputable def Z : ℝ := ∑' n, z n

lemma Z_nonneg : 0 ≤ Z := tsum_nonneg z_nonneg

lemma z_shift (i : ℤ) : Summable (fun j => z (j - i)) ∧ ∑' j, z (j - i) = Z :=
  ⟨z_summable.comp_injective (i := fun j => j - i) (sub_left_injective (b := i)), (Equiv.subRight i).tsum_eq z⟩

/-- All planets are close to their starting points. -/
def Near (ε : ℝ) (x : ℤ → ℝ) : Prop := ∀ i, |x i - start ε i| ≤ (1 - ε) / 4

variable {ε : ℝ}

lemma start_gap (h0 : 0 < ε) {i j : ℤ} (hij : i < j) : (j - i : ℝ) - ε ≤ start ε j - start ε i := by
  unfold start
  split_ifs with h1 h2 h2
  · omega
  · subst h1; push_cast; linarith
  · subst h2; push_cast; linarith
  · linarith

lemma gap (h0 : 0 < ε) (h1 : ε < 1 / 2) {x : ℤ → ℝ} (hx : Near ε x) {i j : ℤ} (hij : i < j) :
    (1 - ε) / 2 * (j - i : ℝ) ≤ x j - x i := by
  have h2 := start_gap h0 hij
  have h3 := abs_le.1 (hx i)
  have h4 := abs_le.1 (hx j)
  have h5 : (1 : ℝ) ≤ j - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  nlinarith

lemma near_strictMono (h0 : 0 < ε) (h1 : ε < 1 / 2) {x : ℤ → ℝ} (hx : Near ε x) : StrictMono x := by
  intro i j hij
  have h2 := gap h0 h1 hx hij
  have h3 : (0 : ℝ) < j - i := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  have : 0 < (1 - ε) / 2 * (j - i : ℝ) := by apply mul_pos <;> linarith
  linarith

lemma phi_pos {s : ℝ} (hs : 0 < s) : s / |s| ^ 3 = 1 / s ^ 2 := by
  rw [abs_of_pos hs]; field_simp

lemma phi_neg {s : ℝ} (hs : 0 < s) : (-s) / |(-s)| ^ 3 = -(1 / s ^ 2) := by
  rw [abs_neg, abs_of_pos hs]; field_simp

lemma inv_sq_lip {a s r : ℝ} (ha : 0 < a) (hs : a ≤ s) (hr : a ≤ r) :
    |1 / s ^ 2 - 1 / r ^ 2| ≤ 2 / a ^ 3 * |s - r| := by
  have hs0 : 0 < s := ha.trans_le hs
  have hr0 : 0 < r := ha.trans_le hr
  have h1 : 1 / s ^ 2 - 1 / r ^ 2 = -(s - r) * (1 / (s * r ^ 2) + 1 / (s ^ 2 * r)) := by
    field_simp; ring
  rw [h1, abs_mul, abs_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_pos (by positivity)]
  have h2 : 1 / (s * r ^ 2) ≤ 1 / a ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc a ^ 3 = a * a ^ 2 := by ring
      _ ≤ s * r ^ 2 := by gcongr
  have h3 : 1 / (s ^ 2 * r) ≤ 1 / a ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc a ^ 3 = a ^ 2 * a := by ring
      _ ≤ s ^ 2 * r := by gcongr
  calc _ ≤ 1 / a ^ 3 + 1 / a ^ 3 := add_le_add h2 h3
    _ = 2 / a ^ 3 := by ring

lemma pull_lt {x : ℤ → ℝ} {i j : ℤ} (h : i < j) (hx : x i < x j) : pull x i j = 1 / (x j - x i) ^ 2 := by
  rw [pull, if_neg h.ne', phi_pos (by linarith)]

lemma pull_gt {x : ℤ → ℝ} {i j : ℤ} (h : j < i) (hx : x j < x i) : pull x i j = -(1 / (x i - x j) ^ 2) := by
  rw [pull, if_neg h.ne, ← phi_neg (by linarith), neg_sub]

lemma one_le_cast {i j : ℤ} (h : i < j) : (1 : ℝ) ≤ j - i := by
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith

lemma z_swap (i j : ℤ) : z (j - i) = z (i - j) := by
  unfold z; push_cast; ring_nf

lemma pair_bound (h1 : ε < 1 / 2) {s : ℝ} {i j : ℤ} (hij : i < j)
    (hs : (1 - ε) / 2 * (j - i : ℝ) ≤ s) : 1 / s ^ 2 ≤ 1 / ((1 - ε) / 2) ^ 2 * z (j - i) := by
  have hn := one_le_cast hij
  have hc : 0 < (1 - ε) / 2 := by linarith
  have h2 : 1 / ((1 - ε) / 2) ^ 2 * z (j - i) = 1 / ((1 - ε) / 2 * (j - i : ℝ)) ^ 2 := by
    unfold z; push_cast; rw [mul_pow]; field_simp
  rw [h2]
  apply one_div_le_one_div_of_le
  · have : 0 < (1 - ε) / 2 * (j - i : ℝ) := by apply mul_pos <;> linarith
    positivity
  · have : 0 ≤ (1 - ε) / 2 * (j - i : ℝ) := by apply mul_nonneg <;> linarith
    gcongr

lemma pull_bound (h0 : 0 < ε) (h1 : ε < 1 / 2) {x : ℤ → ℝ} (hx : Near ε x) (i j : ℤ) :
    |pull x i j| ≤ 1 / ((1 - ε) / 2) ^ 2 * z (j - i) := by
  have hm := near_strictMono h0 h1 hx
  rcases lt_trichotomy i j with h | h | h
  · rw [pull_lt h (hm h), abs_of_nonneg (by positivity)]
    exact pair_bound h1 h (gap h0 h1 hx h)
  · rw [pull, if_pos h.symm, abs_zero]
    exact mul_nonneg (by positivity) (z_nonneg _)
  · rw [pull_gt h (hm h), abs_neg, abs_of_nonneg (by positivity), z_swap]
    exact pair_bound h1 h (gap h0 h1 hx h)

lemma pair_lip (h1 : ε < 1 / 2) {s r D : ℝ} {i j : ℤ} (hij : i < j)
    (hs : (1 - ε) / 2 * (j - i : ℝ) ≤ s) (hr : (1 - ε) / 2 * (j - i : ℝ) ≤ r) (hD : |s - r| ≤ 2 * D) :
    |1 / s ^ 2 - 1 / r ^ 2| ≤ 4 / ((1 - ε) / 2) ^ 3 * D * z (j - i) := by
  have hn := one_le_cast hij
  have hc : 0 < (1 - ε) / 2 := by linarith
  have ha : 0 < (1 - ε) / 2 * (j - i : ℝ) := by apply mul_pos <;> linarith
  have hD0 : 0 ≤ D := by have := abs_nonneg (s - r); linarith
  refine (inv_sq_lip ha hs hr).trans ?_
  have h2 : 2 / ((1 - ε) / 2 * (j - i : ℝ)) ^ 3 ≤ 2 / ((1 - ε) / 2) ^ 3 * z (j - i) := by
    unfold z
    push_cast
    rw [mul_pow, div_mul_div_comm, mul_one]
    have hn0 : (0 : ℝ) < j - i := by linarith
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ hn (by norm_num)
  calc _ ≤ (2 / ((1 - ε) / 2) ^ 3 * z (j - i)) * (2 * D) :=
        mul_le_mul h2 hD (abs_nonneg _) (mul_nonneg (by positivity) (z_nonneg _))
    _ = _ := by ring

lemma pull_lip (h0 : 0 < ε) (h1 : ε < 1 / 2) {x y : ℤ → ℝ} (hx : Near ε x) (hy : Near ε y) {D : ℝ}
    (hD : ∀ i, |x i - y i| ≤ D) (i j : ℤ) :
    |pull x i j - pull y i j| ≤ 4 / ((1 - ε) / 2) ^ 3 * D * z (j - i) := by
  have hmx := near_strictMono h0 h1 hx
  have hmy := near_strictMono h0 h1 hy
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have h2 : ∀ k m, |(x k - x m) - (y k - y m)| ≤ 2 * D := by
    intro k m
    have := abs_le.1 (hD k)
    have := abs_le.1 (hD m)
    rw [abs_le]; constructor <;> linarith
  rcases lt_trichotomy i j with h | h | h
  · rw [pull_lt h (hmx h), pull_lt h (hmy h)]
    exact pair_lip h1 h (gap h0 h1 hx h) (gap h0 h1 hy h) (h2 j i)
  · rw [pull, pull, if_pos h.symm, if_pos h.symm, sub_zero, abs_zero]
    have : 0 < 1 - ε := by linarith
    exact mul_nonneg (by positivity) (z_nonneg _)
  · rw [pull_gt h (hmx h), pull_gt h (hmy h), z_swap, ← neg_sub', abs_neg]
    exact pair_lip h1 h (gap h0 h1 hx h) (gap h0 h1 hy h) (h2 i j)

lemma pull_summable (h0 : 0 < ε) (h1 : ε < 1 / 2) {x : ℤ → ℝ} (hx : Near ε x) (i : ℤ) :
    Summable fun j => |pull x i j| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (pull_bound h0 h1 hx i) ((z_shift i).1.mul_left _)

lemma force_bound (h0 : 0 < ε) (h1 : ε < 1 / 2) {x : ℤ → ℝ} (hx : Near ε x) (i : ℤ) :
    |force x i| ≤ 1 / ((1 - ε) / 2) ^ 2 * Z := by
  rw [← (z_shift i).2, ← tsum_mul_left]
  have h := tsum_of_norm_bounded (f := pull x i) ((z_shift i).1.mul_left (1 / ((1 - ε) / 2) ^ 2)).hasSum
    fun j => by rw [Real.norm_eq_abs]; exact pull_bound h0 h1 hx i j
  rwa [Real.norm_eq_abs] at h

lemma force_lip (h0 : 0 < ε) (h1 : ε < 1 / 2) {x y : ℤ → ℝ} (hx : Near ε x) (hy : Near ε y) {D : ℝ}
    (hD : ∀ i, |x i - y i| ≤ D) (i : ℤ) : |force x i - force y i| ≤ 4 / ((1 - ε) / 2) ^ 3 * D * Z := by
  rw [force, force, ← (pull_summable h0 h1 hx i).of_abs.tsum_sub (pull_summable h0 h1 hy i).of_abs,
    ← (z_shift i).2, ← tsum_mul_left]
  have h := tsum_of_norm_bounded (f := fun j => pull x i j - pull y i j)
    ((z_shift i).1.mul_left (4 / ((1 - ε) / 2) ^ 3 * D)).hasSum
    fun j => by rw [Real.norm_eq_abs]; exact pull_lip h0 h1 hx hy hD i j
  rwa [Real.norm_eq_abs] at h

/-! ### Forces at the start -/

lemma near_start (h1 : ε < 1 / 2) : Near ε (start ε) := by
  intro i; rw [sub_self, abs_zero]; linarith

lemma force_start_zero (h0 : 0 < ε) (h1 : ε < 1 / 2) : 0 < force (start ε) 0 := by
  have hs := (pull_summable h0 h1 (near_start h1) 0).of_abs
  have hm := near_strictMono h0 h1 (near_start h1)
  have hneg : ∑' j, pull (start ε) 0 (-j) = force (start ε) 0 := (Equiv.neg ℤ).tsum_eq (pull (start ε) 0)
  have hs' : Summable fun j => pull (start ε) 0 (-j) := hs.comp_injective (i := fun j : ℤ => -j) neg_injective
  have hpos : ∀ j : ℤ, 0 < j → 0 < pull (start ε) 0 j + pull (start ε) 0 (-j) := by
    intro j hj
    rw [pull_lt hj (hm hj), pull_gt (by omega : -j < 0) (hm (by omega))]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simp only [start, if_true, if_neg hj.ne', if_neg (neg_ne_zero.2 hj.ne'), Int.cast_neg, sub_neg_eq_add]
    have : 1 / (ε + j) ^ 2 < 1 / ((j : ℝ) - ε) ^ 2 := by
      apply one_div_lt_one_div_of_lt
      · have : (0 : ℝ) < j - ε := by linarith
        positivity
      · have : (0 : ℝ) < j - ε := by linarith
        gcongr
        linarith
    linarith
  have hall : ∀ j : ℤ, 0 ≤ pull (start ε) 0 j + pull (start ε) 0 (-j) := by
    intro j
    rcases lt_trichotomy j 0 with h | h | h
    · have := hpos (-j) (by omega)
      rw [neg_neg] at this
      linarith
    · subst h; simp [pull]
    · exact (hpos j h).le
  have h2 := (hs.add hs').tsum_pos hall 1 (hpos 1 one_pos)
  rw [hs.tsum_add hs', hneg] at h2
  change 0 < force (start ε) 0 + force (start ε) 0 at h2
  linarith

lemma near_lattice (i : ℤ) : Summable (pull (fun j => (j : ℝ)) i) ∧ force (fun j => (j : ℝ)) i = 0 := by
  have hm : StrictMono fun j : ℤ => (j : ℝ) := fun a b h => Int.cast_lt.2 h
  have hb : ∀ j, |pull (fun j => (j : ℝ)) i j| ≤ z (j - i) := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · rw [pull_lt h (hm h), abs_of_nonneg (by positivity), z]; push_cast; rfl
    · rw [pull, if_pos h.symm, abs_zero]; exact z_nonneg _
    · rw [pull_gt h (hm h), abs_neg, abs_of_nonneg (by positivity), z_swap, z]; push_cast; rfl
  have hs := (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb (z_shift i).1).of_abs
  refine ⟨hs, ?_⟩
  have h1 : ∑' j, pull (fun j => (j : ℝ)) i (2 * i - j) = force (fun j => (j : ℝ)) i :=
    (Equiv.subLeft (2 * i)).tsum_eq (pull (fun j => (j : ℝ)) i)
  have h2 : ∀ j, pull (fun j => (j : ℝ)) i (2 * i - j) = -pull (fun j => (j : ℝ)) i j := by
    intro j
    unfold pull
    by_cases h : j = i
    · rw [if_pos h, if_pos (by omega), neg_zero]
    · rw [if_neg h, if_neg (by omega)]
      push_cast
      rw [show (2 * (i : ℝ) - j - i) = -(j - i) by ring, abs_neg, neg_div]
  simp only [h2, tsum_neg] at h1
  change -force (fun j => (j : ℝ)) i = force (fun j => (j : ℝ)) i at h1
  linarith

lemma force_start_neg (h0 : 0 < ε) (h1 : ε < 1 / 2) (i : ℤ) (hi : i ≠ 0) : force (start ε) i < 0 := by
  have hs := (pull_summable h0 h1 (near_start h1) i).of_abs
  obtain ⟨hl, hl0⟩ := near_lattice i
  have hd : force (start ε) i = ∑' j : ℤ, if j = 0 then pull (start ε) i 0 - pull (fun j => (j : ℝ)) i 0 else 0 := by
    have h2 : force (start ε) i = force (start ε) i - force (fun j => (j : ℝ)) i := by rw [hl0, sub_zero]
    rw [h2, force, force, ← hs.tsum_sub hl]
    refine tsum_congr fun j => ?_
    by_cases hj : j = 0
    · rw [if_pos hj, hj]
    · rw [if_neg hj]
      simp [pull, start, hi, hj]
  rw [hd, tsum_ite_eq]
  have hm := near_strictMono h0 h1 (near_start h1)
  have hm' : StrictMono fun j : ℤ => (j : ℝ) := fun a b h => Int.cast_lt.2 h
  rcases lt_or_gt_of_ne hi with h | h
  · rw [pull_lt h (hm h), pull_lt h (hm' h)]
    have hi1 : (i : ℝ) < 0 := by exact_mod_cast h
    simp only [start, if_true, if_neg hi, Int.cast_zero]
    have : 1 / (ε - i) ^ 2 < 1 / (0 - (i : ℝ)) ^ 2 := by
      apply one_div_lt_one_div_of_lt
      · have : (0 : ℝ) < 0 - i := by linarith
        positivity
      · have : (0 : ℝ) < 0 - i := by linarith
        gcongr
    linarith
  · rw [pull_gt h (hm h), pull_gt h (hm' h)]
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h
    simp only [start, if_true, if_neg hi, Int.cast_zero]
    have : 1 / ((i : ℝ) - 0) ^ 2 < 1 / (i - ε) ^ 2 := by
      have h3 : (0 : ℝ) < i - ε := by linarith
      apply one_div_lt_one_div_of_lt (by positivity)
      gcongr
    linarith

/-! ### Existence, in the space of bounded displacements -/

abbrev E := ℤ →ᵇ ℝ

lemma near_of_norm {u : E} (hu : ‖u‖ ≤ (1 - ε) / 4) : Near ε fun i => start ε i + u i := by
  intro i
  rw [add_sub_cancel_left]
  exact (u.norm_coe_le_norm i).trans hu

open Classical in
/-- The force as a vector field on bounded displacements (zero far away). -/
noncomputable def field (h0 : 0 < ε) (h1 : ε < 1 / 2) (u : E) : E :=
  if hu : ‖u‖ ≤ (1 - ε) / 4 then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (force fun i => start ε i + u i)
      (1 / ((1 - ε) / 2) ^ 2 * Z) (force_bound h0 h1 (near_of_norm hu))
  else 0

lemma field_apply (h0 : 0 < ε) (h1 : ε < 1 / 2) {u : E} (hu : ‖u‖ ≤ (1 - ε) / 4) (i : ℤ) :
    field h0 h1 u i = force (fun i => start ε i + u i) i := by
  rw [field, dif_pos hu]; rfl

lemma field_norm (h0 : 0 < ε) (h1 : ε < 1 / 2) {u : E} (hu : ‖u‖ ≤ (1 - ε) / 4) :
    ‖field h0 h1 u‖ ≤ 1 / ((1 - ε) / 2) ^ 2 * Z := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity) Z_nonneg)).2 fun i => ?_
  rw [field_apply h0 h1 hu]
  exact force_bound h0 h1 (near_of_norm hu) i

lemma field_lip (h0 : 0 < ε) (h1 : ε < 1 / 2) {u w : E} (hu : ‖u‖ ≤ (1 - ε) / 4) (hw : ‖w‖ ≤ (1 - ε) / 4) :
    dist (field h0 h1 u) (field h0 h1 w) ≤ 4 / ((1 - ε) / 2) ^ 3 * Z * dist u w := by
  have hc : 0 < 1 - ε := by linarith
  have hZ := Z_nonneg
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun i => ?_
  rw [field_apply h0 h1 hu, field_apply h0 h1 hw, Real.dist_eq]
  refine (force_lip h0 h1 (near_of_norm hu) (near_of_norm hw) (D := dist u w) (fun j => ?_) i).trans (by
    apply le_of_eq; ring)
  rw [add_sub_add_left_eq_sub, ← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist j

lemma exists_motion (h0 : 0 < ε) (h1 : ε < 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (hb : ((1 - ε) / 4 + 1 / ((1 - ε) / 2) ^ 2 * Z) * τ ≤ (1 - ε) / 4) :
    ∃ x v : ℝ → ℤ → ℝ, IsMotion ε τ x v ∧ StaysNear ε τ x := by
  have hc : 0 < 1 - ε := by linarith
  have hZ := Z_nonneg
  let V : E × E → E × E := fun p => (p.2, field h0 h1 p.1)
  let a : ℝ≥0 := ⟨(1 - ε) / 4, by positivity⟩
  let L : ℝ≥0 := ⟨(1 - ε) / 4 + 1 / ((1 - ε) / 2) ^ 2 * Z, by positivity⟩
  let K : ℝ≥0 := ⟨1 + 4 / ((1 - ε) / 2) ^ 3 * Z, by positivity⟩
  have hball : ∀ p ∈ closedBall (0 : E × E) a, ‖p.1‖ ≤ (1 - ε) / 4 ∧ ‖p.2‖ ≤ (1 - ε) / 4 := by
    intro p hp
    rw [mem_closedBall_zero_iff] at hp
    exact ⟨(norm_fst_le p).trans hp, (norm_snd_le p).trans hp⟩
  have hPL : IsPicardLindelof (fun _ => V) (⟨0, left_mem_Icc.2 hτ.le⟩ : Icc (0 : ℝ) τ) 0 a 0 L K := by
    refine IsPicardLindelof.of_time_independent ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := hball p hp
      have h2 := field_norm h0 h1 hp1
      refine max_le ?_ ?_
      · exact hp2.trans (le_add_of_nonneg_right (by positivity))
      · exact h2.trans (le_add_of_nonneg_left (by positivity))
    · refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      obtain ⟨hp1, -⟩ := hball p hp
      obtain ⟨hq1, -⟩ := hball q hq
      have h2 := field_lip h0 h1 hp1 hq1
      have h3 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have h4 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      have hQ : 0 ≤ 4 / ((1 - ε) / 2) ^ 3 * Z := by positivity
      have hd : 0 ≤ dist p q := dist_nonneg
      change max (dist p.2 q.2) (dist (field h0 h1 p.1) (field h0 h1 q.1)) ≤
        (1 + 4 / ((1 - ε) / 2) ^ 3 * Z) * dist p q
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h3 hQ]
    · simp only [sub_zero, sub_self, NNReal.coe_zero]
      rw [max_eq_left hτ.le]
      exact hb
  obtain ⟨f, hf⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let α := f.compProj
  have hα0 : α 0 = 0 := by
    have : α ((⟨0, left_mem_Icc.2 hτ.le⟩ : Icc (0 : ℝ) τ) : ℝ) = 0 := by
      change f.compProj _ = _
      rw [ODE.FunSpace.compProj_val, ← hf, ODE.FunSpace.next_apply₀]
    exact this
  have hαd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt α (V (α t)) (Icc 0 τ) t := by
    intro t ht
    apply ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.2 hτ.le) hPL.continuousOn_uncurry
      f.continuous_compProj.continuousOn (fun _ _ => f.compProj_mem_closedBall hPL.mul_max_le)
      0 ht |>.congr_of_mem _ ht
    intro t' ht'
    change f.compProj t' = _
    rw [ODE.FunSpace.compProj_of_mem ht']
    conv_lhs => rw [← hf]
    rw [ODE.FunSpace.next_apply]
  have hαb : ∀ t, ‖(α t).1‖ ≤ (1 - ε) / 4 := fun t =>
    (hball _ (f.compProj_mem_closedBall hPL.mul_max_le)).1
  refine ⟨fun t i => start ε i + (α t).1 i, fun t i => (α t).2 i, ⟨?_, ?_, fun t ht i => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · funext i; simp [hα0]
  · funext i; simp [hα0]
  · exact pull_summable h0 h1 (near_of_norm (hαb t)) i
  · have h2 := (((BoundedContinuousFunction.evalCLM ℝ i).comp
      (ContinuousLinearMap.fst ℝ E E)).hasFDerivAt (x := α t)).comp_hasDerivWithinAt t (hαd t ht)
    exact h2.const_add _
  · have h2 := (((BoundedContinuousFunction.evalCLM ℝ i).comp
      (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt (x := α t)).comp_hasDerivWithinAt t (hαd t ht)
    have h3 : ((BoundedContinuousFunction.evalCLM ℝ i).comp (ContinuousLinearMap.snd ℝ E E)) (V (α t)) =
        force (fun i => start ε i + (α t).1 i) i := field_apply h0 h1 (hαb t) i
    rw [h3] at h2
    exact h2
  · exact fun t _ => near_of_norm (hαb t)

/-! ### Uniqueness -/

lemma unique (h0 : 0 < ε) (h1 : ε < 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (hq : 4 / ((1 - ε) / 2) ^ 3 * Z * τ * τ ≤ 1 / 2) {x v y w : ℝ → ℤ → ℝ}
    (hx : IsMotion ε τ x v) (hxn : StaysNear ε τ x) (hy : IsMotion ε τ y w) (hyn : StaysNear ε τ y) :
    ∀ t ∈ Icc 0 τ, y t = x t := by
  have hc : 0 < 1 - ε := by linarith
  have hZ := Z_nonneg
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ i, |y t i - x t i| ≤ (1 - ε) / 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht i
      have h2 := abs_le.1 (hxn t ht i)
      have h3 := abs_le.1 (hyn t ht i)
      rw [pow_zero, mul_one, abs_le]
      constructor <;> linarith
    | succ n ih =>
      set D := (1 - ε) / 2 * (1 / 2 : ℝ) ^ n with hD
      have hD0 : 0 ≤ D := by positivity
      set Q := 4 / ((1 - ε) / 2) ^ 3 * Z with hQ
      have hQ0 : 0 ≤ Q := by positivity
      intro t ht i
      have hv : ∀ s ∈ Icc 0 τ, |w s i - v s i| ≤ Q * D * τ := by
        intro s hs
        have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => w s i - v s i) (C := Q * D)
          (fun r hr => ((hy.2.2 r hr i).2.2.sub (hx.2.2 r hr i).2.2)) (fun r hr => by
            have hr' := Ico_subset_Icc_self hr
            have := force_lip h0 h1 (hyn r hr') (hxn r hr') (ih r hr') i
            rw [Real.norm_eq_abs]
            refine this.trans (le_of_eq ?_)
            rw [hQ]; ring) s hs
        have h3 : w 0 i - v 0 i = 0 := by rw [hy.2.1, hx.2.1]; simp
        simp only [h3, sub_zero, Real.norm_eq_abs] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => y s i - x s i) (C := Q * D * τ)
        (fun r hr => ((hy.2.2 r hr i).2.1.sub (hx.2.2 r hr i).2.1))
        (fun r hr => hv r (Ico_subset_Icc_self hr)) t ht
      have h3 : y 0 i - x 0 i = 0 := by rw [hy.1, hx.1, sub_self]
      simp only [h3, sub_zero, Real.norm_eq_abs] at h2
      refine h2.trans ?_
      calc Q * D * τ * t ≤ Q * D * τ * τ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = (Q * τ * τ) * D := by ring
        _ ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right hq hD0
        _ = _ := by rw [hD, pow_succ]; ring
  intro t ht
  funext i
  have hlim : Filter.Tendsto (fun n : ℕ => (1 - ε) / 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      ((1 - ε) / 2)
  have h2 : |y t i - x t i| ≤ 0 := ge_of_tendsto' hlim fun n => key n t ht i
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))

end Planets

open Planets in
theorem OMA.solution : type_of% @OMA.S_mo_128796_c2.main := by
  intro ε h0 h1
  refine ⟨⟨force_start_zero h0 h1, force_start_neg h0 h1⟩, ?_⟩
  have hc : 0 < 1 - ε := by linarith
  have hZ := Z_nonneg
  set B := (1 - ε) / 4 + 1 / ((1 - ε) / 2) ^ 2 * Z with hB
  set Q := 4 / ((1 - ε) / 2) ^ 3 * Z with hQ
  have hB0 : 0 < B := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨τ, hτ, h2, h3⟩ : ∃ τ : ℝ, 0 < τ ∧ B * τ ≤ (1 - ε) / 4 ∧ Q * τ * τ ≤ 1 / 2 := by
    refine ⟨min ((1 - ε) / 4 / B) (1 / (2 * (Q + 1))), by positivity, ?_, ?_⟩
    · calc _ ≤ B * ((1 - ε) / 4 / B) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB0.le
        _ = _ := by field_simp
    · set τ := min ((1 - ε) / 4 / B) (1 / (2 * (Q + 1)))
      have h4 : τ ≤ 1 / (2 * (Q + 1)) := min_le_right _ _
      have h5 : 0 < τ := by positivity
      have h6 : τ * (2 * (Q + 1)) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at h4
      have h7 : τ ≤ 1 := by nlinarith
      have h8 : 0 ≤ Q * τ := by positivity
      nlinarith
  obtain ⟨x, v, hx, hxn⟩ := exists_motion h0 h1 hτ h2
  exact ⟨τ, hτ, x, v, hx, hxn, fun t ht => near_strictMono h0 h1 (hxn t ht),
    fun y w hy hyn => unique h0 h1 hτ h3 hx hxn hy hyn⟩

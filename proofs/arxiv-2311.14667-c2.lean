import OMAStatements.S_arxiv_2311_14667_c2
import Mathlib

namespace P2311
open OMA.S_arxiv_2311_14667_c2 MeasureTheory Finset

noncomputable def slope (x : Space) (t : ℝ) : ℝ := (x 0 * Real.sin t - x 1 * Real.cos t) / 2

lemma coord_le (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

lemma norm_le_sum (x : Space) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  have h : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    have h0 := abs_nonneg (x 0)
    have h1 := abs_nonneg (x 1)
    have h2 := abs_nonneg (x 2)
    nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]
  exact le_of_sq_le_sq h (by positivity)

lemma one_le_vec (c : Space) (θ : ℝ) : 1 ≤ ‖vec c θ‖ := by
  have h : (1 : ℝ) ^ 2 ≤ ‖vec c θ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [vec, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg ((c 0 * Real.sin θ - c 1 * Real.cos θ) / 2)]
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma unit_diff (v w : Space) (hv : 1 ≤ ‖v‖) (hw : 1 ≤ ‖w‖) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ := by
  have hv0 : 0 < ‖v‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have h1 : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w = ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  have h2 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have h3 : ‖(‖v‖⁻¹ - ‖w‖⁻¹) • w‖ ≤ ‖v - w‖ := by
    have h4 : (‖v‖⁻¹ - ‖w‖⁻¹) * ‖w‖ = ‖v‖⁻¹ * (‖w‖ - ‖v‖) := by field_simp
    rw [norm_smul, ← norm_norm w, ← norm_mul, norm_norm, h4, norm_mul, norm_inv, norm_norm,
      Real.norm_eq_abs, abs_sub_comm]
    have := abs_norm_sub_norm_le v w
    have h5 := abs_nonneg (‖v‖ - ‖w‖)
    nlinarith
  have h6 : ‖‖v‖⁻¹ • (v - w)‖ ≤ ‖v - w‖ := by
    rw [norm_smul, norm_inv, norm_norm]
    nlinarith [norm_nonneg (v - w)]
  rw [h1]
  exact (norm_add_le _ _).trans (by linarith)

lemma slope_lip (x : Space) (hx : ‖x‖ ≤ 1) (s t : ℝ) : |slope x s - slope x t| ≤ |s - t| := by
  have h0 := (coord_le x 0).trans hx
  have h1 := (coord_le x 1).trans hx
  have h2 := Real.abs_sin_sub_sin_le s t
  have h3 := Real.abs_cos_sub_cos_le s t
  have h4 : slope x s - slope x t
      = (x 0 * (Real.sin s - Real.sin t) - x 1 * (Real.cos s - Real.cos t)) / 2 := by
    unfold slope; ring
  have h5 : |x 0 * (Real.sin s - Real.sin t)| ≤ |s - t| := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (Real.sin s - Real.sin t)]
  have h6 : |x 1 * (Real.cos s - Real.cos t)| ≤ |s - t| := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 1), abs_nonneg (Real.cos s - Real.cos t)]
  rw [h4]
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- A tube through `x` has a central slope close to the slope of `x`. -/
lemma slope_near {δ : ℝ} {c x : Space} {θ : ℝ} (h : x ∈ tube δ c θ) :
    |slope c θ - slope x θ| ≤ δ := by
  obtain ⟨s, -, hs⟩ := h
  set q := c + s • dir c θ with hq
  have h1 : slope q θ = slope c θ := by
    simp only [slope, hq, dir, vec]
    simp
    ring
  have h2 : ∀ i, |x i - q i| ≤ δ := fun i => by
    have := coord_le (x - q) i
    rw [dist_eq_norm] at hs
    exact (by simpa using this : |x i - q i| ≤ ‖x - q‖).trans hs
  have h3 : slope q θ - slope x θ = (-(x 0 - q 0) * Real.sin θ + (x 1 - q 1) * Real.cos θ) / 2 := by
    unfold slope; ring
  have hd : 0 ≤ δ := (abs_nonneg _).trans (h2 0)
  have h4 : |-(x 0 - q 0) * Real.sin θ| ≤ δ := by
    rw [abs_mul, abs_neg]
    nlinarith [h2 0, Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ), abs_nonneg (x 0 - q 0)]
  have h5 : |(x 1 - q 1) * Real.cos θ| ≤ δ := by
    rw [abs_mul]
    nlinarith [h2 1, Real.abs_cos_le_one θ, abs_nonneg (Real.cos θ), abs_nonneg (x 1 - q 1)]
  rw [← h1, h3]
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

lemma vec_diff (c c' : Space) (θ θ' : ℝ) :
    ‖vec c θ - vec c' θ'‖ ≤ 2 * |θ - θ'| + |slope c θ - slope c' θ'| := by
  refine (norm_le_sum _).trans ?_
  have h2 := Real.abs_sin_sub_sin_le θ θ'
  have h3 := Real.abs_cos_sub_cos_le θ θ'
  have e0 : (vec c θ - vec c' θ') 0 = Real.cos θ - Real.cos θ' := by simp [vec]
  have e1 : (vec c θ - vec c' θ') 1 = Real.sin θ - Real.sin θ' := by simp [vec]
  have e2 : (vec c θ - vec c' θ') 2 = slope c θ - slope c' θ' := by simp [vec, slope]
  rw [e0, e1, e2]; linarith

lemma floor_close {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a - b| ≤ 1 := (Int.abs_sub_lt_one_of_floor_eq_floor h).le

lemma count {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {ι : Type} [Fintype ι] (c : ι → Space) (θ : ι → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i < Real.pi)
    (hs : ∀ i j, i ≠ j → δ ≤ ‖dir (c i) (θ i) - dir (c j) (θ j)‖) (x : Space) (hx : ‖x‖ ≤ 1) :
    (Nat.card {i // x ∈ tube δ (c i) (θ i)} : ℝ) ≤ 500 / δ := by
  classical
  let r : ℝ := 8 / δ
  have hr : 0 < r := by positivity
  have hrd : r * δ = 8 := by simp only [r]; field_simp
  let a : ι → ℤ := fun i => ⌊θ i * r⌋
  let b : ι → ℤ := fun i => ⌊(slope (c i) (θ i) - slope x (a i / r)) * r⌋
  let A : Finset ι := univ.filter fun i => x ∈ tube δ (c i) (θ i)
  have hA : Nat.card {i // x ∈ tube δ (c i) (θ i)} = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have ha : ∀ i, (a i : ℝ) ≤ θ i * r ∧ θ i * r < a i + 1 := fun i =>
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hmaps : ∀ i ∈ A, (a i, b i) ∈ (Icc (0 : ℤ) ⌊Real.pi * r⌋) ×ˢ (Icc (-9 : ℤ) 9) := by
    intro i hi
    have hi' : x ∈ tube δ (c i) (θ i) := (Finset.mem_filter.mp hi).2
    have h2 := slope_near hi'
    have h3 := slope_lip x hx (θ i) (a i / r)
    have h4 : |θ i - a i / r| * r ≤ 1 := by
      have h5 : θ i - a i / r = (θ i * r - a i) / r := by field_simp
      rw [h5, abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne', abs_le]
      constructor <;> linarith [(ha i).1, (ha i).2]
    have h6 : |slope (c i) (θ i) - slope x (a i / r)| * r ≤ 9 := by
      have h7 := abs_sub_le (slope (c i) (θ i)) (slope x (θ i)) (slope x (a i / r))
      have h8 : |slope (c i) (θ i) - slope x (a i / r)| ≤ δ + |θ i - a i / r| := by linarith
      calc _ ≤ (δ + |θ i - a i / r|) * r := by gcongr
        _ ≤ 9 := by rw [add_mul, mul_comm δ r, hrd]; linarith
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, abs_le] at h6
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Int.floor_nonneg.mpr (mul_nonneg (hθ i).1 hr.le)
    · exact Int.floor_le_floor (by gcongr; exact (hθ i).2.le)
    · exact Int.le_floor.mpr (by push_cast; exact h6.1)
    · have : ((b i : ℤ) : ℝ) ≤ 9 := (Int.floor_le _).trans h6.2
      exact_mod_cast this
  have hinj : Set.InjOn (fun i => (a i, b i)) (A : Set ι) := by
    intro i _ j _ hij
    by_contra hne
    have h2 := hs i j hne
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp hij
    simp only at e1 e2
    have h3 := floor_close e1
    have h4 := floor_close e2
    rw [e1] at h4
    have h5 : |θ i - θ j| * r ≤ 1 := by
      rw [← abs_of_pos hr, ← abs_mul, sub_mul]; exact h3
    have h6 : |slope (c i) (θ i) - slope (c j) (θ j)| * r ≤ 1 := by
      rw [← abs_of_pos hr, ← abs_mul]
      refine le_trans (le_of_eq ?_) h4
      congr 1; ring
    have h7 := unit_diff _ _ (one_le_vec (c i) (θ i)) (one_le_vec (c j) (θ j))
    have h8 := vec_diff (c i) (c j) (θ i) (θ j)
    have h9 : δ ≤ 2 * (2 * |θ i - θ j| + |slope (c i) (θ i) - slope (c j) (θ j)|) := by
      unfold dir at h2; linarith
    have h10 : δ * r ≤ 2 * (2 * |θ i - θ j| + |slope (c i) (θ i) - slope (c j) (θ j)|) * r := by
      gcongr
    rw [mul_comm, hrd] at h10
    nlinarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have hfl : 0 ≤ ⌊Real.pi * r⌋ := Int.floor_nonneg.mpr (by positivity)
  have h2 : ((A.card : ℕ) : ℝ) ≤ (Real.pi * r + 1) * 19 := by
    have h3 : ((A.card : ℕ) : ℤ) ≤ (⌊Real.pi * r⌋ + 1) * 19 := by
      have h4 : ((⌊Real.pi * r⌋ + 1 - 0).toNat : ℤ) = ⌊Real.pi * r⌋ + 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      have h5 : ((A.card : ℕ) : ℤ) ≤ ((⌊Real.pi * r⌋ + 1 - 0).toNat : ℤ) * (((9 : ℤ) + 1 - -9).toNat : ℤ) := by
        exact_mod_cast hcard
      rw [h4] at h5
      exact h5
    have h6 : ((A.card : ℕ) : ℝ) ≤ ((⌊Real.pi * r⌋ : ℤ) + 1) * 19 := by exact_mod_cast h3
    have h7 := Int.floor_le (Real.pi * r)
    linarith
  rw [hA]
  refine h2.trans ?_
  have h3 : Real.pi < 3.1416 := Real.pi_lt_d4
  have h4 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ h0]; linarith
  have h5 : r = 8 * (1 / δ) := by simp only [r]; ring
  have h6 : 500 / δ = 500 * (1 / δ) := by ring
  rw [h5, h6]
  nlinarith

lemma tube_closed (δ : ℝ) (c : Space) (θ : ℝ) : IsClosed (tube δ c θ) := by
  by_cases hd : 0 ≤ δ
  · let K : Set Space := (fun s : ℝ => c + s • dir c θ) '' Set.Icc (-(1 / 2)) (1 / 2)
    have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
    have h : tube δ c θ = Metric.cthickening δ K := by
      rw [hK.cthickening_eq_biUnion_closedBall hd]
      ext x
      simp only [tube, K, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall,
        exists_prop]
      constructor
      · rintro ⟨s, h1, h2⟩
        exact ⟨_, ⟨s, abs_le.mp h1, rfl⟩, h2⟩
      · rintro ⟨_, ⟨s, h1, rfl⟩, h2⟩
        exact ⟨s, abs_le.mpr h1, h2⟩
    rw [h]; exact Metric.isClosed_cthickening
  · have : tube δ c θ = ∅ := by
      ext x
      simp only [tube, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, -, h⟩
      exact hd (dist_nonneg.trans h)
    rw [this]; exact isClosed_empty

lemma mult_eq {ι : Type} [Fintype ι] (δ : ℝ) (c : ι → Space) (θ : ι → ℝ) (x : Space) :
    mult δ c θ x = ∑ i, (tube δ (c i) (θ i)).indicator 1 x := by
  classical
  unfold mult
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x ∈ tube δ (c i) (θ i) <;> simp [h]

end P2311

open P2311 OMA.S_arxiv_2311_14667_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_14667_c2.main := by
  intro δ h0 h1 ι _ c θ hθ hs
  have hM : ∀ x ∈ Metric.closedBall (0 : Space) 1, mult δ c θ x ≤ ENNReal.ofReal (500 / δ) := by
    intro x hx
    have h2 := count h0 h1 c θ hθ hs x (by simpa using hx)
    unfold mult
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h2
  have hup : ∀ p q : ℝ, 1 ≤ q → q ≤ p →
      energy δ c θ p ≤ ENNReal.ofReal (500 / δ) ^ (p - q) * energy δ c θ q := by
    intro p q hq hpq
    unfold energy
    rw [← lintegral_const_mul']
    · refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x hx => ?_
      have h3 : mult δ c θ x ^ p = mult δ c θ x ^ (p - q) * mult δ c θ x ^ q := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]; congr 1; ring
      rw [h3]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hM x hx) (by linarith)) _
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  refine ⟨hM, fun p q hq hpq => ⟨?_, hup p q hq hpq⟩, fun p hp => ?_⟩
  · refine lintegral_mono fun x => ?_
    change mult δ c θ x ^ q ≤ mult δ c θ x ^ p
    unfold mult
    rcases Nat.eq_zero_or_pos (Nat.card {i // x ∈ tube δ (c i) (θ i)}) with h | h
    · rw [h, Nat.cast_zero, ENNReal.zero_rpow_of_pos (by linarith),
        ENNReal.zero_rpow_of_pos (by linarith)]
    · exact ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) hpq
  · refine (hup p 1 le_rfl hp).trans ?_
    gcongr
    unfold energy
    simp only [ENNReal.rpow_one, mult_eq]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_finset_sum _ fun i _ =>
      measurable_one.indicator (tube_closed δ (c i) (θ i)).measurableSet]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_indicator_one (tube_closed δ (c i) (θ i)).measurableSet]

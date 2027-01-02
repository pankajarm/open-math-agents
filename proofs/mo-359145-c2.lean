import OMAStatements.S_mo_359145_c2
import Mathlib

namespace Mo359145C2Proof

open Set MeasureTheory

/-- Pointwise AM-GM bound. -/
lemma amgm (u a : ℝ) (ha : 0 < a) : |u| ≤ (a * u ^ 2 + 1 / a) / 2 := by
  have hb : 0 < 1 / a := by positivity
  have e : a * u ^ 2 + 1 / a - 2 * |u| = 1 / a * (a * |u| - 1) ^ 2 := by
    have : |u| ^ 2 = u ^ 2 := sq_abs u
    field_simp
    nlinarith [this]
  nlinarith [mul_nonneg hb.le (sq_nonneg (a * |u| - 1))]

/-- The integral of `h` over a subinterval is controlled by the energy. -/
lemma int_bound (h : ℝ → ℝ) (hi : IntervalIntegrable h volume 0 1)
    (hi2 : IntervalIntegrable (fun t => h t ^ 2) volume 0 1)
    (hE : (∫ t in (0 : ℝ)..1, h t ^ 2) ≤ 1) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1)
    {a : ℝ} (ha : 0 < a) : |∫ t in y..x, h t| ≤ (a + (x - y) / a) / 2 := by
  have hsubset : uIcc y x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hyx, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hy hx
  have hs : IntervalIntegrable h volume y x := hi.mono_set hsubset
  have hs2 : IntervalIntegrable (fun t => h t ^ 2) volume y x := hi2.mono_set hsubset
  have hE' : (∫ t in y..x, h t ^ 2) ≤ 1 := by
    refine le_trans ?_ hE
    refine intervalIntegral.integral_mono_interval hy hyx hx ?_ hi2
    exact Filter.Eventually.of_forall (fun t => sq_nonneg (h t))
  have hrhs : IntervalIntegrable (fun t => (a * h t ^ 2 + 1 / a) / 2) volume y x :=
    ((hs2.const_mul a).add intervalIntegrable_const).div_const 2
  calc |∫ t in y..x, h t| ≤ ∫ t in y..x, |h t| :=
        intervalIntegral.abs_integral_le_integral_abs hyx
    _ ≤ ∫ t in y..x, (a * h t ^ 2 + 1 / a) / 2 := by
        refine intervalIntegral.integral_mono_on hyx hs.abs hrhs ?_
        intro t _
        exact amgm (h t) a ha
    _ = (a * (∫ t in y..x, h t ^ 2) + (x - y) * (1 / a)) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hs2.const_mul a)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (a + (x - y) / a) / 2 := by
        have : a * (∫ t in y..x, h t ^ 2) ≤ a * 1 := mul_le_mul_of_nonneg_left hE' ha.le
        rw [mul_one_div]
        linarith

lemma grid (m : ℕ) (hm : (0 : ℝ) < m) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((min ⌊x * m⌋₊ m : ℕ) : ℝ) / m ≤ x ∧ x - ((min ⌊x * m⌋₊ m : ℕ) : ℝ) / m ≤ 1 / m ∧
      0 ≤ ((min ⌊x * m⌋₊ m : ℕ) : ℝ) / m ∧ ((min ⌊x * m⌋₊ m : ℕ) : ℝ) / m ≤ 1 := by
  have hxm : 0 ≤ x * m := by positivity
  have hle : ⌊x * m⌋₊ ≤ m := by
    apply Nat.floor_le_of_le
    nlinarith
  rw [min_eq_left hle]
  have h1 : (⌊x * m⌋₊ : ℝ) ≤ x * m := Nat.floor_le hxm
  have h2 : x * m < (⌊x * m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (⌊x * m⌋₊ : ℝ) ≤ m := by exact_mod_cast hle
  refine ⟨?_, ?_, by positivity, ?_⟩
  · rw [div_le_iff₀ hm]; exact h1
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]; linarith
  · rw [div_le_one hm]; exact h3

end Mo359145C2Proof

open Set MeasureTheory Mo359145C2Proof in
theorem OMA.solution : type_of% @OMA.S_mo_359145_c2.main := by
  classical
  intro ε hε
  set m : ℕ := ⌈4 / ε ^ 2⌉₊ with hmdef
  set L : ℕ := ⌈6 / ε⌉₊ with hLdef
  have hm : 4 / ε ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hL : 6 / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hinvm : 1 / (m : ℝ) ≤ ε ^ 2 / 4 := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 4 / ε ^ 2) hm
    rwa [one_div_div] at this
  let idx : ℝ → Fin (m + 1) := fun x =>
    ⟨min ⌊x * m⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let G : (Fin (m + 1) → ℤ) → ℝ → ℝ := fun v x => ε / 2 * (v (idx x) : ℝ)
  let S : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Icc (-(L : ℤ) - 1) ((L : ℤ) + 1))
  refine ⟨S.image G, ?_, ?_⟩
  · refine (Finset.card_image_le).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    have : ((L : ℤ) + 1 + 1 - (-(L : ℤ) - 1)) = ((2 * L + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  · rintro f ⟨c, h, hc, hi, hi2, hE, hf⟩
    let v : Fin (m + 1) → ℤ := fun j => ⌊f ((j : ℕ) / m) / (ε / 2)⌋
    have hε2 : 0 < ε / 2 := by positivity
    -- values at grid points are bounded by three
    have hval : ∀ j : Fin (m + 1), |f ((j : ℕ) / m)| ≤ 3 := by
      intro j
      have hj0 : (0 : ℝ) ≤ (j : ℕ) / m := by positivity
      have hj1 : ((j : ℕ) : ℝ) / m ≤ 1 := by
        rw [div_le_one hmpos]; exact_mod_cast Nat.lt_succ_iff.mp j.2
      have hb := int_bound h hi hi2 hE le_rfl hj0 hj1 one_pos
      rw [hf _ ⟨hj0, hj1⟩]
      have : |c + ∫ t in (0 : ℝ)..((j : ℕ) / m), h t| ≤ |c| + |∫ t in (0 : ℝ)..((j : ℕ) / m), h t| :=
        abs_add_le _ _
      have : ((1 : ℝ) + (((j : ℕ) : ℝ) / m - 0) / 1) / 2 ≤ 1 := by linarith
      linarith
    refine ⟨G v, Finset.mem_image.mpr ⟨v, ?_, rfl⟩, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hv := hval j
      have hlo : -(6 / ε) ≤ f ((j : ℕ) / m) / (ε / 2) := by
        rw [le_div_iff₀ hε2]
        have : -(6 / ε) * (ε / 2) = -3 := by field_simp; ring
        rw [this]; linarith [(abs_le.mp hv).1]
      have hhi : f ((j : ℕ) / m) / (ε / 2) ≤ 6 / ε := by
        rw [div_le_iff₀ hε2]
        have : 6 / ε * (ε / 2) = 3 := by field_simp; ring
        rw [this]; linarith [(abs_le.mp hv).2]
      constructor
      · apply Int.le_floor.mpr
        push_cast
        linarith
      · have : (⌊f ((j : ℕ) / m) / (ε / 2)⌋ : ℝ) ≤ (L : ℝ) + 1 := by
          linarith [Int.floor_le (f ((j : ℕ) / m) / (ε / 2))]
        exact_mod_cast this
    · intro x hx
      obtain ⟨g1, g2, g3, g4⟩ := grid m hmpos x hx.1 hx.2
      set xj : ℝ := ((min ⌊x * m⌋₊ m : ℕ) : ℝ) / m with hxj
      have hGx : G v x = ε / 2 * (⌊f xj / (ε / 2)⌋ : ℝ) := rfl
      -- oscillation estimate
      have hosc : |f x - f xj| ≤ ε / 2 := by
        rw [hf x hx, hf xj ⟨g3, g4⟩]
        have hsub : IntervalIntegrable h volume 0 x :=
          hi.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
                          exact Icc_subset_Icc le_rfl hx.2)
        have hsub' : IntervalIntegrable h volume 0 xj :=
          hi.mono_set (by rw [uIcc_of_le g3, uIcc_of_le zero_le_one]
                          exact Icc_subset_Icc le_rfl g4)
        have e : c + (∫ t in (0 : ℝ)..x, h t) - (c + ∫ t in (0 : ℝ)..xj, h t) =
            ∫ t in xj..x, h t := by
          rw [← intervalIntegral.integral_interval_sub_left hsub hsub']; ring
        rw [e]
        have hb := int_bound h hi hi2 hE g3 g1 hx.2 hε2
        have hd : (x - xj) / (ε / 2) ≤ (ε ^ 2 / 4) / (ε / 2) :=
          div_le_div_of_nonneg_right (by linarith) hε2.le
        have : (ε ^ 2 / 4) / (ε / 2) = ε / 2 := by field_simp; ring
        linarith
      -- rounding estimate
      have hround : |f xj - ε / 2 * (⌊f xj / (ε / 2)⌋ : ℝ)| ≤ ε / 2 := by
        have e1 : ε / 2 * (f xj / (ε / 2)) = f xj := mul_div_cancel₀ _ hε2.ne'
        have r1 := mul_le_mul_of_nonneg_left (Int.floor_le (f xj / (ε / 2))) hε2.le
        have r2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (f xj / (ε / 2))) hε2
        rw [abs_le]
        constructor <;> nlinarith
      rw [hGx]
      calc |f x - ε / 2 * (⌊f xj / (ε / 2)⌋ : ℝ)|
          ≤ |f x - f xj| + |f xj - ε / 2 * (⌊f xj / (ε / 2)⌋ : ℝ)| := abs_sub_le _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hosc hround
        _ = ε := by ring

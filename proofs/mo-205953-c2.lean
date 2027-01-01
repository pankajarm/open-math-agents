import OMAStatements.S_mo_205953_c2
import Mathlib

namespace MO205953Proof

open Filter Topology OMA.S_mo_205953_c2

theorem f_inj : Function.Injective (fun t : ℕ => 2 * t ^ 3 + 1) := by
  intro a b h
  simp only [add_left_inj, mul_right_inj' (two_ne_zero)] at h
  exact Nat.pow_left_injective (by norm_num) h

theorem count (B : ℕ) :
    S B = ((Finset.range (B + 1)).filter (fun t => 2 * t ^ 3 + 1 ≤ B)).card := by
  classical
  unfold S
  symm
  rw [← Finset.card_image_of_injective _ f_inj]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨t, ⟨_, ht⟩, rfl⟩
    exact ⟨by omega, t, rfl⟩
  · rintro ⟨hn, t, rfl⟩
    refine ⟨t, ⟨?_, by omega⟩, rfl⟩
    have : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    omega

theorem bounds (B : ℕ) (hB : 1 ≤ B) :
    (((B : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) < S B ∧ (S B : ℝ) ≤ (((B : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) + 1 := by
  set y : ℝ := ((B : ℝ) - 1) / 2 with hy
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  set x : ℝ := y ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hy0 _
  have hx3 : x ^ 3 = y := by
    rw [hx, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hy0 (by norm_num)
  have hT : (Finset.range (B + 1)).filter (fun t => 2 * t ^ 3 + 1 ≤ B) = Finset.range (⌊x⌋₊ + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    have key : 2 * t ^ 3 + 1 ≤ B ↔ t < ⌊x⌋₊ + 1 := by
      rw [Nat.lt_add_one_iff, Nat.le_floor_iff hx0,
        ← pow_le_pow_iff_left₀ (Nat.cast_nonneg t) hx0 (by norm_num : (3 : ℕ) ≠ 0), hx3, hy]
      constructor
      · intro h
        have : ((2 * t ^ 3 + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast h
        push_cast at this
        linarith
      · intro h
        have : ((2 * t ^ 3 + 1 : ℕ) : ℝ) ≤ B := by push_cast; linarith
        exact_mod_cast this
    constructor
    · rintro ⟨_, h⟩; exact key.mp h
    · intro h
      have h2 := key.mpr h
      have : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
      exact ⟨by omega, h2⟩
  rw [count, hT, Finset.card_range]
  push_cast
  exact ⟨Nat.lt_floor_add_one x, by linarith [Nat.floor_le hx0]⟩

theorem limit :
    Tendsto (fun B : ℕ => (S B : ℝ) / (B : ℝ) ^ (1 / 3 : ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ (1 / 3 : ℝ))) := by
  have hg : Tendsto (fun B : ℕ => ((B : ℝ) - 1) / 2 / B) atTop (𝓝 (1 / 2)) := by
    have h0 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h1 : Tendsto (fun B : ℕ => 1 / 2 - 1 / 2 * (B : ℝ)⁻¹) atTop (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (h0.const_mul _)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    have : (B : ℝ) ≠ 0 := by positivity
    field_simp
  have hlow : Tendsto (fun B : ℕ => (((B : ℝ) - 1) / 2 / B) ^ (1 / 3 : ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ (1 / 3 : ℝ))) := hg.rpow_const (Or.inr (by norm_num))
  have hinf : Tendsto (fun B : ℕ => (B : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun B : ℕ => 1 / (B : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have := hinf.inv_tendsto_atTop
    refine this.congr fun B => ?_
    simp [one_div]
  have hup := hlow.add hz
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hpos : 0 < (B : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.div_rpow (by linarith) (by linarith)]
    exact div_le_div_of_nonneg_right (bounds B hB).1.le hpos.le
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hpos : 0 < (B : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.div_rpow (by linarith) (by linarith), ← add_div]
    exact div_le_div_of_nonneg_right (bounds B hB).2 hpos.le

end MO205953Proof

theorem OMA.solution : type_of% @OMA.S_mo_205953_c2.main := by
  refine ⟨MO205953Proof.limit, fun h => ?_⟩
  have e := tendsto_nhds_unique MO205953Proof.limit h
  have : (1 / 2 : ℝ) ^ (1 / 3 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  linarith

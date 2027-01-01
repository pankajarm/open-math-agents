import OMAStatements.S_mo_180597_c2
import Mathlib

namespace CubeRecip180597

open PowerSeries

abbrev F := ZMod 2

noncomputable def c : PowerSeries F := PowerSeries.map (Int.castRingHom F) OMA.S_mo_180597_c2.C

open Classical in
theorem coeff_c (n : ℕ) : coeff n c = if ∃ k : ℕ, k ^ 3 = n then 1 else 0 := by
  unfold c OMA.S_mo_180597_c2.C
  rw [coeff_map, coeff_mk]
  split_ifs <;> simp

theorem sq_eq_expand (f : PowerSeries F) : f ^ 2 = expand 2 two_ne_zero f := by
  have h := MvPowerSeries.map_frobenius_expand (R := F) (σ := Unit) 2 two_ne_zero (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

theorem pow_four_eq_expand (f : PowerSeries F) : f ^ 4 = expand 4 (by norm_num) f := by
  have : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [this, sq_eq_expand, sq_eq_expand, ← expand_mul 2 two_ne_zero 2 two_ne_zero]

theorem cube_even {k : ℕ} (h : Even (k ^ 3)) : ∃ l, k = 2 * l := by
  have : Even k := (Nat.even_pow' (by norm_num)).mp h
  obtain ⟨l, hl⟩ := this
  exact ⟨l, by omega⟩

/-- Even coefficients of `c` agree with those of `expand 8 c`. -/
theorem coeff_even (i : ℕ) (hi : Even i) : coeff i c = coeff i (expand 8 (by norm_num) c) := by
  classical
  rw [coeff_expand, coeff_c]
  by_cases h : ∃ k : ℕ, k ^ 3 = i
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨l, rfl⟩ := cube_even hi
    have h8 : (2 * l) ^ 3 = 8 * l ^ 3 := by ring
    rw [if_pos ⟨_, rfl⟩, h8, if_pos (dvd_mul_right 8 _), Nat.mul_div_cancel_left _ (by norm_num),
      coeff_c, if_pos ⟨l, rfl⟩]
  · rw [if_neg h]
    split_ifs with h8
    · rw [coeff_c, if_neg]
      rintro ⟨l, hl⟩
      apply h
      refine ⟨2 * l, ?_⟩
      obtain ⟨q, rfl⟩ := h8
      rw [Nat.mul_div_cancel_left _ (by norm_num)] at hl
      rw [← hl]; ring
    · rfl

theorem coeff_two_mul (g : PowerSeries F) (n : ℕ) :
    coeff (2 * n) (c * expand 2 two_ne_zero g) =
      coeff n (expand 4 (by norm_num) c * g) := by
  have h84 : (8 : ℕ) = 2 * 4 := by norm_num
  have hE : expand 8 (by norm_num) c = expand 2 two_ne_zero (expand 4 (by norm_num) c) := by
    rw [← expand_mul]
  have key : coeff (2 * n) ((c - expand 8 (by norm_num) c) * expand 2 two_ne_zero g) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.even_or_odd p.1 with he | ho
    · rw [map_sub, coeff_even p.1 he, sub_self, zero_mul]
    · rw [coeff_expand_of_not_dvd, mul_zero]
      intro hd
      have : Even p.2 := even_iff_two_dvd.mpr hd
      have : Even (p.1 + p.2) := by rw [hp]; exact even_two_mul n
      rw [Nat.even_add] at this
      exact (Nat.not_even_iff_odd.mpr ho) (this.mpr ‹_›)
  have hc : c = (c - expand 8 (by norm_num) c) + expand 8 (by norm_num) c := by ring
  conv_lhs => rw [hc, add_mul, map_add, key, zero_add, hE, ← map_mul, coeff_expand_mul]

theorem coeff_cube (n : ℕ) :
    coeff n (c ^ 3) = (OMA.S_mo_180597_c2.reps n : F) := by
  classical
  have h3 : c ^ 3 = c * expand 2 two_ne_zero c := by rw [← sq_eq_expand]; ring
  rw [h3, coeff_mul]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 c * coeff p.2 (expand 2 two_ne_zero c) =
      if (∃ a : ℕ, a ^ 3 = p.1) ∧ ∃ b : ℕ, 2 * b ^ 3 = p.2 then 1 else 0 := by
    intro p _
    rw [coeff_c, coeff_expand]
    by_cases ha : ∃ a : ℕ, a ^ 3 = p.1
    · rw [if_pos ha, one_mul]
      by_cases hd : 2 ∣ p.2
      · rw [if_pos hd, coeff_c]
        obtain ⟨q, hq⟩ := hd
        rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
        by_cases hb : ∃ b : ℕ, b ^ 3 = q
        · have hb2 : ∃ b : ℕ, 2 * b ^ 3 = 2 * q := by
            obtain ⟨b, hb⟩ := hb; exact ⟨b, by rw [hb]⟩
          rw [if_pos hb, if_pos ⟨ha, hb2⟩]
        · rw [if_neg hb, if_neg]
          rintro ⟨_, b, hb'⟩; exact hb ⟨b, by omega⟩
      · rw [if_neg hd, if_neg]
        rintro ⟨_, b, hb'⟩; exact hd ⟨b ^ 3, hb'.symm⟩
    · rw [if_neg ha, zero_mul, if_neg]
      rintro ⟨ha', _⟩; exact ha ha'
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  unfold OMA.S_mo_180597_c2.reps
  symm
  apply Finset.card_bij (fun (p : ℕ × ℕ) _ => (p.1 ^ 3, 2 * p.2 ^ 3))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨hp.2, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    have h1 : p.1 = q.1 := Nat.pow_left_injective (n := 3) (by norm_num) h.1
    have h2 : p.2 = q.2 := Nat.pow_left_injective (n := 3) (by norm_num) (by simp only; omega)
    exact Prod.ext h1 h2
  · intro q hq
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨hs, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hq
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have ha1 : a ≤ a ^ 3 := by
        rcases Nat.eq_zero_or_pos a with h | h
        · simp [h]
        · calc a = a ^ 1 := (pow_one a).symm
            _ ≤ a ^ 3 := Nat.pow_le_pow_right h (by norm_num)
      have hb1 : b ≤ b ^ 3 := by
        rcases Nat.eq_zero_or_pos b with h | h
        · simp [h]
        · calc b = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ 3 := Nat.pow_le_pow_right h (by norm_num)
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp [ha, hb]

end CubeRecip180597

open CubeRecip180597 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_180597_c2.main := by
  refine ⟨?_, ?_⟩
  · have hu : IsUnit OMA.S_mo_180597_c2.C := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff]
      unfold OMA.S_mo_180597_c2.C
      rw [coeff_mk, if_pos ⟨0, rfl⟩]
      exact isUnit_one
    obtain ⟨u, hu⟩ := hu
    exact ⟨↑u⁻¹, by rw [← hu]; exact u.inv_mul⟩
  · intro R hR n
    set r : PowerSeries F := PowerSeries.map (Int.castRingHom F) R
    have hrc : r * c = 1 := by
      unfold c; rw [← map_mul, hR, map_one]
    have hr : r = c * expand 2 two_ne_zero r := by
      rw [← sq_eq_expand]
      calc r = r * (r * c) := by rw [hrc, mul_one]
        _ = c * r ^ 2 := by ring
    have h1 : coeff (2 * n) r = coeff n (c ^ 3) := by
      conv_lhs => rw [hr]
      rw [coeff_two_mul, ← pow_four_eq_expand]
      congr 1
      calc c ^ 4 * r = c ^ 3 * (r * c) := by ring
        _ = c ^ 3 := by rw [hrc, mul_one]
    have h2 : coeff (2 * n) r = ((coeff (2 * n) R : ℤ) : F) := by
      simp [r, coeff_map]
    rw [← ZMod.intCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd, ← h2, h1, coeff_cube]

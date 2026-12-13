import OMAStatements.S_mo_334813
import Mathlib
-- Credit: @pankajarm

namespace X199w8A

lemma inv_bound (n : ℕ) (hn : 3 ≤ n) (C x : ℝ) (hC : 0 < C) (hx : 0 < x)
    (h : C⁻¹ ≤ x ^ ((2 : ℝ) / ((n : ℝ) - 2))) :
    x⁻¹ ≤ C ^ (((n : ℝ) - 2) / 2) := by
  have hk : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (C⁻¹) ^ (((n : ℝ) - 2) / 2) ≤ x := by
    have := Real.rpow_le_rpow (by positivity) h (le_of_lt (by positivity : (0:ℝ) < ((n : ℝ) - 2) / 2))
    rw [← Real.rpow_mul hx.le] at this
    have e : (2 : ℝ) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / 2) = 1 := by
      field_simp
    rw [e, Real.rpow_one] at this
    exact this
  rw [Real.inv_rpow hC.le] at h1
  have hpos : 0 < C ^ (((n : ℝ) - 2) / 2) := Real.rpow_pos_of_pos hC _
  calc x⁻¹ ≤ ((C ^ (((n : ℝ) - 2) / 2))⁻¹)⁻¹ := by
        apply inv_anti₀ (by positivity) h1
    _ = C ^ (((n : ℝ) - 2) / 2) := inv_inv _

lemma dist_bound (n : ℕ) (hn : 3 ≤ n) (C d d' : ℝ) (hC : 0 < C) (hd : 0 < d)
    (h1 : C⁻¹ * d ≤ d') (h2 : d' ≤ C * d) :
    d ^ ((2 : ℝ) - (n : ℝ)) ≤ C ^ ((n : ℝ) - 2) * d' ^ ((2 : ℝ) - (n : ℝ)) := by
  have hk : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd' : 0 < d' := lt_of_lt_of_le (by positivity) h1
  have hle : d' / C ≤ d := by rw [div_le_iff₀ hC]; linarith
  have e : (2 : ℝ) - (n : ℝ) = -((n : ℝ) - 2) := by ring
  rw [e]
  have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith : -((n : ℝ) - 2) ≤ 0)
  calc d ^ (-((n : ℝ) - 2)) ≤ (d' / C) ^ (-((n : ℝ) - 2)) := this
    _ = C ^ ((n : ℝ) - 2) * d' ^ (-((n : ℝ) - 2)) := by
      rw [Real.div_rpow hd'.le hC.le, Real.rpow_neg hC.le, div_eq_mul_inv, inv_inv, mul_comm]

end X199w8A

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro M n A d G hn hA hG
  refine ⟨?_, ?_⟩
  · intro lam hlam p q hd
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam _), Real.mul_rpow hlam.le hd.le]
    have := hG p q hd
    have hp := Real.rpow_pos_of_pos hlam ((2 : ℝ) - (n : ℝ))
    nlinarith
  · intro C u d' hC hu hub hdd p q hd
    have hk : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have b1 := X199w8A.inv_bound n hn C (u p) hC (hu p) (hub p)
    have b2 := X199w8A.inv_bound n hn C (u q) hC (hu q) (hub q)
    obtain ⟨h1, h2⟩ := hdd p q hd
    have b3 := X199w8A.dist_bound n hn C (d p q) (d' p q) hC hd h1 h2
    have hd' : 0 < d' p q := lt_of_lt_of_le (by positivity) h1
    have up := inv_pos.mpr (hu p)
    have uq := inv_pos.mpr (hu q)
    have hGb := hG p q hd
    have eC : C ^ (2 * ((n : ℝ) - 2)) = C ^ (((n : ℝ) - 2) / 2) * C ^ (((n : ℝ) - 2) / 2) * C ^ ((n : ℝ) - 2) := by
      rw [← Real.rpow_add hC, ← Real.rpow_add hC]; ring_nf
    rw [abs_mul, abs_mul, abs_of_pos up, abs_of_pos uq, eC]
    set a := C ^ (((n : ℝ) - 2) / 2)
    set c := C ^ ((n : ℝ) - 2)
    set D := d p q ^ ((2 : ℝ) - (n : ℝ))
    set D' := d' p q ^ ((2 : ℝ) - (n : ℝ))
    have hD : 0 ≤ D := (Real.rpow_pos_of_pos hd _).le
    have hD' : 0 ≤ D' := (Real.rpow_pos_of_pos hd' _).le
    have ha : 0 ≤ a := (Real.rpow_pos_of_pos hC _).le
    have hc : 0 ≤ c := (Real.rpow_pos_of_pos hC _).le
    have s1 : (u p)⁻¹ * (u q)⁻¹ ≤ a * a := mul_le_mul b1 b2 uq.le ha
    have s2 : |G p q| ≤ A * (c * D') := le_trans hGb (mul_le_mul_of_nonneg_left b3 hA)
    calc (u p)⁻¹ * (u q)⁻¹ * |G p q| ≤ (a * a) * (A * (c * D')) :=
          mul_le_mul s1 s2 (abs_nonneg _) (by positivity)
      _ = a * a * c * A * D' := by ring

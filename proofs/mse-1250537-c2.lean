import OMAStatements.S_mse_1250537_c2
import Mathlib

namespace V1Mse1250537

open OMA.S_mse_1250537_c2

noncomputable def zeta : ℂ := Complex.exp (2 * Complex.I * (Real.pi : ℂ) / 3)

theorem zeta_prim : IsPrimitiveRoot zeta 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have : (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ)) = 2 * Complex.I * (Real.pi : ℂ) / 3 := by
    push_cast; ring
  rw [this] at h; exact h

theorem zeta_sum : zeta ^ 2 + zeta + 1 = 0 := by
  have := zeta_prim.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

theorem zeta_cube : zeta ^ 3 = 1 := zeta_prim.pow_eq_one

theorem exp_neg_eq : Complex.exp (-2 * Complex.I * (Real.pi : ℂ) / 3) = zeta ^ 2 := by
  have h1 : zeta * Complex.exp (-2 * Complex.I * (Real.pi : ℂ) / 3) = 1 := by
    rw [zeta, ← Complex.exp_add]; ring_nf; simp
  have h3 := zeta_cube
  linear_combination zeta ^ 2 * h1 - Complex.exp (-2 * Complex.I * (Real.pi : ℂ) / 3) * h3

theorem pt_eq (q : ℤ × ℤ) : latticePt q = (q.1 : ℂ) * zeta ^ 2 + (q.2 : ℂ) * zeta := by
  rw [latticePt, exp_neg_eq]; rfl

/-- rotation by `e^(iπ/3) = -ζ²` on the lattice coordinates. -/
def rotE : {q : ℤ × ℤ // q ≠ (0, 0)} ≃ {q : ℤ × ℤ // q ≠ (0, 0)} where
  toFun q := ⟨(q.1.2, q.1.2 - q.1.1), by
    intro h; apply q.2; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
  invFun q := ⟨(q.1.1 - q.1.2, q.1.1), by
    intro h; apply q.2; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

def swapE : {q : ℤ × ℤ // q ≠ (0, 0)} ≃ {q : ℤ × ℤ // q ≠ (0, 0)} where
  toFun q := ⟨(q.1.2, q.1.1), by
    intro h; apply q.2; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
  invFun q := ⟨(q.1.2, q.1.1), by
    intro h; apply q.2; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

theorem rot_pt (q : {q : ℤ × ℤ // q ≠ (0, 0)}) :
    latticePt (rotE q).1 = (-zeta ^ 2) * latticePt q.1 := by
  rw [pt_eq, pt_eq]
  show ((q.1.2 : ℤ) : ℂ) * zeta ^ 2 + (((q.1.2 - q.1.1 : ℤ)) : ℂ) * zeta = _
  push_cast
  linear_combination (q.1.2 : ℂ) * zeta_sum + (q.1.2 : ℂ) * zeta_cube + ((q.1.1 : ℂ) * zeta) * zeta_cube

theorem u_pow_ne (k : ℕ) (hk : ¬ 6 ∣ k) : (-zeta ^ 2) ^ k ≠ 1 := by
  have h6 : (-zeta ^ 2) ^ 6 = 1 := by
    have := zeta_cube
    calc (-zeta ^ 2) ^ 6 = (zeta ^ 3) ^ 4 := by ring
      _ = 1 := by rw [this, one_pow]
  have hz1 : zeta ≠ 1 := zeta_prim.ne_one (by norm_num)
  have hs := zeta_sum
  have hc := zeta_cube
  have hk' : (-zeta ^ 2) ^ k = (-zeta ^ 2) ^ (k % 6) := by
    conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, h6, one_pow, one_mul]
  rw [hk']
  have hr : k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  intro h
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr] at h
  · -- -ζ² = 1
    have : zeta = 0 := by linear_combination hs + h
    rw [this] at hc; norm_num at hc
  · -- ζ⁴ = ζ = 1
    apply hz1; linear_combination h - zeta * hc
  · -- -ζ⁶ = -1 = 1
    have : (-zeta ^ 2) ^ 3 = -(zeta ^ 3) ^ 2 := by ring
    rw [this, hc] at h; norm_num at h
  · -- ζ⁸ = ζ² = 1, so ζ = ζ³ = 1... use ζ^2 = 1 and ζ^3 = 1
    have h2 : zeta ^ 2 = 1 := by linear_combination h - zeta ^ 2 * (zeta ^ 3 + 1) * hc
    apply hz1; linear_combination hc - zeta * h2
  · -- -ζ¹⁰ = -ζ = 1
    have h1 : zeta = -1 := by linear_combination -h - zeta * (zeta ^ 6 + zeta ^ 3 + 1) * hc
    rw [h1] at hs; norm_num at hs

end V1Mse1250537

open V1Mse1250537 OMA.S_mse_1250537_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_1250537_c2.main := by
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · have hre : latticeSum k = (1 / (-zeta ^ 2) ^ k) * latticeSum k := by
      unfold latticeSum
      rw [← tsum_mul_left, ← Equiv.tsum_eq rotE]
      congr 1; funext q
      rw [rot_pt, mul_pow, one_div_mul_one_div]
    have hu := u_pow_ne k hk
    have hu0 : (-zeta ^ 2) ^ k ≠ 0 := by
      exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (zeta_prim.ne_zero (by norm_num))))
    have : latticeSum k * ((-zeta ^ 2) ^ k - 1) = 0 := by
      field_simp at hre; linear_combination hre
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hu
  · have hconj : (starRingEnd ℂ) (latticeSum k) = latticeSum k := by
      unfold latticeSum
      rw [← Complex.star_def, tsum_star, ← Equiv.tsum_eq swapE]
      congr 1; funext q
      simp only [star_div₀, star_one, star_pow]
      congr 2
      show star (latticePt (q.1.2, q.1.1)) = _
      rw [latticePt, latticePt, Complex.star_def, map_add, map_mul, map_mul, ← Complex.exp_conj,
        ← Complex.exp_conj]
      simp only [map_intCast, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      ring_nf
    exact Complex.conj_eq_iff_im.mp hconj

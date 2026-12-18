import OMAStatements.S_mo_435255
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

namespace OMA.P_mo_435255

open OMA.S_mo_435255

/-! ### Basic vector identities in `ℝ³` -/

lemma dot3_nonneg (x : Fin 3 → ℝ) : 0 ≤ dot3 x x := by
  unfold dot3
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma norm3_sq (x : Fin 3 → ℝ) : (norm3 x) ^ 2 = dot3 x x :=
  Real.sq_sqrt (dot3_nonneg x)

lemma norm3_nonneg (x : Fin 3 → ℝ) : 0 ≤ norm3 x :=
  Real.sqrt_nonneg _

lemma norm3_eq_zero_iff (x : Fin 3 → ℝ) : norm3 x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [norm3, Real.sqrt_eq_zero (dot3_nonneg x)]
  unfold dot3
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    ring

lemma dot3_cross3_eq_sq (u v w : Fin 3 → ℝ) :
    dot3 (cross3 v w) (cross3 (cross3 w u) (cross3 u v)) = (dot3 u (cross3 v w)) ^ 2 := by
  unfold dot3 cross3
  dsimp only
  ring

lemma lagrange_cross3 (a b : Fin 3 → ℝ) :
    dot3 (cross3 a b) (cross3 a b) = dot3 a a * dot3 b b - (dot3 a b) ^ 2 := by
  unfold dot3 cross3
  dsimp only
  ring

lemma cross3_cross3_triple (u v w : Fin 3 → ℝ) (k : Fin 3) :
    cross3 (cross3 w u) (cross3 u v) k = dot3 u (cross3 v w) * u k := by
  fin_cases k <;> unfold dot3 cross3 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma cross3_N3_N1 (u v w : Fin 3 → ℝ) (k : Fin 3) :
    cross3 (cross3 u v) (cross3 v w) k = dot3 u (cross3 v w) * v k := by
  fin_cases k <;> unfold dot3 cross3 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma cross3_N1_N2 (u v w : Fin 3 → ℝ) (k : Fin 3) :
    cross3 (cross3 v w) (cross3 w u) k = dot3 u (cross3 v w) * w k := by
  fin_cases k <;> unfold dot3 cross3 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma cross3_N0_N1 (u v w : Fin 3 → ℝ) (k : Fin 3) :
    cross3 (fun r => -(cross3 v w r + cross3 w u r + cross3 u v r)) (cross3 v w) k =
      dot3 u (cross3 v w) * (w k - v k) := by
  fin_cases k <;> unfold dot3 cross3 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma cross3_N0_N2 (u v w : Fin 3 → ℝ) (k : Fin 3) :
    cross3 (fun r => -(cross3 v w r + cross3 w u r + cross3 u v r)) (cross3 w u) k =
      dot3 u (cross3 v w) * (u k - w k) := by
  fin_cases k <;> unfold dot3 cross3 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma cross3_N0_N3 (u v w : Fin 3 → ℝ) (k : Fin 3) :
    cross3 (fun r => -(cross3 v w r + cross3 w u r + cross3 u v r)) (cross3 u v) k =
      dot3 u (cross3 v w) * (v k - u k) := by
  fin_cases k <;> unfold dot3 cross3 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

lemma det3_le_diag (a b c d e f : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hminor : 0 ≤ a * b - d ^ 2) :
    a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 ≤ a * b * c := by
  have hid :
      a * (a * b * c - (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2)) =
        (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 + a * c * d ^ 2 := by ring
  have hrhs : 0 ≤ (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 + a * c * d ^ 2 := by positivity
  nlinarith

lemma det3_eq_diag_imp (a b c d e f : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hminor : 0 ≤ a * b - d ^ 2)
    (heq : a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = a * b * c) :
    d = 0 ∧ e = 0 ∧ f = 0 := by
  have hid :
      a * (a * b * c - (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2)) =
        (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 + a * c * d ^ 2 := by ring
  have hzero : (a * f - d * e) ^ 2 + (a * b - d ^ 2) * e ^ 2 + a * c * d ^ 2 = 0 := by
    rw [heq, sub_self, mul_zero] at hid
    exact hid.symm
  have hac : 0 < a * c := mul_pos ha hc
  have hd2 : d ^ 2 = 0 := by
    nlinarith [sq_nonneg (a * f - d * e), mul_nonneg hminor (sq_nonneg e), sq_nonneg d]
  have hd : d = 0 := sq_eq_zero_iff.mp hd2
  have hminor_pos : 0 < a * b - d ^ 2 := by rw [hd]; nlinarith
  have he2 : e ^ 2 = 0 := by
    nlinarith [sq_nonneg (a * f - d * e), sq_nonneg e]
  have he : e = 0 := sq_eq_zero_iff.mp he2
  have haf2 : (a * f - d * e) ^ 2 = 0 := by
    rw [hd, he] at hzero
    nlinarith
  have haf : a * f - d * e = 0 := sq_eq_zero_iff.mp haf2
  rw [hd, he] at haf
  have hf : f = 0 := by nlinarith
  exact ⟨hd, he, hf⟩

lemma combine_ineq (S P det D : ℝ) (hS : 0 < S) (hP : 0 < P)
    (hdet : det = D ^ 4 * S / P) (h1 : 27 * det ≤ S ^ 3) (h2 : 256 * P ≤ S ^ 4) :
    48 * Real.sqrt 3 * D ^ 2 ≤ S ^ 3 := by
  have h1' : 27 * D ^ 4 * S ≤ S ^ 3 * P := by
    rw [hdet] at h1
    have := (div_le_iff₀ hP).mp (by linarith : D ^ 4 * S / P ≤ S ^ 3 / 27)
    linarith
  have h2' : 256 * (27 * D ^ 4 * S) ≤ S ^ 3 * S ^ 4 := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ S ^ 3 by positivity)
    linarith
  have h6912 : 6912 * D ^ 4 ≤ S ^ 6 := by
    have : 6912 * D ^ 4 * S ≤ S ^ 6 * S := by linarith
    exact le_of_mul_le_mul_right this hS
  have hsq : (48 * Real.sqrt 3 * D ^ 2) ^ 2 ≤ (S ^ 3) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  nlinarith [sq_nonneg (48 * Real.sqrt 3 * D ^ 2 - S ^ 3), Real.sqrt_nonneg 3]

lemma combine_eq (S P det diag D : ℝ) (hS : 0 < S) (hP : 0 < P)
    (hdet : det = D ^ 4 * S / P) (hdet_le : det ≤ diag)
    (h1 : 27 * diag ≤ S ^ 3) (h2 : 256 * P ≤ S ^ 4) (heq : S ^ 6 = 6912 * D ^ 4) :
    det = diag ∧ 27 * diag = S ^ 3 ∧ 256 * P = S ^ 4 := by
  have hmul : 27 * det * P = 27 * D ^ 4 * S := by
    rw [hdet]; field_simp [ne_of_gt hP]
  have h27det_le : 27 * det ≤ S ^ 3 := by linarith
  have hA : 256 * (27 * det * P) ≤ 256 * (S ^ 3 * P) := by
    have := mul_le_mul_of_nonneg_right h27det_le (le_of_lt hP)
    linarith
  have hB : 256 * (S ^ 3 * P) ≤ S ^ 3 * S ^ 4 := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ S ^ 3 by positivity)
    linarith
  have htot : 256 * (27 * det * P) = S ^ 3 * S ^ 4 := by
    rw [hmul]
    calc 256 * (27 * D ^ 4 * S) = (6912 * D ^ 4) * S := by ring
      _ = S ^ 6 * S := by rw [heq]
      _ = S ^ 3 * S ^ 4 := by ring
  have h27det_eq : 27 * det = S ^ 3 := by nlinarith
  have hP_eq : 256 * P = S ^ 4 := by
    have hS3_pos : 0 < S ^ 3 := by positivity
    have : S ^ 3 * (256 * P) = S ^ 3 * S ^ 4 := by linarith
    exact mul_left_cancel₀ (ne_of_gt hS3_pos) this
  exact ⟨by linarith, by linarith, hP_eq⟩

/-! ### 3×3 PSD determinant inequality and AM-GM -/

lemma amgm3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  have hid :
      2 * ((a + b + c) ^ 3 - 27 * a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
        6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    ring
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b)),
    mul_nonneg (show 0 ≤ a + b + c by linarith)
      (show 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 by positivity)]

lemma amgm3_eq (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : 27 * a * b * c = (a + b + c) ^ 3) :
    a = b ∧ b = c := by
  have hid :
      2 * ((a + b + c) ^ 3 - 27 * a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
        6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    ring
  have hzero :
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
      6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) = 0 := by
    linarith
  have h1 : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
    have hnonneg : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma amgm4 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by nlinarith [sq_nonneg (a + b - (c + d))]
  have h4 : 16 * a * b * c * d ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have h5 : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  nlinarith

lemma amgm4_eq (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (heq : 256 * a * b * c * d = (a + b + c + d) ^ 4) :
    a = b ∧ b = c ∧ c = d := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by nlinarith [sq_nonneg (a + b - (c + d))]
  have h4 : 16 * a * b * c * d ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have h5 : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h4eq : 16 * a * b * c * d = (a + b) ^ 2 * (c + d) ^ 2 := by nlinarith
  have heq1 : 4 * a * b = (a + b) ^ 2 := by
    by_contra hne
    have hlt : 4 * a * b < (a + b) ^ 2 := lt_of_le_of_ne h1 hne
    have hmul : (4 * a * b) * (4 * c * d) < (a + b) ^ 2 * (4 * c * d) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have hmul2 : (a + b) ^ 2 * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have heq2 : 4 * c * d = (c + d) ^ 2 := by
    by_contra hne
    have hlt : 4 * c * d < (c + d) ^ 2 := lt_of_le_of_ne h2 hne
    have hmul : (a + b) ^ 2 * (4 * c * d) < (a + b) ^ 2 * (c + d) ^ 2 :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith
  have heq3 : 4 * (a + b) * (c + d) = (a + b + c + d) ^ 2 := by
    have hsq : (4 * (a + b) * (c + d)) ^ 2 = ((a + b + c + d) ^ 2) ^ 2 := by nlinarith
    have hdiff : (4 * (a + b) * (c + d) - (a + b + c + d) ^ 2) *
        (4 * (a + b) * (c + d) + (a + b + c + d) ^ 2) = 0 := by linarith
    have hpos : 0 < 4 * (a + b) * (c + d) + (a + b + c + d) ^ 2 := by positivity
    linarith [(mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos)]
  have hab : a = b := by nlinarith [sq_nonneg (a - b)]
  have hcd : c = d := by nlinarith [sq_nonneg (c - d)]
  have habcd : a + b = c + d := by nlinarith [sq_nonneg (a + b - (c + d))]
  exact ⟨hab, by linarith, hcd⟩

/-- Cauchy-Binet identity for the `3 × 3` matrix `M = ∑_{i=0}^3 w_i w_i^T`. -/
lemma cauchy_binet_3x4 (w0 w1 w2 w3 : Fin 3 → ℝ) :
    let m00 := w0 0 ^ 2 + w1 0 ^ 2 + w2 0 ^ 2 + w3 0 ^ 2
    let m11 := w0 1 ^ 2 + w1 1 ^ 2 + w2 1 ^ 2 + w3 1 ^ 2
    let m22 := w0 2 ^ 2 + w1 2 ^ 2 + w2 2 ^ 2 + w3 2 ^ 2
    let m01 := w0 0 * w0 1 + w1 0 * w1 1 + w2 0 * w2 1 + w3 0 * w3 1
    let m02 := w0 0 * w0 2 + w1 0 * w1 2 + w2 0 * w2 2 + w3 0 * w3 2
    let m12 := w0 1 * w0 2 + w1 1 * w1 2 + w2 1 * w2 2 + w3 1 * w3 2
    m00 * m11 * m22 + 2 * m01 * m02 * m12 - m00 * m12 ^ 2 - m11 * m02 ^ 2 - m22 * m01 ^ 2 =
      (dot3 w1 (cross3 w2 w3)) ^ 2 + (dot3 w0 (cross3 w2 w3)) ^ 2 +
      (dot3 w0 (cross3 w1 w3)) ^ 2 + (dot3 w0 (cross3 w1 w2)) ^ 2 := by
  unfold dot3 cross3
  dsimp only
  ring

/-- `m00 * m11 - m01^2 ≥ 0` for `M = ∑ w_i w_i^T`. -/
lemma minor_2x2_nonneg (w0 w1 w2 w3 : Fin 3 → ℝ) :
    let m00 := w0 0 ^ 2 + w1 0 ^ 2 + w2 0 ^ 2 + w3 0 ^ 2
    let m11 := w0 1 ^ 2 + w1 1 ^ 2 + w2 1 ^ 2 + w3 1 ^ 2
    let m01 := w0 0 * w0 1 + w1 0 * w1 1 + w2 0 * w2 1 + w3 0 * w3 1
    0 ≤ m00 * m11 - m01 ^ 2 := by
  dsimp only
  have hid :
      (w0 0 ^ 2 + w1 0 ^ 2 + w2 0 ^ 2 + w3 0 ^ 2) *
        (w0 1 ^ 2 + w1 1 ^ 2 + w2 1 ^ 2 + w3 1 ^ 2) -
        (w0 0 * w0 1 + w1 0 * w1 1 + w2 0 * w2 1 + w3 0 * w3 1) ^ 2 =
      (w0 0 * w1 1 - w0 1 * w1 0) ^ 2 + (w0 0 * w2 1 - w0 1 * w2 0) ^ 2 +
      (w0 0 * w3 1 - w0 1 * w3 0) ^ 2 + (w1 0 * w2 1 - w1 1 * w2 0) ^ 2 +
      (w1 0 * w3 1 - w1 1 * w3 0) ^ 2 + (w2 0 * w3 1 - w2 1 * w3 0) ^ 2 := by
    ring
  rw [hid]
  positivity

lemma sq4_eq_zero (x0 x1 x2 x3 : ℝ) (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]

set_option maxHeartbeats 800000 in
/-- Core tetrahedral isoperimetric inequality + equality characterization in terms of face normals. -/
lemma tetra_ineq_main (p : Fin 4 → (Fin 3 → ℝ)) :
    216 * Real.sqrt 3 * (tetraVol p) ^ 2 ≤ (tetraArea p) ^ 3 := by
  set u := vecSub (p 1) (p 0)
  set v := vecSub (p 2) (p 0)
  set w := vecSub (p 3) (p 0)
  set D := dot3 u (cross3 v w)
  have hvol : tetraVol p = |D| / 6 := rfl
  by_cases hD : D = 0
  · rw [hvol, hD, abs_zero, zero_div]
    have hA : 0 ≤ tetraArea p := by
      unfold tetraArea triArea
      linarith [norm3_nonneg (cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1))),
        norm3_nonneg (cross3 (vecSub (p 2) (p 0)) (vecSub (p 3) (p 0))),
        norm3_nonneg (cross3 (vecSub (p 3) (p 0)) (vecSub (p 1) (p 0))),
        norm3_nonneg (cross3 (vecSub (p 1) (p 0)) (vecSub (p 2) (p 0)))]
    nlinarith [pow_nonneg hA 3]
  -- Non-degenerate case: `D ≠ 0`, so all four face areas are strictly positive!
  set N1 := cross3 v w
  set N2 := cross3 w u
  set N3 := cross3 u v
  set N0 : Fin 3 → ℝ := fun k => -(N1 k + N2 k + N3 k)
  have hN0_eq : ∀ k, cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) k = -N0 k := by
    intro k
    fin_cases k <;> unfold N0 N1 N2 N3 u v w vecSub cross3 <;> dsimp only <;> ring
  set a0 := norm3 N0
  set a1 := norm3 N1
  set a2 := norm3 N2
  set a3 := norm3 N3
  have ha0_eq : triArea (p 1) (p 2) (p 3) = a0 / 2 := by
    unfold triArea a0 norm3 dot3
    congr 2
    have h0 := hN0_eq 0; have h1 := hN0_eq 1; have h2 := hN0_eq 2
    rw [h0, h1, h2]
    ring
  have harea : tetraArea p = (a0 + a1 + a2 + a3) / 2 := by
    unfold tetraArea
    rw [ha0_eq]
    have ha1 : triArea (p 0) (p 2) (p 3) = a1 / 2 := rfl
    have ha2 : triArea (p 0) (p 3) (p 1) = a2 / 2 := rfl
    have ha3 : triArea (p 0) (p 1) (p 2) = a3 / 2 := rfl
    rw [ha1, ha2, ha3]
    ring
  -- Show `a0, a1, a2, a3 > 0` from `D ≠ 0`.
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have htri123 : dot3 N1 (cross3 N2 N3) = D ^ 2 := dot3_cross3_eq_sq u v w
  have htri023 : dot3 N0 (cross3 N2 N3) = -D ^ 2 := by
    have : dot3 N0 (cross3 N2 N3) = -dot3 N1 (cross3 N2 N3) := by
      unfold dot3 cross3 N0 N1 N2 N3; dsimp only; ring
    rw [this, htri123]
  have htri013 : dot3 N0 (cross3 N1 N3) = D ^ 2 := by
    have : dot3 N0 (cross3 N1 N3) = dot3 N1 (cross3 N2 N3) := by
      unfold dot3 cross3 N0 N1 N2 N3; dsimp only; ring
    rw [this, htri123]
  have htri012 : dot3 N0 (cross3 N1 N2) = -D ^ 2 := by
    have : dot3 N0 (cross3 N1 N2) = -dot3 N1 (cross3 N2 N3) := by
      unfold dot3 cross3 N0 N1 N2 N3; dsimp only; ring
    rw [this, htri123]
  have ha0_pos : 0 < a0 := by
    by_contra h
    have h0 : a0 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N0)
    rcases (norm3_eq_zero_iff N0).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N0 (cross3 N2 N3) = 0 := by unfold dot3; rw [c0, c1, c2]; ring
    linarith
  have ha1_pos : 0 < a1 := by
    by_contra h
    have h0 : a1 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N1)
    rcases (norm3_eq_zero_iff N1).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N1 (cross3 N2 N3) = 0 := by unfold dot3; rw [c0, c1, c2]; ring
    linarith
  have ha2_pos : 0 < a2 := by
    by_contra h
    have h0 : a2 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N2)
    rcases (norm3_eq_zero_iff N2).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N1 (cross3 N2 N3) = 0 := by unfold dot3 cross3; rw [c0, c1, c2]; dsimp only; ring
    linarith
  have ha3_pos : 0 < a3 := by
    by_contra h
    have h0 : a3 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N3)
    rcases (norm3_eq_zero_iff N3).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N1 (cross3 N2 N3) = 0 := by unfold dot3 cross3; rw [c0, c1, c2]; dsimp only; ring
    linarith
  -- Define `w_i = N_i / √a_i` and apply Cauchy-Binet + PSD determinant bound + AM-GM!
  set w0 : Fin 3 → ℝ := fun k => N0 k / Real.sqrt a0
  set w1 : Fin 3 → ℝ := fun k => N1 k / Real.sqrt a1
  set w2 : Fin 3 → ℝ := fun k => N2 k / Real.sqrt a2
  set w3 : Fin 3 → ℝ := fun k => N3 k / Real.sqrt a3
  set m00 := w0 0 ^ 2 + w1 0 ^ 2 + w2 0 ^ 2 + w3 0 ^ 2
  set m11 := w0 1 ^ 2 + w1 1 ^ 2 + w2 1 ^ 2 + w3 1 ^ 2
  set m22 := w0 2 ^ 2 + w1 2 ^ 2 + w2 2 ^ 2 + w3 2 ^ 2
  set m01 := w0 0 * w0 1 + w1 0 * w1 1 + w2 0 * w2 1 + w3 0 * w3 1
  set m02 := w0 0 * w0 2 + w1 0 * w1 2 + w2 0 * w2 2 + w3 0 * w3 2
  set m12 := w0 1 * w0 2 + w1 1 * w1 2 + w2 1 * w2 2 + w3 1 * w3 2
  set detM := m00 * m11 * m22 + 2 * m01 * m02 * m12 - m00 * m12 ^ 2 - m11 * m02 ^ 2 - m22 * m01 ^ 2
  have htr : m00 + m11 + m22 = a0 + a1 + a2 + a3 := by
    have h0 : w0 0 ^ 2 + w0 1 ^ 2 + w0 2 ^ 2 = a0 := by
      simp only [w0, div_pow, Real.sq_sqrt (le_of_lt ha0_pos)]
      have hsq : N0 0 ^ 2 + N0 1 ^ 2 + N0 2 ^ 2 = a0 ^ 2 := by
        simpa [dot3, sq] using (norm3_sq N0).symm
      field_simp [ne_of_gt ha0_pos]
      linarith
    have h1 : w1 0 ^ 2 + w1 1 ^ 2 + w1 2 ^ 2 = a1 := by
      simp only [w1, div_pow, Real.sq_sqrt (le_of_lt ha1_pos)]
      have hsq : N1 0 ^ 2 + N1 1 ^ 2 + N1 2 ^ 2 = a1 ^ 2 := by
        simpa [dot3, sq] using (norm3_sq N1).symm
      field_simp [ne_of_gt ha1_pos]
      linarith
    have h2 : w2 0 ^ 2 + w2 1 ^ 2 + w2 2 ^ 2 = a2 := by
      simp only [w2, div_pow, Real.sq_sqrt (le_of_lt ha2_pos)]
      have hsq : N2 0 ^ 2 + N2 1 ^ 2 + N2 2 ^ 2 = a2 ^ 2 := by
        simpa [dot3, sq] using (norm3_sq N2).symm
      field_simp [ne_of_gt ha2_pos]
      linarith
    have h3 : w3 0 ^ 2 + w3 1 ^ 2 + w3 2 ^ 2 = a3 := by
      simp only [w3, div_pow, Real.sq_sqrt (le_of_lt ha3_pos)]
      have hsq : N3 0 ^ 2 + N3 1 ^ 2 + N3 2 ^ 2 = a3 ^ 2 := by
        simpa [dot3, sq] using (norm3_sq N3).symm
      field_simp [ne_of_gt ha3_pos]
      linarith
    linarith
  have hdet_eq : detM = D ^ 4 * (a0 + a1 + a2 + a3) / (a0 * a1 * a2 * a3) := by
    have hcb := cauchy_binet_3x4 w0 w1 w2 w3
    have h123 : (dot3 w1 (cross3 w2 w3)) ^ 2 = D ^ 4 / (a1 * a2 * a3) := by
      have : dot3 w1 (cross3 w2 w3) =
          dot3 N1 (cross3 N2 N3) / (Real.sqrt a1 * Real.sqrt a2 * Real.sqrt a3) := by
        unfold dot3 cross3 w1 w2 w3; dsimp only; ring
      rw [this, htri123, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha1_pos),
        Real.sq_sqrt (le_of_lt ha2_pos), Real.sq_sqrt (le_of_lt ha3_pos)]
      ring
    have h023 : (dot3 w0 (cross3 w2 w3)) ^ 2 = D ^ 4 / (a0 * a2 * a3) := by
      have : dot3 w0 (cross3 w2 w3) =
          dot3 N0 (cross3 N2 N3) / (Real.sqrt a0 * Real.sqrt a2 * Real.sqrt a3) := by
        unfold dot3 cross3 w0 w2 w3; dsimp only; ring
      rw [this, htri023, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha0_pos),
        Real.sq_sqrt (le_of_lt ha2_pos), Real.sq_sqrt (le_of_lt ha3_pos)]
      ring
    have h013 : (dot3 w0 (cross3 w1 w3)) ^ 2 = D ^ 4 / (a0 * a1 * a3) := by
      have : dot3 w0 (cross3 w1 w3) =
          dot3 N0 (cross3 N1 N3) / (Real.sqrt a0 * Real.sqrt a1 * Real.sqrt a3) := by
        unfold dot3 cross3 w0 w1 w3; dsimp only; ring
      rw [this, htri013, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha0_pos),
        Real.sq_sqrt (le_of_lt ha1_pos), Real.sq_sqrt (le_of_lt ha3_pos)]
      ring
    have h012 : (dot3 w0 (cross3 w1 w2)) ^ 2 = D ^ 4 / (a0 * a1 * a2) := by
      have : dot3 w0 (cross3 w1 w2) =
          dot3 N0 (cross3 N1 N2) / (Real.sqrt a0 * Real.sqrt a1 * Real.sqrt a2) := by
        unfold dot3 cross3 w0 w1 w2; dsimp only; ring
      rw [this, htri012, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha0_pos),
        Real.sq_sqrt (le_of_lt ha1_pos), Real.sq_sqrt (le_of_lt ha2_pos)]
      ring
    change m00 * m11 * m22 + 2 * m01 * m02 * m12 - m00 * m12 ^ 2 - m11 * m02 ^ 2 - m22 * m01 ^ 2 = _
    rw [hcb, h123, h023, h013, h012]
    field_simp [ne_of_gt ha0_pos, ne_of_gt ha1_pos, ne_of_gt ha2_pos, ne_of_gt ha3_pos]
  have hdet_pos : 0 < detM := by
    rw [hdet_eq]
    positivity
  have hm00_pos : 0 < m00 := by
    by_contra h
    have h0 : m00 = 0 := le_antisymm (not_lt.mp h) (by positivity)
    have h00 : w0 0 = 0 ∧ w1 0 = 0 ∧ w2 0 = 0 ∧ w3 0 = 0 :=
      sq4_eq_zero (w0 0) (w1 0) (w2 0) (w3 0) h0
    have hm01_0 : m01 = 0 := by simp only [m01, h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]; ring
    have hm02_0 : m02 = 0 := by simp only [m02, h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]; ring
    have hdet0 : detM = 0 := by simp only [detM, h0, hm01_0, hm02_0]; ring
    linarith
  have hminor : 0 ≤ m00 * m11 - m01 ^ 2 := minor_2x2_nonneg w0 w1 w2 w3
  have hdet_le_diag : detM ≤ m00 * m11 * m22 :=
    det3_le_diag m00 m11 m22 m01 m02 m12 hm00_pos (by positivity) hminor
  have hamgm3 : 27 * detM ≤ (a0 + a1 + a2 + a3) ^ 3 := by
    rw [← htr]
    have h3 := amgm3 m00 m11 m22 (by positivity) (by positivity) (by positivity)
    linarith
  have hamgm4 : 256 * a0 * a1 * a2 * a3 ≤ (a0 + a1 + a2 + a3) ^ 4 :=
    amgm4 a0 a1 a2 a3 (le_of_lt ha0_pos) (le_of_lt ha1_pos) (le_of_lt ha2_pos) (le_of_lt ha3_pos)
  have hS_pos : 0 < a0 + a1 + a2 + a3 := by linarith
  have hprod_pos : 0 < a0 * a1 * a2 * a3 := by positivity
  have hlin : 48 * Real.sqrt 3 * D ^ 2 ≤ (a0 + a1 + a2 + a3) ^ 3 :=
    combine_ineq (a0 + a1 + a2 + a3) (a0 * a1 * a2 * a3) detM D hS_pos hprod_pos hdet_eq hamgm3
      (by simpa only [mul_assoc] using hamgm4)
  rw [hvol, harea, div_pow, div_pow, sq_abs]
  linarith

lemma dot_neg_of_iso (a0 : ℝ) (X Y Z W : Fin 3 → ℝ)
    (hsum : ∀ r, X r + Y r + Z r + W r = 0)
    (hXX : dot3 X X = a0 ^ 2)
    (hMX : ∀ r, dot3 X X * X r + dot3 Y X * Y r + dot3 Z X * Z r + dot3 W X * W r =
      (4 * a0 ^ 2 / 3) * X r)
    (hdet : dot3 Y (cross3 Z W) ≠ 0) :
    dot3 Y X = -a0 ^ 2 / 3 ∧ dot3 Z X = -a0 ^ 2 / 3 ∧ dot3 W X = -a0 ^ 2 / 3 := by
  set cY := dot3 Y X + a0 ^ 2 / 3
  set cZ := dot3 Z X + a0 ^ 2 / 3
  set cW := dot3 W X + a0 ^ 2 / 3
  have hlin : ∀ r, cY * Y r + cZ * Z r + cW * W r = 0 := by
    intro r
    have h1 := hMX r
    have h2 := hsum r
    rw [hXX] at h1
    have h3 : X r = -(Y r + Z r + W r) := by linarith
    rw [h3] at h1
    dsimp only [cY, cZ, cW]
    linarith
  have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2
  have hcY : cY * dot3 Y (cross3 Z W) = 0 := by
    have hid : cY * dot3 Y (cross3 Z W) =
        (cY * Y 0 + cZ * Z 0 + cW * W 0) * cross3 Z W 0 +
        (cY * Y 1 + cZ * Z 1 + cW * W 1) * cross3 Z W 1 +
        (cY * Y 2 + cZ * Z 2 + cW * W 2) * cross3 Z W 2 := by
      unfold dot3 cross3; dsimp only; ring
    rw [hid, h0, h1, h2]; ring
  have hcZ : cZ * dot3 Z (cross3 W Y) = 0 := by
    have hid : cZ * dot3 Z (cross3 W Y) =
        (cY * Y 0 + cZ * Z 0 + cW * W 0) * cross3 W Y 0 +
        (cY * Y 1 + cZ * Z 1 + cW * W 1) * cross3 W Y 1 +
        (cY * Y 2 + cZ * Z 2 + cW * W 2) * cross3 W Y 2 := by
      unfold dot3 cross3; dsimp only; ring
    rw [hid, h0, h1, h2]; ring
  have hcW : cW * dot3 W (cross3 Y Z) = 0 := by
    have hid : cW * dot3 W (cross3 Y Z) =
        (cY * Y 0 + cZ * Z 0 + cW * W 0) * cross3 Y Z 0 +
        (cY * Y 1 + cZ * Z 1 + cW * W 1) * cross3 Y Z 1 +
        (cY * Y 2 + cZ * Z 2 + cW * W 2) * cross3 Y Z 2 := by
      unfold dot3 cross3; dsimp only; ring
    rw [hid, h0, h1, h2]; ring
  have hdetZ : dot3 Z (cross3 W Y) = dot3 Y (cross3 Z W) := by unfold dot3 cross3; dsimp only; ring
  have hdetW : dot3 W (cross3 Y Z) = dot3 Y (cross3 Z W) := by unfold dot3 cross3; dsimp only; ring
  rw [hdetZ] at hcZ; rw [hdetW] at hcW
  have hcY0 : dot3 Y X + a0 ^ 2 / 3 = 0 := (mul_eq_zero.mp hcY).resolve_right hdet
  have hcZ0 : dot3 Z X + a0 ^ 2 / 3 = 0 := (mul_eq_zero.mp hcZ).resolve_right hdet
  have hcW0 : dot3 W X + a0 ^ 2 / 3 = 0 := (mul_eq_zero.mp hcW).resolve_right hdet
  exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1600000 in
/-- Rigidity: for a non-degenerate tetrahedron, equality holds iff all 6 edges have equal length. -/
lemma tetra_rigidity (p : Fin 4 → (Fin 3 → ℝ)) (hvol_pos : 0 < tetraVol p) :
    (tetraArea p) ^ 3 = 216 * Real.sqrt 3 * (tetraVol p) ^ 2 ↔
      ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
        norm3 (vecSub (p (σ i)) (p (σ j))) = norm3 (vecSub (p i) (p j)) := by
  set u := vecSub (p 1) (p 0)
  set v := vecSub (p 2) (p 0)
  set w := vecSub (p 3) (p 0)
  set D := dot3 u (cross3 v w)
  have hvol : tetraVol p = |D| / 6 := rfl
  have hD : D ≠ 0 := by
    intro h0
    rw [hvol, h0, abs_zero, zero_div] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  set N1 := cross3 v w
  set N2 := cross3 w u
  set N3 := cross3 u v
  set N0 : Fin 3 → ℝ := fun k => -(N1 k + N2 k + N3 k)
  have hN0_eq : ∀ k, cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) k = -N0 k := by
    intro k
    fin_cases k <;> unfold N0 N1 N2 N3 u v w vecSub cross3 <;> dsimp only <;> ring
  set a0 := norm3 N0
  set a1 := norm3 N1
  set a2 := norm3 N2
  set a3 := norm3 N3
  have ha0_eq : triArea (p 1) (p 2) (p 3) = a0 / 2 := by
    unfold triArea a0 norm3 dot3
    congr 2
    have h0 := hN0_eq 0; have h1 := hN0_eq 1; have h2 := hN0_eq 2
    rw [h0, h1, h2]
    ring
  have harea : tetraArea p = (a0 + a1 + a2 + a3) / 2 := by
    unfold tetraArea
    rw [ha0_eq]
    have ha1 : triArea (p 0) (p 2) (p 3) = a1 / 2 := rfl
    have ha2 : triArea (p 0) (p 3) (p 1) = a2 / 2 := rfl
    have ha3 : triArea (p 0) (p 1) (p 2) = a3 / 2 := rfl
    rw [ha1, ha2, ha3]
    ring
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have htri123 : dot3 N1 (cross3 N2 N3) = D ^ 2 := dot3_cross3_eq_sq u v w
  have htri023 : dot3 N0 (cross3 N2 N3) = -D ^ 2 := by
    have : dot3 N0 (cross3 N2 N3) = -dot3 N1 (cross3 N2 N3) := by
      unfold dot3 cross3 N0 N1 N2 N3; dsimp only; ring
    rw [this, htri123]
  have htri013 : dot3 N0 (cross3 N1 N3) = D ^ 2 := by
    have : dot3 N0 (cross3 N1 N3) = dot3 N1 (cross3 N2 N3) := by
      unfold dot3 cross3 N0 N1 N2 N3; dsimp only; ring
    rw [this, htri123]
  have htri012 : dot3 N0 (cross3 N1 N2) = -D ^ 2 := by
    have : dot3 N0 (cross3 N1 N2) = -dot3 N1 (cross3 N2 N3) := by
      unfold dot3 cross3 N0 N1 N2 N3; dsimp only; ring
    rw [this, htri123]
  have ha0_pos : 0 < a0 := by
    by_contra h
    have h0 : a0 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N0)
    rcases (norm3_eq_zero_iff N0).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N0 (cross3 N2 N3) = 0 := by unfold dot3; rw [c0, c1, c2]; ring
    linarith
  have ha1_pos : 0 < a1 := by
    by_contra h
    have h0 : a1 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N1)
    rcases (norm3_eq_zero_iff N1).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N1 (cross3 N2 N3) = 0 := by unfold dot3; rw [c0, c1, c2]; ring
    linarith
  have ha2_pos : 0 < a2 := by
    by_contra h
    have h0 : a2 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N2)
    rcases (norm3_eq_zero_iff N2).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N1 (cross3 N2 N3) = 0 := by unfold dot3 cross3; rw [c0, c1, c2]; dsimp only; ring
    linarith
  have ha3_pos : 0 < a3 := by
    by_contra h
    have h0 : a3 = 0 := le_antisymm (not_lt.mp h) (norm3_nonneg N3)
    rcases (norm3_eq_zero_iff N3).mp h0 with ⟨c0, c1, c2⟩
    have : dot3 N1 (cross3 N2 N3) = 0 := by unfold dot3 cross3; rw [c0, c1, c2]; dsimp only; ring
    linarith
  constructor
  · -- Forward direction: equality implies all 6 edges have the same length.
    intro heq
    have h6912 : (a0 + a1 + a2 + a3) ^ 6 = 6912 * D ^ 4 := by
      have h1 : (a0 + a1 + a2 + a3) ^ 3 = 48 * Real.sqrt 3 * D ^ 2 := by
        rw [hvol, harea, div_pow, div_pow, sq_abs] at heq
        linarith
      have h2 := congrArg (fun x => x ^ 2) h1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2
      linarith
    set w0 : Fin 3 → ℝ := fun k => N0 k / Real.sqrt a0
    set w1 : Fin 3 → ℝ := fun k => N1 k / Real.sqrt a1
    set w2 : Fin 3 → ℝ := fun k => N2 k / Real.sqrt a2
    set w3 : Fin 3 → ℝ := fun k => N3 k / Real.sqrt a3
    set m00 := w0 0 ^ 2 + w1 0 ^ 2 + w2 0 ^ 2 + w3 0 ^ 2
    set m11 := w0 1 ^ 2 + w1 1 ^ 2 + w2 1 ^ 2 + w3 1 ^ 2
    set m22 := w0 2 ^ 2 + w1 2 ^ 2 + w2 2 ^ 2 + w3 2 ^ 2
    set m01 := w0 0 * w0 1 + w1 0 * w1 1 + w2 0 * w2 1 + w3 0 * w3 1
    set m02 := w0 0 * w0 2 + w1 0 * w1 2 + w2 0 * w2 2 + w3 0 * w3 2
    set m12 := w0 1 * w0 2 + w1 1 * w1 2 + w2 1 * w2 2 + w3 1 * w3 2
    set detM := m00 * m11 * m22 + 2 * m01 * m02 * m12 - m00 * m12 ^ 2 - m11 * m02 ^ 2 - m22 * m01 ^ 2
    have htr : m00 + m11 + m22 = a0 + a1 + a2 + a3 := by
      have h0 : w0 0 ^ 2 + w0 1 ^ 2 + w0 2 ^ 2 = a0 := by
        simp only [w0, div_pow, Real.sq_sqrt (le_of_lt ha0_pos)]
        have hsq : N0 0 ^ 2 + N0 1 ^ 2 + N0 2 ^ 2 = a0 ^ 2 := by simpa [dot3, sq] using (norm3_sq N0).symm
        field_simp [ne_of_gt ha0_pos]; linarith
      have h1 : w1 0 ^ 2 + w1 1 ^ 2 + w1 2 ^ 2 = a1 := by
        simp only [w1, div_pow, Real.sq_sqrt (le_of_lt ha1_pos)]
        have hsq : N1 0 ^ 2 + N1 1 ^ 2 + N1 2 ^ 2 = a1 ^ 2 := by simpa [dot3, sq] using (norm3_sq N1).symm
        field_simp [ne_of_gt ha1_pos]; linarith
      have h2 : w2 0 ^ 2 + w2 1 ^ 2 + w2 2 ^ 2 = a2 := by
        simp only [w2, div_pow, Real.sq_sqrt (le_of_lt ha2_pos)]
        have hsq : N2 0 ^ 2 + N2 1 ^ 2 + N2 2 ^ 2 = a2 ^ 2 := by simpa [dot3, sq] using (norm3_sq N2).symm
        field_simp [ne_of_gt ha2_pos]; linarith
      have h3 : w3 0 ^ 2 + w3 1 ^ 2 + w3 2 ^ 2 = a3 := by
        simp only [w3, div_pow, Real.sq_sqrt (le_of_lt ha3_pos)]
        have hsq : N3 0 ^ 2 + N3 1 ^ 2 + N3 2 ^ 2 = a3 ^ 2 := by simpa [dot3, sq] using (norm3_sq N3).symm
        field_simp [ne_of_gt ha3_pos]; linarith
      linarith
    have hdet_eq : detM = D ^ 4 * (a0 + a1 + a2 + a3) / (a0 * a1 * a2 * a3) := by
      have hcb := cauchy_binet_3x4 w0 w1 w2 w3
      have h123 : (dot3 w1 (cross3 w2 w3)) ^ 2 = D ^ 4 / (a1 * a2 * a3) := by
        have : dot3 w1 (cross3 w2 w3) =
            dot3 N1 (cross3 N2 N3) / (Real.sqrt a1 * Real.sqrt a2 * Real.sqrt a3) := by
          unfold dot3 cross3 w1 w2 w3; dsimp only; ring
        rw [this, htri123, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha1_pos),
          Real.sq_sqrt (le_of_lt ha2_pos), Real.sq_sqrt (le_of_lt ha3_pos)]; ring
      have h023 : (dot3 w0 (cross3 w2 w3)) ^ 2 = D ^ 4 / (a0 * a2 * a3) := by
        have : dot3 w0 (cross3 w2 w3) =
            dot3 N0 (cross3 N2 N3) / (Real.sqrt a0 * Real.sqrt a2 * Real.sqrt a3) := by
          unfold dot3 cross3 w0 w2 w3; dsimp only; ring
        rw [this, htri023, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha0_pos),
          Real.sq_sqrt (le_of_lt ha2_pos), Real.sq_sqrt (le_of_lt ha3_pos)]; ring
      have h013 : (dot3 w0 (cross3 w1 w3)) ^ 2 = D ^ 4 / (a0 * a1 * a3) := by
        have : dot3 w0 (cross3 w1 w3) =
            dot3 N0 (cross3 N1 N3) / (Real.sqrt a0 * Real.sqrt a1 * Real.sqrt a3) := by
          unfold dot3 cross3 w0 w1 w3; dsimp only; ring
        rw [this, htri013, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha0_pos),
          Real.sq_sqrt (le_of_lt ha1_pos), Real.sq_sqrt (le_of_lt ha3_pos)]; ring
      have h012 : (dot3 w0 (cross3 w1 w2)) ^ 2 = D ^ 4 / (a0 * a1 * a2) := by
        have : dot3 w0 (cross3 w1 w2) =
            dot3 N0 (cross3 N1 N2) / (Real.sqrt a0 * Real.sqrt a1 * Real.sqrt a2) := by
          unfold dot3 cross3 w0 w1 w2; dsimp only; ring
        rw [this, htri012, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha0_pos),
          Real.sq_sqrt (le_of_lt ha1_pos), Real.sq_sqrt (le_of_lt ha2_pos)]; ring
      change m00 * m11 * m22 + 2 * m01 * m02 * m12 - m00 * m12 ^ 2 - m11 * m02 ^ 2 - m22 * m01 ^ 2 = _
      rw [hcb, h123, h023, h013, h012]
      field_simp [ne_of_gt ha0_pos, ne_of_gt ha1_pos, ne_of_gt ha2_pos, ne_of_gt ha3_pos]
    have hdet_pos : 0 < detM := by rw [hdet_eq]; positivity
    have hm00_pos : 0 < m00 := by
      by_contra h
      have h0 : m00 = 0 := le_antisymm (not_lt.mp h) (by positivity)
      have h00 : w0 0 = 0 ∧ w1 0 = 0 ∧ w2 0 = 0 ∧ w3 0 = 0 :=
        sq4_eq_zero (w0 0) (w1 0) (w2 0) (w3 0) h0
      have hm01_0 : m01 = 0 := by simp only [m01, h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]; ring
      have hm02_0 : m02 = 0 := by simp only [m02, h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]; ring
      have hdet0 : detM = 0 := by simp only [detM, h0, hm01_0, hm02_0]; ring
      linarith
    have hminor : 0 ≤ m00 * m11 - m01 ^ 2 := minor_2x2_nonneg w0 w1 w2 w3
    have hdet_le_diag : detM ≤ m00 * m11 * m22 :=
      det3_le_diag m00 m11 m22 m01 m02 m12 hm00_pos (by positivity) hminor
    have hamgm3_le : 27 * (m00 * m11 * m22) ≤ (m00 + m11 + m22) ^ 3 := by
      simpa only [mul_assoc] using amgm3 m00 m11 m22 (by positivity) (by positivity) (by positivity)
    have hamgm4_le : 256 * a0 * a1 * a2 * a3 ≤ (a0 + a1 + a2 + a3) ^ 4 :=
      amgm4 a0 a1 a2 a3 (le_of_lt ha0_pos) (le_of_lt ha1_pos) (le_of_lt ha2_pos) (le_of_lt ha3_pos)
    have hS_pos : 0 < a0 + a1 + a2 + a3 := by linarith
    have hprod_pos : 0 < a0 * a1 * a2 * a3 := by positivity
    rcases combine_eq (a0 + a1 + a2 + a3) (a0 * a1 * a2 * a3) detM (m00 * m11 * m22) D
        hS_pos hprod_pos hdet_eq hdet_le_diag (by rw [← htr]; exact hamgm3_le)
        (by simpa only [mul_assoc] using hamgm4_le) h6912 with
      ⟨hdet_eq_diag, hamgm3_eq_S, hamgm4_eq_P⟩
    have hamgm3_eq' : 27 * m00 * m11 * m22 = (m00 + m11 + m22) ^ 3 := by
      rw [htr]; simpa only [mul_assoc] using hamgm3_eq_S
    have hamgm4_eq' : 256 * a0 * a1 * a2 * a3 = (a0 + a1 + a2 + a3) ^ 4 := by
      simpa only [mul_assoc] using hamgm4_eq_P
    rcases amgm4_eq a0 a1 a2 a3 ha0_pos ha1_pos ha2_pos ha3_pos hamgm4_eq' with ⟨ha01, ha12, ha23⟩
    have hm11_pos : 0 < m11 := by
      by_contra h
      have h0 : m11 = 0 := le_antisymm (not_lt.mp h) (by positivity)
      rw [h0] at hdet_eq_diag
      linarith
    have hm22_pos : 0 < m22 := by
      by_contra h
      have h0 : m22 = 0 := le_antisymm (not_lt.mp h) (by positivity)
      rw [h0] at hdet_eq_diag
      linarith
    rcases amgm3_eq m00 m11 m22 hm00_pos hm11_pos hm22_pos hamgm3_eq' with ⟨hm01_eq, hm12_eq⟩
    rcases det3_eq_diag_imp m00 m11 m22 m01 m02 m12 hm00_pos hm11_pos hm22_pos hminor hdet_eq_diag with
      ⟨hm01_0, hm02_0, hm12_0⟩
    -- Now `M = (4/3 * a0) * I_3`, so `∑_{k=0}^3 N_k N_k^T = (4/3 * a0^2) * I_3`!
    have hm_diag : m00 = 4 * a0 / 3 := by linarith
    have hM_eq : ∀ r s : Fin 3,
        N0 r * N0 s + N1 r * N1 s + N2 r * N2 s + N3 r * N3 s =
          if r = s then 4 * a0 ^ 2 / 3 else 0 := by
      have ha1 : a1 = a0 := ha01.symm
      have ha2 : a2 = a0 := (ha01.trans ha12).symm
      have ha3 : a3 = a0 := (ha01.trans (ha12.trans ha23)).symm
      have hmul : ∀ r s : Fin 3,
          (w0 r * w0 s + w1 r * w1 s + w2 r * w2 s + w3 r * w3 s) * a0 =
            N0 r * N0 s + N1 r * N1 s + N2 r * N2 s + N3 r * N3 s := by
        intro r s
        simp only [w0, w1, w2, w3, ha1, ha2, ha3]
        have hsq : Real.sqrt a0 * Real.sqrt a0 = a0 := Real.mul_self_sqrt (le_of_lt ha0_pos)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr ha0_pos)]
        rw [show Real.sqrt a0 ^ 2 = a0 from Real.sq_sqrt (le_of_lt ha0_pos)]
        ring
      intro r s
      rw [← hmul r s]
      fin_cases r <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false]
      · have : w0 0 * w0 0 + w1 0 * w1 0 + w2 0 * w2 0 + w3 0 * w3 0 = m00 := by simp only [m00]; ring
        rw [this, hm_diag]; ring
      · have : w0 0 * w0 1 + w1 0 * w1 1 + w2 0 * w2 1 + w3 0 * w3 1 = m01 := rfl
        rw [this, hm01_0]; ring
      · have : w0 0 * w0 2 + w1 0 * w1 2 + w2 0 * w2 2 + w3 0 * w3 2 = m02 := rfl
        rw [this, hm02_0]; ring
      · have : w0 1 * w0 0 + w1 1 * w1 0 + w2 1 * w2 0 + w3 1 * w3 0 = m01 := by simp only [m01]; ring
        rw [this, hm01_0]; ring
      · have : w0 1 * w0 1 + w1 1 * w1 1 + w2 1 * w2 1 + w3 1 * w3 1 = m11 := by simp only [m11]; ring
        rw [this, ← hm01_eq, hm_diag]; ring
      · have : w0 1 * w0 2 + w1 1 * w1 2 + w2 1 * w2 2 + w3 1 * w3 2 = m12 := rfl
        rw [this, hm12_0]; ring
      · have : w0 2 * w0 0 + w1 2 * w1 0 + w2 2 * w2 0 + w3 2 * w3 0 = m02 := by simp only [m02]; ring
        rw [this, hm02_0]; ring
      · have : w0 2 * w0 1 + w1 2 * w1 1 + w2 2 * w2 1 + w3 2 * w3 1 = m12 := by simp only [m12]; ring
        rw [this, hm12_0]; ring
      · have : w0 2 * w0 2 + w1 2 * w1 2 + w2 2 * w2 2 + w3 2 * w3 2 = m22 := by simp only [m22]; ring
        rw [this, ← hm12_eq, ← hm01_eq, hm_diag]; ring
    -- Deduce `N_k · N_l = -a0^2 / 3` for all `k ≠ l`!
    have hM_vec : ∀ (x : Fin 3 → ℝ) (r : Fin 3),
        dot3 N0 x * N0 r + dot3 N1 x * N1 r + dot3 N2 x * N2 r + dot3 N3 x * N3 r =
          (4 * a0 ^ 2 / 3) * x r := by
      intro x r
      have h0 := hM_eq r 0; have h1 := hM_eq r 1; have h2 := hM_eq r 2
      have hid :
          dot3 N0 x * N0 r + dot3 N1 x * N1 r + dot3 N2 x * N2 r + dot3 N3 x * N3 r =
            (N0 r * N0 0 + N1 r * N1 0 + N2 r * N2 0 + N3 r * N3 0) * x 0 +
            (N0 r * N0 1 + N1 r * N1 1 + N2 r * N2 1 + N3 r * N3 1) * x 1 +
            (N0 r * N0 2 + N1 r * N1 2 + N2 r * N2 2 + N3 r * N3 2) * x 2 := by
        unfold dot3; ring
      rw [hid, h0, h1, h2]
      fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ite_true, ite_false] <;> ring
    have hN11 : dot3 N1 N1 = a0 ^ 2 := by rw [← norm3_sq N1]; exact congrArg (· ^ 2) ha01.symm
    have hN22 : dot3 N2 N2 = a0 ^ 2 := by rw [← norm3_sq N2]; exact congrArg (· ^ 2) (ha01.trans ha12).symm
    have hN33 : dot3 N3 N3 = a0 ^ 2 := by rw [← norm3_sq N3]; exact congrArg (· ^ 2) (ha01.trans (ha12.trans ha23)).symm
    have hN00 : dot3 N0 N0 = a0 ^ 2 := (norm3_sq N0).symm
    have hdots0 := dot_neg_of_iso a0 N0 N1 N2 N3 (fun r => by unfold N0; ring) hN00
      (fun r => hM_vec N0 r) (by rw [htri123]; exact ne_of_gt hD2_pos)
    have hdots1 := dot_neg_of_iso a0 N1 N0 N2 N3 (fun r => by unfold N0; ring) hN11
      (fun r => by have := hM_vec N1 r; linarith) (by rw [htri023]; exact neg_ne_zero.mpr (ne_of_gt hD2_pos))
    have hdots2 := dot_neg_of_iso a0 N2 N0 N1 N3 (fun r => by unfold N0; ring) hN22
      (fun r => by have := hM_vec N2 r; linarith) (by rw [htri013]; exact ne_of_gt hD2_pos)
    -- Now compute all 6 squared edge lengths = `(8/9) * a0^4 / D^2`!
    set L2 := 8 * a0 ^ 4 / (9 * D ^ 2)
    have hedge : ∀ i j : Fin 4, i ≠ j → dot3 (vecSub (p i) (p j)) (vecSub (p i) (p j)) = L2 := by
      have hsym : ∀ x y : Fin 3 → ℝ, dot3 (vecSub x y) (vecSub x y) = dot3 (vecSub y x) (vecSub y x) := by
        intro x y; unfold dot3 vecSub; ring
      have h01 : dot3 u u = L2 := by
        have h1 : dot3 (cross3 N2 N3) (cross3 N2 N3) = D ^ 2 * dot3 u u := by
          unfold dot3
          rw [cross3_cross3_triple u v w 0, cross3_cross3_triple u v w 1, cross3_cross3_triple u v w 2]
          ring
        have hdot23 : dot3 N2 N3 = dot3 N3 N2 := by unfold dot3; ring
        have h2 : dot3 (cross3 N2 N3) (cross3 N2 N3) = 8 * a0 ^ 4 / 9 := by
          rw [lagrange_cross3, hN22, hN33, hdot23, hdots2.2.2]; ring
        rw [h1] at h2
        show dot3 u u = 8 * a0 ^ 4 / (9 * D ^ 2)
        field_simp [ne_of_gt hD2_pos]
        linarith
      have h02 : dot3 v v = L2 := by
        have h1 : dot3 (cross3 N3 N1) (cross3 N3 N1) = D ^ 2 * dot3 v v := by
          unfold dot3
          rw [cross3_N3_N1 u v w 0, cross3_N3_N1 u v w 1, cross3_N3_N1 u v w 2]
          ring
        have h2 : dot3 (cross3 N3 N1) (cross3 N3 N1) = 8 * a0 ^ 4 / 9 := by
          rw [lagrange_cross3, hN33, hN11, hdots1.2.2]; ring
        rw [h1] at h2
        show dot3 v v = 8 * a0 ^ 4 / (9 * D ^ 2)
        field_simp [ne_of_gt hD2_pos]
        linarith
      have h03 : dot3 w w = L2 := by
        have h1 : dot3 (cross3 N1 N2) (cross3 N1 N2) = D ^ 2 * dot3 w w := by
          unfold dot3
          rw [cross3_N1_N2 u v w 0, cross3_N1_N2 u v w 1, cross3_N1_N2 u v w 2]
          ring
        have h2 : dot3 (cross3 N1 N2) (cross3 N1 N2) = 8 * a0 ^ 4 / 9 := by
          rw [lagrange_cross3, hN11, hN22, hdots2.2.1]; ring
        rw [h1] at h2
        show dot3 w w = 8 * a0 ^ 4 / (9 * D ^ 2)
        field_simp [ne_of_gt hD2_pos]
        linarith
      have h23 : dot3 (vecSub (p 3) (p 2)) (vecSub (p 3) (p 2)) = L2 := by
        have h1 : dot3 (cross3 N0 N1) (cross3 N0 N1) = D ^ 2 * dot3 (vecSub (p 3) (p 2)) (vecSub (p 3) (p 2)) := by
          unfold dot3
          rw [cross3_N0_N1 u v w 0, cross3_N0_N1 u v w 1, cross3_N0_N1 u v w 2]
          change (D * (w 0 - v 0)) * (D * (w 0 - v 0)) + (D * (w 1 - v 1)) * (D * (w 1 - v 1)) +
              (D * (w 2 - v 2)) * (D * (w 2 - v 2)) = _
          have hv0 : w 0 - v 0 = vecSub (p 3) (p 2) 0 := by unfold v w vecSub; ring
          have hv1 : w 1 - v 1 = vecSub (p 3) (p 2) 1 := by unfold v w vecSub; ring
          have hv2 : w 2 - v 2 = vecSub (p 3) (p 2) 2 := by unfold v w vecSub; ring
          rw [hv0, hv1, hv2]; ring
        have h2 : dot3 (cross3 N0 N1) (cross3 N0 N1) = 8 * a0 ^ 4 / 9 := by
          rw [lagrange_cross3, hN00, hN11, hdots1.1]; ring
        rw [h1] at h2
        show dot3 (vecSub (p 3) (p 2)) (vecSub (p 3) (p 2)) = 8 * a0 ^ 4 / (9 * D ^ 2)
        field_simp [ne_of_gt hD2_pos]
        linarith
      have h13 : dot3 (vecSub (p 1) (p 3)) (vecSub (p 1) (p 3)) = L2 := by
        have h1 : dot3 (cross3 N0 N2) (cross3 N0 N2) = D ^ 2 * dot3 (vecSub (p 1) (p 3)) (vecSub (p 1) (p 3)) := by
          unfold dot3
          rw [cross3_N0_N2 u v w 0, cross3_N0_N2 u v w 1, cross3_N0_N2 u v w 2]
          change (D * (u 0 - w 0)) * (D * (u 0 - w 0)) + (D * (u 1 - w 1)) * (D * (u 1 - w 1)) +
              (D * (u 2 - w 2)) * (D * (u 2 - w 2)) = _
          have hv0 : u 0 - w 0 = vecSub (p 1) (p 3) 0 := by unfold u w vecSub; ring
          have hv1 : u 1 - w 1 = vecSub (p 1) (p 3) 1 := by unfold u w vecSub; ring
          have hv2 : u 2 - w 2 = vecSub (p 1) (p 3) 2 := by unfold u w vecSub; ring
          rw [hv0, hv1, hv2]; ring
        have h2 : dot3 (cross3 N0 N2) (cross3 N0 N2) = 8 * a0 ^ 4 / 9 := by
          rw [lagrange_cross3, hN00, hN22, hdots2.1]; ring
        rw [h1] at h2
        show dot3 (vecSub (p 1) (p 3)) (vecSub (p 1) (p 3)) = 8 * a0 ^ 4 / (9 * D ^ 2)
        field_simp [ne_of_gt hD2_pos]
        linarith
      have h12 : dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) = L2 := by
        have h1 : dot3 (cross3 N0 N3) (cross3 N0 N3) = D ^ 2 * dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) := by
          unfold dot3
          rw [cross3_N0_N3 u v w 0, cross3_N0_N3 u v w 1, cross3_N0_N3 u v w 2]
          change (D * (v 0 - u 0)) * (D * (v 0 - u 0)) + (D * (v 1 - u 1)) * (D * (v 1 - u 1)) +
              (D * (v 2 - u 2)) * (D * (v 2 - u 2)) = _
          have hv0 : v 0 - u 0 = vecSub (p 2) (p 1) 0 := by unfold u v vecSub; ring
          have hv1 : v 1 - u 1 = vecSub (p 2) (p 1) 1 := by unfold u v vecSub; ring
          have hv2 : v 2 - u 2 = vecSub (p 2) (p 1) 2 := by unfold u v vecSub; ring
          rw [hv0, hv1, hv2]; ring
        have h2 : dot3 (cross3 N0 N3) (cross3 N0 N3) = 8 * a0 ^ 4 / 9 := by
          have hdot03 : dot3 N0 N3 = dot3 N3 N0 := by unfold dot3; ring
          rw [lagrange_cross3, hN00, hN33, hdot03, hdots0.2.2]; ring
        rw [h1] at h2
        show dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) = 8 * a0 ^ 4 / (9 * D ^ 2)
        field_simp [ne_of_gt hD2_pos]
        linarith
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · rw [hsym]; exact h01
      · rw [hsym]; exact h02
      · rw [hsym]; exact h03
      · exact h01
      · rw [hsym]; exact h12
      · exact h13
      · exact h02
      · exact h12
      · rw [hsym]; exact h23
      · exact h03
      · rw [hsym]; exact h13
      · exact h23
    intro σ i j
    by_cases hij : i = j
    · subst hij
      unfold norm3 dot3 vecSub
      simp
    · unfold norm3
      rw [hedge (σ i) (σ j) (fun h => hij (σ.injective h)), hedge i j hij]
  · -- Backward direction: all 6 edges equal implies equality in isoperimetric inequality!
    intro hsym
    set L := norm3 u
    have hL_nn : 0 ≤ L := norm3_nonneg u
    have hedge_len : ∀ i j : Fin 4, i ≠ j → dot3 (vecSub (p i) (p j)) (vecSub (p i) (p j)) = L ^ 2 := by
      intro i j hij
      -- Pick a permutation sending `(1, 0)` to `(i, j)`.
      have hex : ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 0 = j := by
        let τ1 := Equiv.swap (1 : Fin 4) i
        by_cases h0 : τ1 0 = j
        · exact ⟨τ1, by simp [τ1], h0⟩
        · let τ2 := Equiv.swap (τ1 0) j
          have hi_ne : i ≠ τ1 0 := by
            intro h
            have h10 : τ1 1 = τ1 0 := by
              change Equiv.swap (1 : Fin 4) i 1 = τ1 0
              rw [Equiv.swap_apply_left, h]
            exact absurd (τ1.injective h10) (by decide)
          refine ⟨τ2 * τ1, ?_, ?_⟩
          · change τ2 (τ1 1) = i
            have h1 : τ1 1 = i := Equiv.swap_apply_left 1 i
            rw [h1]
            exact Equiv.swap_apply_of_ne_of_ne hi_ne hij
          · change τ2 (τ1 0) = j
            exact Equiv.swap_apply_left (τ1 0) j
      rcases hex with ⟨σ, hσ1, hσ0⟩
      have h := hsym σ 1 0
      rw [hσ1, hσ0] at h
      rw [← norm3_sq, h]
    have huu : dot3 u u = L ^ 2 := hedge_len 1 0 (by decide)
    have hvv : dot3 v v = L ^ 2 := hedge_len 2 0 (by decide)
    have hww : dot3 w w = L ^ 2 := hedge_len 3 0 (by decide)
    have huv : dot3 u v = L ^ 2 / 2 := by
      have h12 := hedge_len 1 2 (by decide)
      have hid : dot3 (vecSub (p 1) (p 2)) (vecSub (p 1) (p 2)) =
          dot3 u u + dot3 v v - 2 * dot3 u v := by unfold u v dot3 vecSub; ring
      linarith
    have huw : dot3 u w = L ^ 2 / 2 := by
      have h13 := hedge_len 1 3 (by decide)
      have hid : dot3 (vecSub (p 1) (p 3)) (vecSub (p 1) (p 3)) =
          dot3 u u + dot3 w w - 2 * dot3 u w := by unfold u w dot3 vecSub; ring
      linarith
    have hvw : dot3 v w = L ^ 2 / 2 := by
      have h23 := hedge_len 2 3 (by decide)
      have hid : dot3 (vecSub (p 2) (p 3)) (vecSub (p 2) (p 3)) =
          dot3 v v + dot3 w w - 2 * dot3 v w := by unfold v w dot3 vecSub; ring
      linarith
    -- Compute `D^2 = L^6 / 2` via Gram determinant of `u, v, w`!
    have hD2 : D ^ 2 = L ^ 6 / 2 := by
      have hgram : D ^ 2 =
          dot3 u u * dot3 v v * dot3 w w + 2 * dot3 u v * dot3 u w * dot3 v w -
            dot3 u u * (dot3 v w) ^ 2 - dot3 v v * (dot3 u w) ^ 2 - dot3 w w * (dot3 u v) ^ 2 := by
        unfold D dot3 cross3; dsimp only; ring
      rw [hgram, huu, hvv, hww, huv, huw, hvw]
      ring
    -- Compute each face area `a_i = √3 / 2 * L^2`.
    have ha_val : ∀ x y : Fin 3 → ℝ, dot3 x x = L ^ 2 → dot3 y y = L ^ 2 → dot3 x y = L ^ 2 / 2 →
        norm3 (cross3 x y) = Real.sqrt 3 / 2 * L ^ 2 := by
      intro x y hx hy hxy
      have hsq : dot3 (cross3 x y) (cross3 x y) = (Real.sqrt 3 / 2 * L ^ 2) ^ 2 := by
        rw [lagrange_cross3, hx, hy, hxy, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      unfold norm3
      rw [hsq, Real.sqrt_sq (by positivity)]
    have ha1 : a1 = Real.sqrt 3 / 2 * L ^ 2 := ha_val v w hvv hww hvw
    have ha2 : a2 = Real.sqrt 3 / 2 * L ^ 2 :=
      ha_val w u hww huu (by unfold dot3 at huw ⊢; linarith)
    have ha3 : a3 = Real.sqrt 3 / 2 * L ^ 2 := ha_val u v huu hvv huv
    have ha0 : a0 = Real.sqrt 3 / 2 * L ^ 2 := by
      have h1 : dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) = L ^ 2 := hedge_len 2 1 (by decide)
      have h2 : dot3 (vecSub (p 3) (p 1)) (vecSub (p 3) (p 1)) = L ^ 2 := hedge_len 3 1 (by decide)
      have h3 : dot3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) = L ^ 2 / 2 := by
        have h23 := hedge_len 2 3 (by decide)
        have hid : dot3 (vecSub (p 2) (p 3)) (vecSub (p 2) (p 3)) =
            dot3 (vecSub (p 2) (p 1)) (vecSub (p 2) (p 1)) +
            dot3 (vecSub (p 3) (p 1)) (vecSub (p 3) (p 1)) -
            2 * dot3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) := by
          unfold dot3 vecSub; ring
        linarith
      have hval := ha_val (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) h1 h2 h3
      have harea0 : triArea (p 1) (p 2) (p 3) = norm3 (cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1))) / 2 := rfl
      rw [ha0_eq] at harea0
      linarith
    rw [harea, hvol, ha0, ha1, ha2, ha3, div_pow, div_pow, sq_abs, hD2]
    have hsqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    calc (Real.sqrt 3 / 2 * L ^ 2 + Real.sqrt 3 / 2 * L ^ 2 +
            Real.sqrt 3 / 2 * L ^ 2 + Real.sqrt 3 / 2 * L ^ 2) ^ 3 / 2 ^ 3
        = Real.sqrt 3 ^ 3 * L ^ 6 := by ring
      _ = 3 * Real.sqrt 3 * L ^ 6 := by rw [hsqrt3]
      _ = 216 * Real.sqrt 3 * (L ^ 6 / 2 / 6 ^ 2) := by ring

/-- Explicit regular tetrahedron achieving equality. -/
lemma tetra_exists :
    ∃ p : Fin 4 → (Fin 3 → ℝ),
      0 < tetraVol p ∧ (tetraArea p) ^ 3 = 216 * Real.sqrt 3 * (tetraVol p) ^ 2 := by
  let p : Fin 4 → (Fin 3 → ℝ) := fun i =>
    match i with
    | 0 => ![0, 0, 0]
    | 1 => ![1, 1, 0]
    | 2 => ![1, 0, 1]
    | 3 => ![0, 1, 1]
  have hvol : tetraVol p = 1 / 3 := by
    unfold tetraVol dot3 cross3 vecSub p
    simp
    norm_num
  have hvol_pos : 0 < tetraVol p := by rw [hvol]; norm_num
  refine ⟨p, hvol_pos, (tetra_rigidity p hvol_pos).mpr ?_⟩
  have hedge : ∀ i j : Fin 4, i ≠ j → norm3 (vecSub (p i) (p j)) = Real.sqrt 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals (unfold norm3 dot3 vecSub p; simp; norm_num)
  intro σ i j
  by_cases hij : i = j
  · subst hij; unfold norm3 dot3 vecSub; simp
  · rw [hedge (σ i) (σ j) (fun h => hij (σ.injective h)), hedge i j hij]

end OMA.P_mo_435255

theorem OMA.solution : type_of% @OMA.S_mo_435255.main :=
  ⟨OMA.P_mo_435255.tetra_ineq_main,
   OMA.P_mo_435255.tetra_rigidity,
   OMA.P_mo_435255.tetra_exists⟩

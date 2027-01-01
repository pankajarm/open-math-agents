import OMAStatements.S_mo_404284_c2
import Mathlib

namespace BarrHecke
open Matrix OMA.S_mo_404284_c2

def P12 (v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, (1) * v ^ 4, 0;
     0, 0, (1) * v ^ 2, 0, (-1) * v ^ 2 + (1) * v ^ 4, 0;
     0, 0, 0, 0, 0, (1) * v ^ 4;
     (1), 0, (-1) + (1) * v ^ 2, 0, 0, (-1) * v ^ 2 + (1) * v ^ 4;
     0, 0, 0, (1) * v ^ 2, 0, (-1) * v ^ 2 + (1) * v ^ 4;
     0, (1), 0, (-1) + (1) * v ^ 2, (-1) + (1) * v ^ 2, (1) + (-2) * v ^ 2 + (1) * v ^ 4]

def P21 (v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, (1) * v ^ 4, 0, 0;
     0, 0, 0, 0, 0, (1) * v ^ 4;
     0, (1) * v ^ 2, 0, (-1) * v ^ 2 + (1) * v ^ 4, 0, 0;
     0, 0, 0, 0, (1) * v ^ 2, (-1) * v ^ 2 + (1) * v ^ 4;
     (1), (-1) + (1) * v ^ 2, 0, 0, 0, (-1) * v ^ 2 + (1) * v ^ 4;
     0, 0, (1), (-1) + (1) * v ^ 2, (-1) + (1) * v ^ 2, (1) + (-2) * v ^ 2 + (1) * v ^ 4]

def Bx (v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(2) + (-2) * v ^ 2 + (2) * v ^ 3, (2) * v ^ 2 + (-1) * v ^ 3, (2) * v ^ 2 + (-1) * v ^ 3, (1) * v ^ 4, (1) * v ^ 4, 0;
     (2) + (-1) * v ^ 1, (1) * v + (1) * v ^ 3, (1) * v ^ 2, 0, (1) * v ^ 2 + (-1) * v ^ 3 + (1) * v ^ 4, (1) * v ^ 4;
     (2) + (-1) * v ^ 1, (1) * v ^ 2, (1) * v + (1) * v ^ 3, (1) * v ^ 2 + (-1) * v ^ 3 + (1) * v ^ 4, 0, (1) * v ^ 4;
     (1), 0, (1) + (-1) * v + (1) * v ^ 2, (1) * v + (1) * v ^ 3, (1) * v ^ 2, (-1) * v ^ 3 + (2) * v ^ 4;
     (1), (1) + (-1) * v + (1) * v ^ 2, 0, (1) * v ^ 2, (1) * v + (1) * v ^ 3, (-1) * v ^ 3 + (2) * v ^ 4;
     0, (1), (1), (-1) * v + (2) * v ^ 2, (-1) * v + (2) * v ^ 2, (2) * v + (-2) * v ^ 2 + (2) * v ^ 4]

def BB (v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(4) + (8) * v ^ 4 + (-8) * v ^ 5 + (4) * v ^ 6, (4) * v ^ 2 + (-2) * v ^ 4 + (6) * v ^ 5 + (-2) * v ^ 6, (4) * v ^ 2 + (-2) * v ^ 4 + (6) * v ^ 5 + (-2) * v ^ 6, (4) * v ^ 4 + (-2) * v ^ 5 + (2) * v ^ 6 + (2) * v ^ 7, (4) * v ^ 4 + (-2) * v ^ 5 + (2) * v ^ 6 + (2) * v ^ 7, (4) * v ^ 6 + (-4) * v ^ 7 + (4) * v ^ 8;
     (4) + (-2) * v ^ 2 + (6) * v ^ 3 + (-2) * v ^ 4, (6) * v ^ 2 + (-6) * v ^ 3 + (8) * v ^ 4 + (-2) * v ^ 5 + (2) * v ^ 6, (4) * v ^ 2 + (-2) * v ^ 3 + (2) * v ^ 4 + (2) * v ^ 5, (4) * v ^ 4 + (-4) * v ^ 5 + (4) * v ^ 6, (2) * v ^ 3 + (2) * v ^ 5 + (2) * v ^ 7, (2) * v ^ 5 + (2) * v ^ 6 + (-2) * v ^ 7 + (4) * v ^ 8;
     (4) + (-2) * v ^ 2 + (6) * v ^ 3 + (-2) * v ^ 4, (4) * v ^ 2 + (-2) * v ^ 3 + (2) * v ^ 4 + (2) * v ^ 5, (6) * v ^ 2 + (-6) * v ^ 3 + (8) * v ^ 4 + (-2) * v ^ 5 + (2) * v ^ 6, (2) * v ^ 3 + (2) * v ^ 5 + (2) * v ^ 7, (4) * v ^ 4 + (-4) * v ^ 5 + (4) * v ^ 6, (2) * v ^ 5 + (2) * v ^ 6 + (-2) * v ^ 7 + (4) * v ^ 8;
     (4) + (-2) * v + (2) * v ^ 2 + (2) * v ^ 3, (4) * v ^ 2 + (-4) * v ^ 3 + (4) * v ^ 4, (2) * v + (2) * v ^ 3 + (2) * v ^ 5, (2) * v ^ 2 + (-2) * v ^ 3 + (8) * v ^ 4 + (-6) * v ^ 5 + (6) * v ^ 6, (2) * v ^ 3 + (2) * v ^ 4 + (-2) * v ^ 5 + (4) * v ^ 6, (-2) * v ^ 4 + (6) * v ^ 5 + (-2) * v ^ 6 + (4) * v ^ 8;
     (4) + (-2) * v + (2) * v ^ 2 + (2) * v ^ 3, (2) * v + (2) * v ^ 3 + (2) * v ^ 5, (4) * v ^ 2 + (-4) * v ^ 3 + (4) * v ^ 4, (2) * v ^ 3 + (2) * v ^ 4 + (-2) * v ^ 5 + (4) * v ^ 6, (2) * v ^ 2 + (-2) * v ^ 3 + (8) * v ^ 4 + (-6) * v ^ 5 + (6) * v ^ 6, (-2) * v ^ 4 + (6) * v ^ 5 + (-2) * v ^ 6 + (4) * v ^ 8;
     (4) + (-4) * v + (4) * v ^ 2, (2) * v + (2) * v ^ 2 + (-2) * v ^ 3 + (4) * v ^ 4, (2) * v + (2) * v ^ 2 + (-2) * v ^ 3 + (4) * v ^ 4, (-2) * v ^ 2 + (6) * v ^ 3 + (-2) * v ^ 4 + (4) * v ^ 6, (-2) * v ^ 2 + (6) * v ^ 3 + (-2) * v ^ 4 + (4) * v ^ 6, (4) * v ^ 2 + (-8) * v ^ 3 + (8) * v ^ 4 + (4) * v ^ 8]

def C0 (v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(4) * v ^ 3 + (-4) * v ^ 4 + (4) * v ^ 5, (-2) * v ^ 3 + (2) * v ^ 5 + (-4) * v ^ 6 + (2) * v ^ 7, (-2) * v ^ 3 + (2) * v ^ 5 + (-4) * v ^ 6 + (2) * v ^ 7, (2) * v ^ 4 + (-4) * v ^ 5 + (2) * v ^ 6 + (-2) * v ^ 8, (2) * v ^ 4 + (-4) * v ^ 5 + (2) * v ^ 6 + (-2) * v ^ 8, (4) * v ^ 6 + (-4) * v ^ 7 + (4) * v ^ 8;
     (-2) * v + (2) * v ^ 3 + (-4) * v ^ 4 + (2) * v ^ 5, (2) * v + (4) * v ^ 5 + (-4) * v ^ 6 + (2) * v ^ 7, (2) * v ^ 2 + (-4) * v ^ 3 + (2) * v ^ 4 + (-2) * v ^ 6, (4) * v ^ 4 + (-4) * v ^ 5 + (4) * v ^ 6, (-2) * v ^ 2 + (2) * v ^ 3 + (-2) * v ^ 5 + (2) * v ^ 7 + (-2) * v ^ 8, (-2) * v ^ 4 + (2) * v ^ 6 + (-4) * v ^ 7 + (2) * v ^ 8;
     (-2) * v + (2) * v ^ 3 + (-4) * v ^ 4 + (2) * v ^ 5, (2) * v ^ 2 + (-4) * v ^ 3 + (2) * v ^ 4 + (-2) * v ^ 6, (2) * v + (4) * v ^ 5 + (-4) * v ^ 6 + (2) * v ^ 7, (-2) * v ^ 2 + (2) * v ^ 3 + (-2) * v ^ 5 + (2) * v ^ 7 + (-2) * v ^ 8, (4) * v ^ 4 + (-4) * v ^ 5 + (4) * v ^ 6, (-2) * v ^ 4 + (2) * v ^ 6 + (-4) * v ^ 7 + (2) * v ^ 8;
     (2) + (-4) * v + (2) * v ^ 2 + (-2) * v ^ 4, (4) * v ^ 2 + (-4) * v ^ 3 + (4) * v ^ 4, (-2) + (2) * v + (-2) * v ^ 3 + (2) * v ^ 5 + (-2) * v ^ 6, (2) * v + (-4) * v ^ 2 + (4) * v ^ 3 + (2) * v ^ 7, (-2) * v ^ 2 + (2) * v ^ 4 + (-4) * v ^ 5 + (2) * v ^ 6, (2) * v ^ 3 + (-4) * v ^ 4 + (2) * v ^ 5 + (-2) * v ^ 7;
     (2) + (-4) * v + (2) * v ^ 2 + (-2) * v ^ 4, (-2) + (2) * v + (-2) * v ^ 3 + (2) * v ^ 5 + (-2) * v ^ 6, (4) * v ^ 2 + (-4) * v ^ 3 + (4) * v ^ 4, (-2) * v ^ 2 + (2) * v ^ 4 + (-4) * v ^ 5 + (2) * v ^ 6, (2) * v + (-4) * v ^ 2 + (4) * v ^ 3 + (2) * v ^ 7, (2) * v ^ 3 + (-4) * v ^ 4 + (2) * v ^ 5 + (-2) * v ^ 7;
     (4) + (-4) * v + (4) * v ^ 2, (-2) + (2) * v ^ 2 + (-4) * v ^ 3 + (2) * v ^ 4, (-2) + (2) * v ^ 2 + (-4) * v ^ 3 + (2) * v ^ 4, (2) * v + (-4) * v ^ 2 + (2) * v ^ 3 + (-2) * v ^ 5, (2) * v + (-4) * v ^ 2 + (2) * v ^ 3 + (-2) * v ^ 5, (4) * v ^ 3 + (-4) * v ^ 4 + (4) * v ^ 5]

lemma p12 (v : ℝ) : T1 v * T2 v = P12 v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T1, T2, P12, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma p21 (v : ℝ) : T2 v * T1 v = P21 v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T1, T2, P21, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma bx (v : ℝ) : B v = Bx v := by
  rw [B, p12, p21]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T1, T2, P12, P21, Bx] <;> ring

lemma bb (v : ℝ) : B v * B v = BB v := by
  rw [bx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bx, BB, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma expand (M : Matrix (Fin 6) (Fin 6) ℝ) (a b : ℝ) :
    (M - a • 1) * (M - b • 1) = M * M - (a + b) • M + (a * b) • 1 := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

set_option maxHeartbeats 2000000 in
lemma c0 (v : ℝ) : (B v - σ v 1 • 1) * (B v - σ v 2 • 1) = C0 v := by
  rw [expand, bb, bx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bx, BB, C0, σ] <;> ring

set_option maxHeartbeats 2000000 in
lemma ann (v : ℝ) : B v * ((B v - σ v 1 • 1) * (B v - σ v 2 • 1)) = 0 := by
  rw [c0, bx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bx, C0, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma s0 (v : ℝ) : σ v 0 = 0 := rfl

lemma ord (v : ℝ) (hv : 0 < v) : 0 < σ v 1 ∧ σ v 1 < σ v 2 := by
  have h1 : 0 < v ^ 2 - v + 1 := by nlinarith [sq_nonneg (v - 1)]
  constructor
  · show 0 < 2 * v * (v ^ 2 - v + 1)
    positivity
  · show 2 * v * (v ^ 2 - v + 1) < 2 * (1 + v ^ 2 + v ^ 4)
    nlinarith [mul_pos h1 (by positivity : 0 < v ^ 2 + 1)]

lemma shift {M C : Matrix (Fin 6) (Fin 6) ℝ} {l : ℝ} (h : M * C = l • C) (a : ℝ) :
    (M - a • 1) * C = (l - a) • C := by
  rw [sub_mul, h, smul_mul_assoc, one_mul, sub_smul]

lemma eig (v : ℝ) (k : Fin 3) : B v * e v k = σ v k • e v k := by
  have h := ann v
  have h' := h
  rw [expand] at h'
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one] at h'
  fin_cases k
  · show B v * (_ • _) = σ v 0 • (_ • _)
    rw [mul_smul_comm, h, s0]; simp
  · show B v * (_ • _) = σ v 1 • (_ • _)
    rw [mul_smul_comm, smul_comm (σ v 1)]
    congr 1
    rw [expand, s0]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
    rw [← sub_eq_zero, ← h']
    module
  · show B v * (_ • _) = σ v 2 • (_ • _)
    rw [mul_smul_comm, smul_comm (σ v 2)]
    congr 1
    rw [expand, s0]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
    rw [← sub_eq_zero, ← h']
    module

lemma orth (v : ℝ) (hv : 0 < v) (j k : Fin 3) : e v j * e v k = if j = k then e v k else 0 := by
  obtain ⟨h1, h2⟩ := ord v hv
  have h := eig v k
  have key : ∀ a b c : ℝ, (c • ((B v - a • 1) * (B v - b • 1))) * e v k
      = (c * ((σ v k - a) * (σ v k - b))) • e v k := by
    intro a b c
    rw [smul_mul_assoc, mul_assoc, shift h, mul_smul_comm, shift h, smul_smul, smul_smul]
    congr 1; ring
  have n1 : σ v 0 - σ v 1 ≠ 0 := by rw [s0]; linarith
  have n2 : σ v 0 - σ v 2 ≠ 0 := by rw [s0]; linarith
  have n3 : σ v 1 - σ v 2 ≠ 0 := by linarith
  have n1' : σ v 1 - σ v 0 ≠ 0 := by rw [s0]; linarith
  have n2' : σ v 2 - σ v 0 ≠ 0 := by rw [s0]; linarith
  have n3' : σ v 2 - σ v 1 ≠ 0 := by linarith
  have d0 : e v 0 = ((σ v 0 - σ v 1) * (σ v 0 - σ v 2))⁻¹ • ((B v - σ v 1 • 1) * (B v - σ v 2 • 1)) := rfl
  have d1 : e v 1 = ((σ v 1 - σ v 0) * (σ v 1 - σ v 2))⁻¹ • ((B v - σ v 0 • 1) * (B v - σ v 2 • 1)) := rfl
  have d2 : e v 2 = ((σ v 2 - σ v 0) * (σ v 2 - σ v 1))⁻¹ • ((B v - σ v 0 • 1) * (B v - σ v 1 • 1)) := rfl
  have hj : e v j * e v k = (if j = k then (1 : ℝ) else 0) • e v k := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [d0, key]
      congr 1
      fin_cases k <;> simp
      field_simp
    · rw [d1, key]
      congr 1
      fin_cases k <;> simp
      field_simp
    · rw [d2, key]
      congr 1
      fin_cases k <;> simp
      field_simp
  rw [hj]; split_ifs <;> simp

lemma total (v : ℝ) (hv : 0 < v) : ∑ k, e v k = 1 := by
  obtain ⟨h1, h2⟩ := ord v hv
  have n1 : σ v 1 ≠ 0 := by linarith
  have n2 : σ v 2 ≠ 0 := by linarith
  have n3 : σ v 1 - σ v 2 ≠ 0 := by linarith
  have n3' : σ v 2 - σ v 1 ≠ 0 := by linarith
  rw [Fin.sum_univ_three]
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, expand, s0]
  generalize σ v 1 = s at *
  generalize σ v 2 = t at *
  match_scalars <;> field_simp <;> ring

lemma rank_of (M : Matrix (Fin 6) (Fin 6) ℝ) (h : M * M = M) : (M.rank : ℝ) = M.trace := by
  have hi : IsIdempotentElem (Matrix.toLin' M) := by
    show _ * _ = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq] at this
  rw [this, Matrix.rank]
  rfl

lemma trB (v : ℝ) : (B v).trace = 3 * σ v 1 + σ v 2 := by
  rw [bx]
  simp [Matrix.trace, Fin.sum_univ_succ, Bx, σ]; ring

lemma trBB (v : ℝ) : (B v * B v).trace = 3 * σ v 1 ^ 2 + σ v 2 ^ 2 := by
  rw [bb]
  simp [Matrix.trace, Fin.sum_univ_succ, BB, σ]; ring

lemma trC (v a b c : ℝ) : (c • ((B v - a • 1) * (B v - b • 1))).trace
    = c * (3 * σ v 1 ^ 2 + σ v 2 ^ 2 - (a + b) * (3 * σ v 1 + σ v 2) + a * b * 6) := by
  rw [expand, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trB, trBB]
  simp

lemma rk (v : ℝ) (hv : 0 < v) (k : Fin 3) : (e v k).rank = ![2, 3, 1] k := by
  obtain ⟨h1, h2⟩ := ord v hv
  have n1 : σ v 1 ≠ 0 := by linarith
  have n2 : σ v 2 ≠ 0 := by linarith
  have n3 : σ v 1 - σ v 2 ≠ 0 := by linarith
  have n3' : σ v 2 - σ v 1 ≠ 0 := by linarith
  have h := rank_of (e v k) (by rw [orth v hv]; simp)
  have hT : (e v k).trace = ((![2, 3, 1] k : ℕ) : ℝ) := by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine (trC v _ _ _).trans ?_
      simp only [s0, zero_sub]
      simp; field_simp; ring
    · refine (trC v _ _ _).trans ?_
      simp only [s0, sub_zero]
      simp; field_simp; ring
    · refine (trC v _ _ _).trans ?_
      simp only [s0, sub_zero]
      simp; field_simp; ring
  rw [hT] at h
  exact_mod_cast h

lemma nv (v : ℝ) (w : Fin 6 → ℝ) (l : ℝ) (h5 : w 5 = 2)
    (h : (B v - (1 - v) • (T1 v + T2 v) - (2 * v ^ 3 - 2 * v ^ 2) • 1) *ᵥ w = l • w) :
    ∃ w : Fin 6 → ℝ, w ≠ 0 ∧ naive v *ᵥ w = l • w := by
  refine ⟨w, fun h0 => by rw [h0] at h5; norm_num at h5, ?_⟩
  rw [← h]
  congr 1
  rw [naive, B]
  module

set_option maxHeartbeats 2000000 in
lemma cols (v : ℝ) (i : Fin 6) :
    (![1, T1 v, T2 v, T1 v * T2 v, T2 v * T1 v, T1 v * T2 v * T1 v] i) *ᵥ Pi.single 0 1 = Pi.single i 1 := by
  rw [p12, p21, Matrix.mulVec_single_one]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [T1, T2, P12, P21, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Pi.single_apply]

end BarrHecke

set_option maxHeartbeats 2000000 in
open Matrix BarrHecke OMA.S_mo_404284_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_404284_c2.main := by
  refine ⟨fun v => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun v hv => ⟨?_, eig v, orth v hv, total v hv, rk v hv⟩,
    fun v hv h1 => ⟨?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T1, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · rw [p12, p21]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T1, T2, P12, P21, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · exact cols v
  · rw [B, naive]; norm_num; module
  · ext i; fin_cases i <;> norm_num [σ]
  · obtain ⟨h1, h2⟩ := ord v hv
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact h1
    · exact h2
  · have a1 : v ^ 3 ≠ 1 := fun h => h1 (by nlinarith [sq_nonneg (v + 1), sq_nonneg v, mul_self_nonneg (v-1)])
    have a2 : 0 < v ^ 3 := by positivity
    have a3 : v ^ 3 < 1 + 2 * v ^ 2 + 2 * v ^ 4 := by nlinarith [sq_nonneg (v ^ 2 - v), sq_nonneg v, sq_nonneg (v^2)]
    have a4 : 0 < v ^ 2 := by positivity
    have a5 : 0 < v ^ 4 := by positivity
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;>
      first | linarith | exact a1 (by linarith)
  · intro i
    fin_cases i
    · refine nv v ![(2), (2), (2), (2), (2), (2)] _ rfl ?_
      rw [bx]
      ext i
      fin_cases i <;> simp [μ, Bx, T1, T2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;> ring
    · refine nv v ![(-2) * v ^ 6, (2) * v ^ 4, (2) * v ^ 4, (-2) * v ^ 2, (-2) * v ^ 2, (2)] _ rfl ?_
      rw [bx]
      ext i
      fin_cases i <;> simp [μ, Bx, T1, T2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;> ring
    · refine nv v ![(-2) * v ^ 3, (1) * v + (-1) * v ^ 2 + (-1) * v ^ 3, (1) * v + (-1) * v ^ 2 + (-1) * v ^ 3, (1) + (1) * v + (-1) * v ^ 2, (1) + (1) * v + (-1) * v ^ 2, (2)] _ rfl ?_
      rw [bx]
      ext i
      fin_cases i <;> simp [μ, Bx, T1, T2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;> ring
    · refine nv v ![(2) * v ^ 3, (-1) * v + (-1) * v ^ 2 + (1) * v ^ 3, (-1) * v + (-1) * v ^ 2 + (1) * v ^ 3, (1) + (-1) * v + (-1) * v ^ 2, (1) + (-1) * v + (-1) * v ^ 2, (2)] _ rfl ?_
      rw [bx]
      ext i
      fin_cases i <;> simp [μ, Bx, T1, T2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

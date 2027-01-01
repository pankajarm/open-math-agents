import OMAStatements.S_arxiv_2203_01487_c2
import Mathlib

namespace GW2203

open Matrix OMA.S_arxiv_2203_01487_c2

/-- the general symmetric matrix with unit diagonal -/
def M (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, x, y; x, 1, z; y, z, 1]

def D (x y z : ℝ) : ℝ := 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2

theorem det_M (x y z : ℝ) : (M x y z).det = D x y z := by
  rw [det_fin_three]; simp [M, D]; ring

theorem inv_M (x y z : ℝ) (h : D x y z ≠ 0) : (M x y z)⁻¹ = (D x y z)⁻¹ •
    !![1 - z ^ 2, y * z - x, x * z - y; y * z - x, 1 - y ^ 2, x * y - z;
      x * z - y, x * y - z, 1 - x ^ 2] := by
  apply inv_eq_right_inv
  rw [Matrix.mul_smul]
  have : M x y z * !![1 - z ^ 2, y * z - x, x * z - y; y * z - x, 1 - y ^ 2, x * y - z;
      x * z - y, x * y - z, 1 - x ^ 2] = (D x y z) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, D, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [this, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem logLik_M (S : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) (h : D x y z ≠ 0) :
    logLik (M x y z) S = -Real.log (D x y z) - (S 0 0 * (1 - z ^ 2) + S 1 1 * (1 - y ^ 2)
      + S 2 2 * (1 - x ^ 2) + (S 0 1 + S 1 0) * (y * z - x) + (S 0 2 + S 2 0) * (x * z - y)
      + (S 1 2 + S 2 1) * (x * y - z)) / D x y z := by
  rw [logLik, det_M, inv_M x y z h]
  simp only [trace, diag, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  simp
  field_simp
  ring

theorem logLik_one (S : Matrix (Fin 3) (Fin 3) ℝ) : logLik 1 S = -(S 0 0 + S 1 1 + S 2 2) := by
  simp [logLik, trace, Fin.sum_univ_three]

theorem mem_E (x y z : ℝ) (hx : x ^ 2 < 1) (h : 0 < D x y z) : M x y z ∈ Elliptope := by
  refine ⟨PosDef.of_dotProduct_mulVec_pos ?_ ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  · intro v hv
    have e : star v ⬝ᵥ (M x y z *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * x * v 0 * v 1
        + 2 * y * v 0 * v 2 + 2 * z * v 1 * v 2 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_three]; ring
    rw [e]
    have hx' : 0 < 1 - x ^ 2 := by linarith
    have key : (1 - x ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * x * v 0 * v 1
        + 2 * y * v 0 * v 2 + 2 * z * v 1 * v 2) = (1 - x ^ 2) * (v 0 + x * v 1 + y * v 2) ^ 2
        + ((1 - x ^ 2) * v 1 + (z - x * y) * v 2) ^ 2 + D x y z * v 2 ^ 2 := by
      simp only [D]; ring
    refine (mul_pos_iff_of_pos_left hx').1 ?_
    rw [key]
    by_cases h2 : v 2 = 0
    · by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h0; apply hv; funext i; fin_cases i <;> assumption
        rw [h1, h2]; have := mul_pos hx' (pow_pos (abs_pos.2 h0) 2); rw [sq_abs] at this
        nlinarith
      · have h3 : 0 < ((1 - x ^ 2) * v 1) ^ 2 := by positivity
        rw [h2]
        have h4 := mul_nonneg hx'.le (sq_nonneg (v 0 + x * v 1))
        nlinarith
    · have h3 : 0 < D x y z * v 2 ^ 2 := by positivity
      have h4 := mul_nonneg hx'.le (sq_nonneg (v 0 + x * v 1 + y * v 2))
      have h5 := sq_nonneg ((1 - x ^ 2) * v 1 + (z - x * y) * v 2)
      linarith
  · intro i; fin_cases i <;> rfl

theorem of_E {Sig : Matrix (Fin 3) (Fin 3) ℝ} (h : Sig ∈ Elliptope) :
    ∃ x y z, Sig = M x y z ∧ 0 < D x y z ∧ x ^ 2 < 1 ∧ y ^ 2 < 1 ∧ z ^ 2 < 1 := by
  obtain ⟨hp, hd⟩ := h
  have hs : ∀ i j, Sig j i = Sig i j := fun i j => by simpa using hp.1.apply i j
  have hM : Sig = M (Sig 0 1) (Sig 0 2) (Sig 1 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, hd] <;> exact hs _ _
  have hpos : ∀ i j, i ≠ j → Sig i j ^ 2 < 1 := by
    intro i j hij
    have h1 := (hp.submatrix (e := ![i, j]) (by
      intro a b hab; fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hij | exact absurd hab.symm hij)).det_pos
    rw [det_fin_two] at h1
    have h2 : 0 < Sig i i * Sig j j - Sig i j * Sig j i := h1
    rw [hd, hd, hs i j] at h2
    nlinarith
  refine ⟨_, _, _, hM, ?_, hpos _ _ (by decide), hpos _ _ (by decide), hpos _ _ (by decide)⟩
  rw [← det_M, ← hM]; exact hp.det_pos

/-- the scalar inequality behind (2) -/
theorem core {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (h : d ≤ a * b) :
    0 ≤ Real.log d + (a / d - 1) + (b / d - 1) := by
  have h1 : Real.log d = Real.log a - Real.log (a / d) := by
    rw [Real.log_div ha.ne' hd.ne']; ring
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha hd)
  have h3 := Real.one_sub_inv_le_log_of_pos ha
  have h4 : a⁻¹ ≤ b / d := by
    rw [inv_eq_one_div, div_le_div_iff₀ ha hd]; linarith
  linarith

/-- the scalar argument behind (1) -/
theorem local_cond {c σ : ℝ}
    (h : ∀ t : ℝ, t ^ 2 < 1 → 0 ≤ Real.log (1 - t ^ 2) + (σ * t ^ 2 - 2 * t * c) / (1 - t ^ 2)) :
    c = 0 ∧ 1 ≤ σ := by
  have h1 : ∀ t : ℝ, t ^ 2 < 1 → t ^ 2 * (1 - t ^ 2) ≤ σ * t ^ 2 - 2 * t * c := by
    intro t ht
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - t ^ 2)
    have h3 : t ^ 2 ≤ (σ * t ^ 2 - 2 * t * c) / (1 - t ^ 2) := by have := h t ht; linarith
    rwa [le_div_iff₀ (by linarith)] at h3
  have hc : ∀ c' : ℝ, (∀ t : ℝ, t ^ 2 < 1 → t ^ 2 * (1 - t ^ 2) ≤ σ * t ^ 2 - 2 * t * c') → c' ≤ 0 := by
    intro c' h
    by_contra hc
    push Not at hc
    have hp : 0 < |σ| + c' + 1 := by positivity
    have ht0 : 0 < c' / (|σ| + c' + 1) := by positivity
    have ht1 : c' / (|σ| + c' + 1) < 1 := by
      rw [div_lt_one hp]; have := abs_nonneg σ; linarith
    have hteq : c' / (|σ| + c' + 1) * (|σ| + c' + 1) = c' := div_mul_cancel₀ _ hp.ne'
    generalize c' / (|σ| + c' + 1) = t at *
    have h4 := h t (by nlinarith)
    have h5 : t * (t * (1 - t ^ 2)) ≤ t * (σ * t - 2 * c') := by nlinarith
    have h6 := le_of_mul_le_mul_left h5 ht0
    have h7 : 0 ≤ t * (1 - t ^ 2) := mul_nonneg ht0.le (by nlinarith)
    have h8 : σ * t ≤ |σ| * t := mul_le_mul_of_nonneg_right (le_abs_self σ) ht0.le
    nlinarith [mul_pos ht0 hc]
  have hc0 : c = 0 := by
    refine le_antisymm (hc c h1) ?_
    have := hc (-c) fun t ht => by
      have := h1 (-t) (by simpa using ht)
      have e : (-t) ^ 2 = t ^ 2 := by ring
      rw [e] at this; linarith
    linarith
  refine ⟨hc0, ?_⟩
  by_contra hσ
  push Not at hσ
  rw [hc0] at h1
  have h9 := h1 (1 / 2) (by norm_num)
  have hσ0 : 0 < σ := by norm_num at h9; linarith
  have h10 := h1 (Real.sqrt ((1 - σ) / 2)) (by rw [Real.sq_sqrt (by linarith)]; linarith)
  rw [Real.sq_sqrt (by linarith)] at h10
  nlinarith

theorem diag_posDef (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) : (diagonal s).PosDef :=
  PosDef.diagonal hs

end GW2203

open GW2203 Matrix OMA.S_arxiv_2203_01487_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_01487_c2.main := by
  refine ⟨?_, ?_, diag_posDef _ (fun _ => by norm_num), ?_⟩
  · intro S ⟨hS, hmax⟩
    have hs : ∀ i j, S j i = S i j := fun i j => by simpa using hS.1.apply i j
    have h01 := local_cond (c := S 0 1) (σ := S 0 0 + S 1 1) fun t ht => by
      have hD : D t 0 0 = 1 - t ^ 2 := by simp [D]
      have hD0 : 0 < 1 - t ^ 2 := by linarith
      have h1 := hmax _ (mem_E t 0 0 ht (by rw [hD]; exact hD0))
      rw [logLik_M _ _ _ _ (by rw [hD]; exact hD0.ne'), logLik_one, hD, hs 0 1] at h1
      have h2 : (S 0 0 * (1 - 0 ^ 2) + S 1 1 * (1 - 0 ^ 2) + S 2 2 * (1 - t ^ 2)
          + (S 0 1 + S 0 1) * (0 * 0 - t) + (S 0 2 + S 2 0) * (t * 0 - 0)
          + (S 1 2 + S 2 1) * (t * 0 - 0)) / (1 - t ^ 2) = S 0 0 + S 1 1 + S 2 2 +
          ((S 0 0 + S 1 1) * t ^ 2 - 2 * t * S 0 1) / (1 - t ^ 2) := by
        field_simp; ring
      rw [h2] at h1; linarith
    have h02 := local_cond (c := S 0 2) (σ := S 0 0 + S 2 2) fun t ht => by
      have hD : D 0 t 0 = 1 - t ^ 2 := by simp [D]
      have hD0 : 0 < 1 - t ^ 2 := by linarith
      have h1 := hmax _ (mem_E 0 t 0 (by norm_num) (by rw [hD]; exact hD0))
      rw [logLik_M _ _ _ _ (by rw [hD]; exact hD0.ne'), logLik_one, hD, hs 0 2] at h1
      have h2 : (S 0 0 * (1 - 0 ^ 2) + S 1 1 * (1 - t ^ 2) + S 2 2 * (1 - 0 ^ 2)
          + (S 0 1 + S 1 0) * (t * 0 - 0) + (S 0 2 + S 0 2) * (0 * 0 - t)
          + (S 1 2 + S 2 1) * (0 * t - 0)) / (1 - t ^ 2) = S 0 0 + S 1 1 + S 2 2 +
          ((S 0 0 + S 2 2) * t ^ 2 - 2 * t * S 0 2) / (1 - t ^ 2) := by
        field_simp; ring
      rw [h2] at h1; linarith
    have h12 := local_cond (c := S 1 2) (σ := S 1 1 + S 2 2) fun t ht => by
      have hD : D 0 0 t = 1 - t ^ 2 := by simp [D]
      have hD0 : 0 < 1 - t ^ 2 := by linarith
      have h1 := hmax _ (mem_E 0 0 t (by norm_num) (by rw [hD]; exact hD0))
      rw [logLik_M _ _ _ _ (by rw [hD]; exact hD0.ne'), logLik_one, hD, hs 1 2] at h1
      have h2 : (S 0 0 * (1 - t ^ 2) + S 1 1 * (1 - 0 ^ 2) + S 2 2 * (1 - 0 ^ 2)
          + (S 0 1 + S 1 0) * (0 * t - 0) + (S 0 2 + S 2 0) * (0 * t - 0)
          + (S 1 2 + S 1 2) * (0 * 0 - t)) / (1 - t ^ 2) = S 0 0 + S 1 1 + S 2 2 +
          ((S 1 1 + S 2 2) * t ^ 2 - 2 * t * S 1 2) / (1 - t ^ 2) := by
        field_simp; ring
      rw [h2] at h1; linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact ⟨(hs 0 1).trans h01.1, h01.2.trans_eq (add_comm _ _)⟩
      | exact ⟨(hs 0 2).trans h02.1, h02.2.trans_eq (add_comm _ _)⟩
      | exact ⟨(hs 1 2).trans h12.1, h12.2.trans_eq (add_comm _ _)⟩
  · rintro s hs ⟨i, j, hij, hi, hj⟩
    refine ⟨diag_posDef s hs, fun Sig hSig => ?_⟩
    obtain ⟨x, y, z, rfl, hD, hx, hy, hz⟩ := of_E hSig
    rw [logLik_M _ _ _ _ hD.ne', logLik_one]
    simp only [diagonal_apply_eq, diagonal_apply_ne _ (show (0 : Fin 3) ≠ 1 by decide),
      diagonal_apply_ne _ (show (1 : Fin 3) ≠ 0 by decide),
      diagonal_apply_ne _ (show (0 : Fin 3) ≠ 2 by decide),
      diagonal_apply_ne _ (show (2 : Fin 3) ≠ 0 by decide),
      diagonal_apply_ne _ (show (1 : Fin 3) ≠ 2 by decide),
      diagonal_apply_ne _ (show (2 : Fin 3) ≠ 1 by decide), add_zero, zero_mul]
    have e : (s 0 * (1 - z ^ 2) + s 1 * (1 - y ^ 2) + s 2 * (1 - x ^ 2)) / D x y z =
        s 0 + s 1 + s 2 + s 0 * ((1 - z ^ 2) / D x y z - 1) + s 1 * ((1 - y ^ 2) / D x y z - 1)
          + s 2 * ((1 - x ^ 2) / D x y z - 1) := by field_simp; ring
    rw [e]
    have b0 : D x y z ≤ (1 - y ^ 2) * (1 - z ^ 2) := by simp only [D]; nlinarith [sq_nonneg (y * z - x)]
    have b1 : D x y z ≤ (1 - z ^ 2) * (1 - x ^ 2) := by simp only [D]; nlinarith [sq_nonneg (x * z - y)]
    have b2 : D x y z ≤ (1 - y ^ 2) * (1 - x ^ 2) := by simp only [D]; nlinarith [sq_nonneg (x * y - z)]
    have px : 0 < 1 - x ^ 2 := by linarith
    have py : 0 < 1 - y ^ 2 := by linarith
    have pz : 0 < 1 - z ^ 2 := by linarith
    have q0 : 0 ≤ (1 - z ^ 2) / D x y z - 1 := by
      rw [sub_nonneg, one_le_div hD]; nlinarith [sq_nonneg y]
    have q1 : 0 ≤ (1 - y ^ 2) / D x y z - 1 := by
      rw [sub_nonneg, one_le_div hD]; nlinarith [sq_nonneg z]
    have q2 : 0 ≤ (1 - x ^ 2) / D x y z - 1 := by
      rw [sub_nonneg, one_le_div hD]; nlinarith [sq_nonneg z]
    have c0 := core hD py b0
    have c1 := core hD pz b1
    have c2 := core hD py b2
    have m0 := mul_nonneg (hs 0).le q0
    have m1 := mul_nonneg (hs 1).le q1
    have m2 := mul_nonneg (hs 2).le q2
    have n0 : 1 ≤ s 0 → (1 - z ^ 2) / D x y z - 1 ≤ s 0 * ((1 - z ^ 2) / D x y z - 1) :=
      fun h => le_mul_of_one_le_left q0 h
    have n1 : 1 ≤ s 1 → (1 - y ^ 2) / D x y z - 1 ≤ s 1 * ((1 - y ^ 2) / D x y z - 1) :=
      fun h => le_mul_of_one_le_left q1 h
    have n2 : 1 ≤ s 2 → (1 - x ^ 2) / D x y z - 1 ≤ s 2 * ((1 - x ^ 2) / D x y z - 1) :=
      fun h => le_mul_of_one_le_left q2 h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (have a1 := n0 hi; have a2 := n1 hj; linarith)
      | (have a1 := n0 hi; have a2 := n2 hj; linarith)
      | (have a1 := n1 hi; have a2 := n2 hj; linarith)
      | (have a1 := n1 hi; have a2 := n0 hj; linarith)
      | (have a1 := n2 hi; have a2 := n0 hj; linarith)
      | (have a1 := n2 hi; have a2 := n1 hj; linarith)
  · rintro ⟨-, h⟩
    have hD : D (1 / 4) (1 / 4) (1 / 4) = 27 / 32 := by norm_num [D]
    have h1 := h _ (mem_E (1 / 4) (1 / 4) (1 / 4) (by norm_num) (by rw [hD]; norm_num))
    rw [logLik_M _ _ _ _ (by rw [hD]; norm_num), logLik_one, hD] at h1
    simp only [diagonal_apply_eq, diagonal_apply_ne _ (show (0 : Fin 3) ≠ 1 by decide),
      diagonal_apply_ne _ (show (1 : Fin 3) ≠ 0 by decide),
      diagonal_apply_ne _ (show (0 : Fin 3) ≠ 2 by decide),
      diagonal_apply_ne _ (show (2 : Fin 3) ≠ 0 by decide),
      diagonal_apply_ne _ (show (1 : Fin 3) ≠ 2 by decide),
      diagonal_apply_ne _ (show (2 : Fin 3) ≠ 1 by decide)] at h1
    have h2 : -(1 / 6 : ℝ) ≤ Real.log (27 / 32) := by norm_num at h1 ⊢; linarith
    have h3 : (-1 : ℝ) ≤ Real.log ((27 / 32) ^ 6) := by rw [Real.log_pow]; push_cast; linarith
    rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg] at h3
    have h4 := Real.exp_one_lt_d9
    have h5 : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := inv_strictAnti₀ (Real.exp_pos 1) h4
    have h6 : ((27 / 32 : ℝ)) ^ 6 < (2.7182818286 : ℝ)⁻¹ := by norm_num
    linarith

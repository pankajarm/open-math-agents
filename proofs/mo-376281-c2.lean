import OMAStatements.S_mo_376281_c2
import Mathlib

open UpperHalfPlane

open scoped MatrixGroups

namespace OMA.P_mo_376281_c2
open OMA.S_mo_376281_c2 EisensteinSeries

/-- The translation `T^n`. -/
def Tn (n : ℕ) : SL(2, ℤ) := ⟨!![1, (n : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `(0 -1; 1 n)`. -/
def Sn (n : ℕ) : SL(2, ℤ) := ⟨!![0, -1; 1, (n : ℤ)], by simp [Matrix.det_fin_two]⟩

theorem Tn_inj : Function.Injective Tn := by
  intro m n h
  have := congrArg (fun γ : SL(2, ℤ) => γ 0 1) h
  simpa [Tn] using this

theorem Sn_inj : Function.Injective Sn := by
  intro m n h
  have := congrArg (fun γ : SL(2, ℤ) => γ 1 1) h
  simpa [Sn] using this

theorem not_summable_inv (z : ℍ) : ¬ Summable (fun n : ℕ => ‖((z : ℂ) + n)⁻¹‖) := by
  intro h
  have hz : 0 ≤ ‖(z : ℂ)‖ := norm_nonneg _
  set A := ‖(z : ℂ)‖ + 1
  have hA : 1 ≤ A := by simp [A]
  have h2 : Summable (fun n : ℕ => A * ‖((z : ℂ) + n)⁻¹‖) := h.mul_left A
  apply Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; positivity
  · have hpos : 0 < ‖(z : ℂ) + n‖ := by
      rw [norm_pos_iff]
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact (ne_of_gt z.im_pos) this
    have hle : ‖(z : ℂ) + n‖ ≤ A * n := by
      calc ‖(z : ℂ) + n‖ ≤ ‖(z : ℂ)‖ + ‖((n : ℕ) : ℂ)‖ := norm_add_le _ _
        _ = ‖(z : ℂ)‖ + n := by simp
        _ ≤ A * n := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
    rw [norm_inv, one_div]
    rw [show A * ‖(z : ℂ) + n‖⁻¹ = A / ‖(z : ℂ) + n‖ by ring]
    rw [le_div_iff₀ hpos]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']
    linarith

theorem part1 (k : ℤ) (z : ℍ) : ¬ Summable (Rterm k 1 z) := by
  intro h
  have h1 := (h.comp_injective Tn_inj).norm
  apply not_summable_inv z
  refine h1.congr (fun n => ?_)
  simp [Rterm, Tn]

theorem part2 (k : ℤ) (z : ℍ) : ¬ Summable (Rterm k (k - 1) z) := by
  intro h
  have h1 := (h.comp_injective Sn_inj).norm
  apply not_summable_inv z
  refine h1.congr (fun n => ?_)
  simp [Rterm, Sn]

/-- The rows map. -/
def rows (γ : SL(2, ℤ)) : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (γ 1, γ 0)

theorem rows_inj : Function.Injective rows := by
  intro γ δ h
  simp only [rows, Prod.mk.injEq] at h
  ext i j
  fin_cases i
  · exact congrFun h.2 j
  · exact congrFun h.1 j

theorem summable_two (z : ℍ) (p q : ℝ) (hp : 2 < p) (hq : 2 < q) :
    Summable (fun γ : SL(2, ℤ) => ‖(γ 1 0 : ℂ) * z + γ 1 1‖ ^ (-p) *
      ‖(γ 0 0 : ℂ) * z + γ 0 1‖ ^ (-q)) := by
  have hP := (summable_one_div_norm_rpow hp).mul_left (r z ^ (-p))
  have hQ := (summable_one_div_norm_rpow hq).mul_left (r z ^ (-q))
  have hPQ := (hP.mul_of_nonneg hQ (fun x => by have := r_pos z; positivity)
    (fun x => by have := r_pos z; positivity)).comp_injective rows_inj
  refine Summable.of_nonneg_of_le (fun γ => by positivity) (fun γ => ?_) hPQ
  simp only [Function.comp, rows]
  apply mul_le_mul (summand_bound z (by linarith) (γ 1)) (summand_bound z (by linarith) (γ 0))
    (by positivity) (by have := r_pos z; positivity)

theorem part3 (k j : ℤ) (z : ℍ) (hj : 3 ≤ j) (hkj : 3 ≤ k - j) :
    Summable (fun γ => ‖Rterm k j z γ‖) := by
  have hp : (2 : ℝ) < ((k - j : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) < k - j by omega)
  have hq : (2 : ℝ) < ((j : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) < j by omega)
  refine (summable_two z _ _ hp hq).congr (fun γ => ?_)
  simp only [Rterm, norm_mul, norm_zpow]
  rw [← Real.rpow_intCast, ← Real.rpow_intCast]
  push_cast
  ring_nf

theorem bound4 (u w : ℂ) (m : ℤ) (s : ℂ) :
    ‖u ^ (-m) * w ^ (-1 : ℤ) * (‖w‖ : ℂ) ^ (-2 * s)‖ ≤
      ‖u‖ ^ (-(m : ℝ)) * ‖w‖ ^ (-(1 + 2 * s.re)) := by
  by_cases hw : w = 0
  · subst hw
    simp only [zpow_neg, zpow_one, inv_zero, mul_zero, zero_mul, norm_zero]
    positivity
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      ← Real.rpow_intCast, ← Real.rpow_intCast, mul_assoc, ← Real.rpow_add hpos]
    apply le_of_eq
    congr 2
    · push_cast; ring
    · simp; ring

theorem part4 (k : ℤ) (z : ℍ) (s : ℂ) (hk : 4 ≤ k) (hs : 1 / 2 < s.re) :
    Summable (fun γ : SL(2, ℤ) => Rterm k 1 z γ *
        (‖(γ 0 0 : ℂ) * z + γ 0 1‖ : ℂ) ^ (-2 * s)) := by
  have hp : (2 : ℝ) < ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) < k - 1 by omega)
  have hq : (2 : ℝ) < 1 + 2 * s.re := by linarith
  refine Summable.of_norm_bounded (summable_two z _ _ hp hq) (fun γ => ?_)
  exact bound4 _ _ (k - 1) s

theorem bound5 (u w : ℂ) (m : ℤ) (s : ℂ) :
    ‖u ^ (-1 : ℤ) * w ^ (-m) * (‖u‖ : ℂ) ^ (-2 * s)‖ ≤
      ‖u‖ ^ (-(1 + 2 * s.re)) * ‖w‖ ^ (-(m : ℝ)) := by
  have := bound4 w u m s
  calc ‖u ^ (-1 : ℤ) * w ^ (-m) * (‖u‖ : ℂ) ^ (-2 * s)‖
      = ‖w ^ (-m) * u ^ (-1 : ℤ) * (‖u‖ : ℂ) ^ (-2 * s)‖ := by ring_nf
    _ ≤ ‖w‖ ^ (-(m : ℝ)) * ‖u‖ ^ (-(1 + 2 * s.re)) := this
    _ = _ := mul_comm _ _

theorem part5 (k : ℤ) (z : ℍ) (s : ℂ) (hk : 4 ≤ k) (hs : 1 / 2 < s.re) :
    Summable (fun γ : SL(2, ℤ) => Rterm k (k - 1) z γ *
        (‖(γ 1 0 : ℂ) * z + γ 1 1‖ : ℂ) ^ (-2 * s)) := by
  have hq : (2 : ℝ) < ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (show (2 : ℤ) < k - 1 by omega)
  have hp : (2 : ℝ) < 1 + 2 * s.re := by linarith
  refine Summable.of_norm_bounded (summable_two z _ _ hp hq) (fun γ => ?_)
  have h := bound5 ((γ 1 0 : ℂ) * z + γ 1 1) ((γ 0 0 : ℂ) * z + γ 0 1) (k - 1) s
  have e : -(k - (k - 1)) = (-1 : ℤ) := by ring
  simp only [Rterm, e]
  exact h

end OMA.P_mo_376281_c2

theorem OMA.solution : type_of% @OMA.S_mo_376281_c2.main :=
  ⟨OMA.P_mo_376281_c2.part1, OMA.P_mo_376281_c2.part2, OMA.P_mo_376281_c2.part3,
    OMA.P_mo_376281_c2.part4, OMA.P_mo_376281_c2.part5⟩

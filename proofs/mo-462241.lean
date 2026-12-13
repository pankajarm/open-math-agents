import OMAStatements.S_mo_462241
import Mathlib
-- Credit: @pankajarm

namespace OMA.P462241
open OMA.S_mo_462241

theorem normSq_nonneg' {d : ℕ} (z : Fin d → ℝ) : 0 ≤ eucNormSq z := by
  unfold eucNormSq eucInner
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem normSq_line {d : ℕ} (z v : Fin d → ℝ) (t : ℝ) :
    eucNormSq (fun i => z i + t * v i) =
      eucNormSq z + 2 * t * eucInner z v + t ^ 2 * eucNormSq v := by
  unfold eucNormSq eucInner
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inner_grad {d : ℕ} (ε : ℝ) (z v : Fin d → ℝ) :
    eucInner (gradRegNorm ε z) v = eucInner z v / regNorm ε z := by
  unfold eucInner gradRegNorm
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inner_line {d : ℕ} (z v : Fin d → ℝ) (t : ℝ) :
    eucInner (fun i => z i + t * v i) v = eucInner z v + t * eucNormSq v := by
  unfold eucNormSq eucInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_deriv (A B C : ℝ) :
    HasDerivAt (fun t : ℝ => A + 2 * t * B + t ^ 2 * C) (2 * B) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * B) (2 * 1 * B) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const B
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * C) (((2:ℕ):ℝ) * (0:ℝ) ^ (2 - 1) * C) 0 :=
    (hasDerivAt_pow 2 (0:ℝ)).mul_const C
  have := (h1.const_add A).add h2
  refine this.congr_deriv ?_
  simp

end OMA.P462241

open OMA.S_mo_462241 OMA.P462241 in
theorem OMA.solution : type_of% @OMA.S_mo_462241.main := by
  intro d ε hε z
  set N := eucNormSq z with hN
  have hN0 : 0 ≤ N := normSq_nonneg' z
  have hA : 0 < N + ε ^ 2 := by positivity
  have hFdef : regNorm ε z = Real.sqrt (N + ε ^ 2) := rfl
  set F := regNorm ε z with hFset
  have hF : 0 < F := by rw [hFdef]; exact Real.sqrt_pos.mpr hA
  have hF2 : F ^ 2 = N + ε ^ 2 := by rw [hFdef]; exact Real.sq_sqrt hA.le
  have hle1 : Real.sqrt N ≤ F := by
    rw [hFdef]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hsN := Real.sqrt_nonneg N
  have hsN2 := Real.sq_sqrt hN0
  refine ⟨hle1, ?_, ?_, ?_⟩
  · rw [hFdef, Real.sqrt_le_left]
    · nlinarith
    · positivity
  · intro v
    set B := eucInner z v with hB
    set C := eucNormSq v with hC
    have hC0 : 0 ≤ C := normSq_nonneg' v
    have hQ : ∀ t : ℝ, regNorm ε (fun i => z i + t * v i) =
        Real.sqrt (N + ε ^ 2 + 2 * t * B + t ^ 2 * C) := by
      intro t
      unfold regNorm
      rw [normSq_line, ← hN, ← hB, ← hC]; congr 1; ring
    have hQd : HasDerivAt (fun t : ℝ => N + ε ^ 2 + 2 * t * B + t ^ 2 * C) (2 * B) 0 :=
      quad_deriv _ _ _
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (N + ε ^ 2 + 2 * t * B + t ^ 2 * C))
        (2 * B / (2 * F)) 0 := by
      have := hQd.sqrt (by simp; exact hA.ne')
      simpa [hFdef] using this
    refine ⟨?_, ?_, ?_⟩
    · rw [show (fun t : ℝ => regNorm ε (fun i => z i + t * v i)) =
          (fun t : ℝ => Real.sqrt (N + ε ^ 2 + 2 * t * B + t ^ 2 * C)) from funext hQ]
      refine hsq.congr_deriv ?_
      rw [inner_grad, ← hFset, ← hB]; field_simp
    · have hfun : (fun t : ℝ => eucInner (gradRegNorm ε (fun i => z i + t * v i)) v) =
          fun t : ℝ => (B + t * C) / Real.sqrt (N + ε ^ 2 + 2 * t * B + t ^ 2 * C) := by
        funext t
        rw [inner_grad, inner_line, hQ]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => B + t * C) C 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const C).const_add B
      have hsq0 : Real.sqrt (N + ε ^ 2 + 2 * 0 * B + 0 ^ 2 * C) = F := by
        simp [hFdef]
      have := hlin.div hsq (by rw [hsq0]; exact hF.ne')
      refine this.congr_deriv ?_
      rw [hsq0]
      unfold hessRegNorm
      rw [← hFset]
      simp only [zero_mul, add_zero]
      field_simp
      rw [hF2]
      ring
    · unfold hessRegNorm
      rw [← hFset, div_le_div_iff₀ (by positivity) hF]
      nlinarith [sq_nonneg B, sq_nonneg F]
  · intro Δb Δσ ρ hρ hcond
    have hh : ∀ j, hessRegNorm ε z (Δσ j) ≤ eucNormSq (Δσ j) / F := by
      intro j
      unfold hessRegNorm
      rw [← hFset, div_le_div_iff₀ (by positivity) hF]
      nlinarith [sq_nonneg (eucInner z (Δσ j)), sq_nonneg F]
    have hsum : ∑ j, hessRegNorm ε z (Δσ j) ≤ (∑ j, eucNormSq (Δσ j)) / F := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun j _ => hh j
    rw [inner_grad, ← hFset]
    have key : eucInner z Δb / F + 1 / 2 * ((∑ j, eucNormSq (Δσ j)) / F) =
        (2 * eucInner z Δb + ∑ j, eucNormSq (Δσ j)) / (2 * F) := by
      field_simp
    have h3 : (2 * eucInner z Δb + ∑ j, eucNormSq (Δσ j)) / (2 * F) ≤
        1 / 2 * ρ (Real.sqrt N) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hle1 hρ]
    calc eucInner z Δb / F + 1 / 2 * ∑ j, hessRegNorm ε z (Δσ j)
        ≤ eucInner z Δb / F + 1 / 2 * ((∑ j, eucNormSq (Δσ j)) / F) := by linarith
      _ ≤ 1 / 2 * ρ (Real.sqrt N) := key ▸ h3

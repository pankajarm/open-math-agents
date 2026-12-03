import OMAStatements.S_mo_151040
import Mathlib

namespace OMA.W256
open OMA.S_mo_151040

theorem Wsucc {M : Type} [AddCommGroup M] [Module ℝ M] (α : ℝ) (t : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (α * (1 - α) ^ (t + 1 - i)) • f i =
      (1 - α) • ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • f i + α • f (t + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [show t + 1 - i = t - i + 1 by omega, pow_succ, smul_smul]
    congr 1
    ring
  · simp

theorem Wsucc' (α : ℝ) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), α * (1 - α) ^ (t + 1 - i) =
      (1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) + α := by
  have := Wsucc α t (fun _ => (1 : ℝ))
  simpa using this

theorem key {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (hC : C.PosSemidef) (t : ℕ) :
    ((1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1) ∧
    ((state α x m C t).1 = (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i) ∧
    ((state α x m C t).2 + Matrix.vecMulVec (state α x m C t).1 (state α x m C t).1 =
      (1 - α) ^ t • (C + Matrix.vecMulVec m m) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i) (x i)) ∧
    (state α x m C t).2.PosSemidef := by
  induction t with
  | zero => simp [state, hC]
  | succ t ih =>
    obtain ⟨hw, hμ, hQ, hP⟩ := ih
    set μ := (state α x m C t).1 with hμdef
    set S := (state α x m C t).2 with hSdef
    have hst : state α x m C (t + 1) =
        (μ + α • (x (t + 1) - μ),
          (1 - α) • (S + α • Matrix.vecMulVec (x (t + 1) - μ) (x (t + 1) - μ))) := rfl
    rw [hst]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Wsucc', pow_succ]
      linear_combination (1 - α) * hw
    · dsimp only
      rw [Wsucc, hμ, pow_succ]
      module
    · dsimp only
      rw [Wsucc, pow_succ]
      have e : (1 - α) • (S + α • Matrix.vecMulVec (x (t + 1) - μ) (x (t + 1) - μ)) +
          Matrix.vecMulVec (μ + α • (x (t + 1) - μ)) (μ + α • (x (t + 1) - μ)) =
          (1 - α) • (S + Matrix.vecMulVec μ μ) + α • Matrix.vecMulVec (x (t + 1)) (x (t + 1)) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e, hQ]
      module
    · dsimp only
      apply Matrix.PosSemidef.smul _ (by linarith)
      apply Matrix.PosSemidef.add hP
      apply Matrix.PosSemidef.smul _ h0.le
      have := Matrix.posSemidef_vecMulVec_self_star (x (t + 1) - μ)
      simpa using this

theorem final (N : ℕ) (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (hC : C.PosSemidef) (t : ℕ) :
    let μ := (state α x m C t).1
    let S := (state α x m C t).2
    ((1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1) ∧
    (μ = (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i) ∧
    (S = (1 - α) ^ t • (C + Matrix.vecMulVec (m - μ) (m - μ)) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i - μ) (x i - μ)) ∧
    S.PosSemidef := by
  intro μ S
  obtain ⟨hw, hμ, hQ, hP⟩ := key α x m C h0 h1 hC t
  refine ⟨hw, hμ, ?_, hP⟩
  ext i j
  have hμi : ∀ l, μ l = (1 - α) ^ t * m l + ∑ k ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - k) * x k l := by
    intro l
    have := congrFun hμ l
    simpa [Finset.sum_apply] using this
  have hQij := congrFun (congrFun hQ i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply,
    smul_eq_mul] at hQij
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply,
    smul_eq_mul, Pi.sub_apply]
  have hsum : ∑ k ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - k) * ((x k i - μ i) * (x k j - μ j)) =
      ∑ k ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - k) * (x k i * x k j)
        - μ i * ∑ k ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - k) * x k j
        - μ j * ∑ k ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - k) * x k i
        + μ i * μ j * ∑ k ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - k) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  have hi := hμi i
  have hj := hμi j
  linear_combination hQij - (μ i * μ j) * hw - μ j * hi - μ i * hj

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C h0 h1 hC t
  exact OMA.W256.final N α x m C h0 h1 hC t

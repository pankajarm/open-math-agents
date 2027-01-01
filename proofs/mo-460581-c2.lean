import OMAStatements.S_mo_460581_c2
import Mathlib

open scoped ComplexOrder
open Matrix

namespace Op460581

lemma pow_mulVec {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ)
    (h : X *ᵥ v = μ • v) (k : ℕ) : (X ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

lemma part1 (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (A₁ A₂ A₃ C X : Matrix n n ℂ)
    (u₀ u₁ u₂ u₃ : ℝ) (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂) (h3 : 0 ≤ u₃) (h0 : 0 < u₀) (hC : C.PosDef)
    (hX : X.PosSemidef) :
    u₃ • (A₃ * X ^ 3 * A₃ᴴ) + u₂ • (A₂ * X ^ 2 * A₂ᴴ) + u₁ • (A₁ * X * A₁ᴴ) + u₀ • C ≠ 0 := by
  have p3 : (u₃ • (A₃ * X ^ 3 * A₃ᴴ)).PosSemidef :=
    ((hX.pow 3).mul_mul_conjTranspose_same A₃).smul h3
  have p2 : (u₂ • (A₂ * X ^ 2 * A₂ᴴ)).PosSemidef :=
    ((hX.pow 2).mul_mul_conjTranspose_same A₂).smul h2
  have p1 : (u₁ • (A₁ * X * A₁ᴴ)).PosSemidef :=
    (hX.mul_mul_conjTranspose_same A₁).smul h1
  have p0 : (u₀ • C).PosDef := hC.smul h0
  have hS := Matrix.PosDef.posSemidef_add ((p3.add p2).add p1) p0
  intro h0'
  rw [h0'] at hS
  have := hS.trace_pos
  simp at this

end Op460581

theorem OMA.solution : type_of% @OMA.S_mo_460581_c2.main := by
  refine ⟨Op460581.part1, ?_, ?_⟩
  · intro n _ _ X u₀ u₁ u₂ u₃ μ v hv hX hp
    have hmv := congrArg (fun M => M *ᵥ v) hp
    simp only [add_mulVec, smul_mulVec, Op460581.pow_mulVec X μ v hX, one_mulVec,
      zero_mulVec, hX] at hmv
    have : ((u₃ : ℂ) * μ ^ 3 + u₂ * μ ^ 2 + u₁ * μ + u₀) • v = 0 := by
      rw [← hmv]
      simp only [add_smul, mul_smul]
      simp only [← Complex.coe_smul]
    rcases smul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hv
  · intro n _ _ u₀ u₁ u₂ u₃ lam hlam hp
    refine ⟨Matrix.PosSemidef.one.smul hlam, ?_⟩
    simp only [smul_pow, one_pow, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    have : u₃ * lam ^ 3 + u₂ * lam ^ 2 + u₁ * lam + u₀ = 0 := hp
    rw [this, zero_smul]

import OMAStatements.S_mo_431801_c2
import Mathlib

namespace T5Q431801

open Quaternion OMA.S_mo_431801_c2

lemma expMul (u : ℍ[ℝ]) (a b : ℝ) :
    NormedSpace.exp (a • u) * NormedSpace.exp (b • u) = NormedSpace.exp ((a + b) • u) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  rw [add_smul, NormedSpace.exp_add_of_commute]
  exact ((Commute.refl u).smul_left a).smul_right b

lemma weyl (n : ℕ) (u : ℍ[ℝ]) :
    (NormedSpace.exp u - NormedSpace.exp (-u)) *
        ∑ k ∈ Finset.range (n + 1), NormedSpace.exp (((n : ℝ) - 2 * k) • u) =
      NormedSpace.exp (((n : ℝ) + 1) • u) - NormedSpace.exp (-(((n : ℝ) + 1) • u)) := by
  set g : ℕ → ℍ[ℝ] := fun k => NormedSpace.exp (((n : ℝ) + 1 - 2 * k) • u) with hg
  have h1 : NormedSpace.exp u = NormedSpace.exp ((1 : ℝ) • u) := by rw [one_smul]
  have h2 : NormedSpace.exp (-u) = NormedSpace.exp ((-1 : ℝ) • u) := by rw [neg_one_smul]
  rw [h1, h2, Finset.mul_sum]
  have : ∀ k ∈ Finset.range (n + 1),
      (NormedSpace.exp ((1 : ℝ) • u) - NormedSpace.exp ((-1 : ℝ) • u)) *
        NormedSpace.exp (((n : ℝ) - 2 * k) • u) = g k - g (k + 1) := by
    intro k _
    rw [sub_mul, expMul, expMul, hg]
    simp only
    congr 2
    · ring_nf
    · push_cast; ring_nf
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub']
  simp only [hg]
  congr 2
  · simp
  · rw [← neg_smul]; congr 1; push_cast; ring

lemma normSmul (a : ℝ) (u : ℍ[ℝ]) : ‖a • u‖ = |a| * ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs]

lemma realPart (n : ℕ) (u : ℍ[ℝ]) (hu : u.re = 0) :
    ∑ k ∈ Finset.range (n + 1), NormedSpace.exp (((n : ℝ) - 2 * k) • u) =
      ((∑ k ∈ Finset.range (n + 1), Real.cos (((n : ℝ) - 2 * k) * ‖u‖) : ℝ) : ℍ[ℝ]) := by
  set h : ℝ → ℝ := fun a => Real.sin ‖a • u‖ / ‖a • u‖ * a with hh
  have hodd : ∀ a, h (-a) = - h a := by
    intro a; simp only [hh, neg_smul, norm_neg]; ring
  have hexp : ∀ a : ℝ, NormedSpace.exp (a • u) = ((Real.cos (a * ‖u‖) : ℝ) : ℍ[ℝ]) + h a • u := by
    intro a
    have hre : (a • u).re = 0 := by simp [hu]
    rw [Quaternion.exp_of_re_eq_zero _ hre, normSmul]
    have hc : Real.cos (|a| * ‖u‖) = Real.cos (a * ‖u‖) := by
      rw [← abs_of_nonneg (norm_nonneg u), ← abs_mul, Real.cos_abs, abs_of_nonneg (norm_nonneg u)]
    rw [hc]
    simp only [hh, normSmul, smul_smul]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have hS : ∑ k ∈ Finset.range (n + 1), h ((n : ℝ) - 2 * k) = 0 := by
    have href := Finset.sum_range_reflect (fun k => h ((n : ℝ) - 2 * k)) (n + 1)
    have : ∑ j ∈ Finset.range (n + 1), h ((n : ℝ) - 2 * ((n + 1 - 1 - j : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), - h ((n : ℝ) - 2 * j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← hodd]; congr 1
      rw [show n + 1 - 1 - j = n - j by omega, Nat.cast_sub hjn]; ring
    rw [this, Finset.sum_neg_distrib] at href
    linarith
  rw [hS, zero_smul, add_zero]
  exact (map_sum (algebraMap ℝ ℍ[ℝ]) _ _).symm

end T5Q431801

theorem OMA.solution : type_of% @OMA.S_mo_431801_c2.main := by
  intro n x
  refine ⟨T5Q431801.weyl n (OMA.S_mo_431801_c2.imQuat x), T5Q431801.realPart n _ rfl, ?_⟩
  have h0 : OMA.S_mo_431801_c2.imQuat 0 = 0 := by ext <;> rfl
  simp [OMA.S_mo_431801_c2.ch, h0]

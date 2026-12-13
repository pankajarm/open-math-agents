import OMAStatements.S_mo_349436
import Mathlib
-- Credit: @pankajarm
open Filter Topology

namespace OMA.X213w7_349436
open OMA.S_mo_349436

theorem zpow_slope (m : ℤ) :
    Tendsto (fun ε : ℝ => ((1 + ε) ^ m - (1 + ε) ^ (-m)) / ε) (nhdsWithin 0 {0}ᶜ)
      (𝓝 (2 * (m : ℝ))) := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 0 := (hasDerivAt_id 0).const_add 1
  have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ m) ((m : ℝ) * (1 + 0) ^ (m - 1) * 1) 0 :=
    (hasDerivAt_zpow m (1 + 0) (Or.inl (by norm_num))).comp 0 hlin
  have h2 : HasDerivAt (fun y : ℝ => (1 + y) ^ (-m)) (((-m : ℤ) : ℝ) * (1 + 0) ^ (-m - 1) * 1) 0 :=
    (hasDerivAt_zpow (-m) (1 + 0) (Or.inl (by norm_num))).comp 0 hlin
  have h := (h1.sub h2).tendsto_slope_zero
  simp only [add_zero, one_zpow, mul_one, zero_add, smul_eq_mul] at h
  push_cast at h
  refine h.congr' ?_ |>.trans (le_of_eq (by congr 1; ring))
  filter_upwards with ε
  simp only [Pi.sub_apply, add_zero, one_zpow, sub_self, sub_zero, div_eq_inv_mul]

theorem entry {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i j : Fin n) :
    (P * Matrix.diagonal d * Pinv) i j = ∑ k, P i k * d k * Pinv k j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem conj_one {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ) (d e : Fin n → ℝ)
    (hPinvP : Pinv * P = 1) (hPP : P * Pinv = 1) (hde : ∀ i, d i * e i = 1) :
    P * Matrix.diagonal d * Pinv * (P * Matrix.diagonal e * Pinv) = 1 := by
  have : Matrix.diagonal d * Matrix.diagonal e = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hde]
  calc P * Matrix.diagonal d * Pinv * (P * Matrix.diagonal e * Pinv)
      = P * Matrix.diagonal d * (Pinv * P) * Matrix.diagonal e * Pinv := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hPinvP, Matrix.mul_one, Matrix.mul_assoc P, this, Matrix.mul_one, hPP]

theorem diff_tendsto {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (c : Fin n → ℤ)
    (i j : Fin n) :
    Tendsto
      (fun ε : ℝ => ((Rmat P Pinv s c (1 + ε) - Smat P Pinv s c (1 + ε)) i j) / ε)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (Amat P Pinv s c i j)) := by
  have hform : (fun ε : ℝ => ((Rmat P Pinv s c (1 + ε) - Smat P Pinv s c (1 + ε)) i j) / ε) =
      fun ε => ∑ k, P i k * s k * Pinv k j * (((1 + ε) ^ c k - (1 + ε) ^ (-c k)) / ε) := by
    funext ε
    rw [Matrix.sub_apply, Rmat, Smat, entry, entry, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hA : Amat P Pinv s c i j = ∑ k, P i k * s k * Pinv k j * (2 * (c k : ℝ)) := by
    rw [Amat, entry]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hform, hA]
  exact tendsto_finsetSum _ fun k _ => (zpow_slope (c k)).const_mul _

theorem part_main : ∀ (n : ℕ) (P Pinv : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (c : Fin n → ℤ),
      P * Pinv = 1 → Pinv * P = 1 → (∀ i, s i = 1 ∨ s i = -1) →
      (∀ q : ℝ, q ≠ 0 → Rmat P Pinv s c q * Smat P Pinv s c q = 1) ∧
      Rmat P Pinv s c 1 * Rmat P Pinv s c 1 = 1 ∧
      (∀ i j : Fin n,
        Filter.Tendsto
          (fun ε : ℝ => ((Rmat P Pinv s c (1 + ε) - Smat P Pinv s c (1 + ε)) i j) / ε)
          (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Pinv s c i j))) ∧
      (∀ p q : Fin n × Fin n,
        Filter.Tendsto
          (fun ε : ℝ =>
            ((kronecker (Rmat P Pinv s c (1 + ε)) (Rmat P Pinv s c (1 + ε)) +
              kronecker (Smat P Pinv s c (1 + ε)) (Smat P Pinv s c (1 + ε)) -
              kronecker (Rmat P Pinv s c (1 + ε)) (Smat P Pinv s c (1 + ε)) -
              kronecker (Smat P Pinv s c (1 + ε)) (Rmat P Pinv s c (1 + ε))) p q) / ε ^ 2)
          (nhdsWithin 0 {0}ᶜ)
          (nhds (kronecker (Amat P Pinv s c) (Amat P Pinv s c) p q))) := by
  intro n P Pinv s c hPP hPinvP hs
  have hs2 : ∀ i, s i * s i = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, diff_tendsto P Pinv s c, ?_⟩
  · intro q hq
    exact conj_one P Pinv _ _ hPinvP hPP fun i => by
      have : q ^ c i ≠ 0 := zpow_ne_zero _ hq
      rw [zpow_neg, show s i * q ^ c i * (s i * (q ^ c i)⁻¹) =
        (s i * s i) * (q ^ c i * (q ^ c i)⁻¹) by ring, mul_inv_cancel₀ this, hs2 i, one_mul]
  · exact conj_one P Pinv _ _ hPinvP hPP fun i => by
      simp only [one_zpow, mul_one]; exact hs2 i
  · intro p q
    have h := (diff_tendsto P Pinv s c p.1 q.1).mul (diff_tendsto P Pinv s c p.2 q.2)
    refine h.congr' (Eventually.of_forall fun ε => ?_)
    simp only [kronecker, Matrix.add_apply, Matrix.sub_apply]
    ring

end OMA.X213w7_349436

theorem OMA.solution : type_of% @OMA.S_mo_349436.main :=
  ⟨OMA.X213w7_349436.part_main, by norm_num⟩

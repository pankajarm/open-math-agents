import OMAStatements.S_mo_36409_c2
import Mathlib

open scoped InnerProductSpace

namespace Mo36409c2

open OMA.S_mo_36409_c2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

lemma energy_eq (B : H →ₗ[ℝ] H) (φ : Fin n → H) (q : Fin n → ℝ) :
    energy (fun i j => ⟪φ i, B (φ j)⟫_ℝ) q =
      ⟪∑ i, q i • φ i, B (∑ j, q j • φ j)⟫_ℝ := by
  unfold energy
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

lemma mulVec_eq (A : H →ₗ[ℝ] H) (φ : Fin n → H) (q : Fin n → ℝ) (i : Fin n) :
    (Matrix.mulVec (coulombMatrix A φ) q) i = ⟪φ i, A (∑ j, q j • φ j)⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, coulombMatrix]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right]
  ring

lemma energy_mulVec (A : H →ₗ[ℝ] H) (φ : Fin n → H) (q : Fin n → ℝ) :
    energy (coulombMatrix A φ) q = ∑ i, q i * (Matrix.mulVec (coulombMatrix A φ) q) i := by
  unfold energy
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma li_iff (φ : Fin n → H) :
    LinearIndependent ℝ φ ↔ ∀ q : Fin n → ℝ, q ≠ 0 → ∑ i, q i • φ i ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h q hq hs
    exact hq (funext (h q hs))
  · intro h q hs i
    by_contra hi
    exact h q (fun h0 => hi (by rw [h0]; rfl)) hs

end Mo36409c2

open OMA.S_mo_36409_c2 Mo36409c2 in
theorem OMA.solution : type_of% @OMA.S_mo_36409_c2.main := by
  intro H _ _ n A φ hsym hpos
  have hE : ∀ q, energy (coulombMatrix A φ) q = ⟪∑ i, q i • φ i, A (∑ j, q j • φ j)⟫_ℝ :=
    fun q => energy_eq A φ q
  have hnn : ∀ x : H, 0 ≤ ⟪x, A x⟫_ℝ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hpd : (∀ q, q ≠ 0 → 0 < energy (coulombMatrix A φ) q) ↔ LinearIndependent ℝ φ := by
    rw [li_iff]
    constructor
    · intro h q hq hs
      have := h q hq
      rw [hE, hs] at this
      simp at this
    · intro h q hq
      rw [hE]
      exact hpos _ (h q hq)
  refine ⟨?_, ?_, hpd, ?_, ?_⟩
  · intro i j
    simp only [coulombMatrix]
    rw [hsym, real_inner_comm]
  · intro q
    rw [hE]
    exact hnn _
  · rw [← hpd]
    constructor
    · intro hdet q hq
      rw [hE]
      refine lt_of_le_of_ne (hnn _) ?_
      intro h0
      have hx : ∑ i, q i • φ i = 0 := by
        by_contra hx
        exact absurd h0.symm (ne_of_gt (hpos _ hx))
      apply hdet
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨q, hq, funext fun i => ?_⟩
      rw [mulVec_eq, hx, map_zero, inner_zero_right]
      rfl
    · intro h hdet
      rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
      obtain ⟨v, hv, hJv⟩ := hdet
      have := h v hv
      rw [energy_mulVec, hJv] at this
      simp at this
  · intro c hc q
    have hG := energy_eq (LinearMap.id) φ q
    simp only [LinearMap.id_apply] at hG
    rw [hG, hE, real_inner_self_eq_norm_sq]
    exact hc _

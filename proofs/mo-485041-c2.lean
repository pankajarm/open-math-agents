import OMAStatements.S_mo_485041_c2
import Mathlib

namespace MO485041C2

open OMA.S_mo_485041_c2 Matrix

theorem gram_eq {N d : ℕ} (V : Fin N → Fin d → ℝ) :
    gram V = Matrix.of V * (Matrix.of V)ᴴ := by
  ext i j
  simp [OMA.S_mo_485041_c2.gram, Matrix.mul_apply]

theorem gram_psd {N d : ℕ} (V : Fin N → Fin d → ℝ) : (gram V).PosSemidef := by
  rw [gram_eq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem trace_gram {N d : ℕ} (V : Fin N → Fin d → ℝ) (h : ∀ i, ∑ k, V i k * V i k = 1) :
    (gram V).trace = N := by
  simp [Matrix.trace, Matrix.diag, OMA.S_mo_485041_c2.gram, h]

theorem eig_nonneg {N d : ℕ} (V : Fin N → Fin d → ℝ) (t : ℝ) (ht : eigen (gram V) t) : 0 ≤ t := by
  obtain ⟨x, hx, hMx⟩ := ht
  have h0 := (gram_psd V).dotProduct_mulVec_nonneg x
  rw [hMx, dotProduct_smul, star_trivial, smul_eq_mul] at h0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hs : 0 < x ⬝ᵥ x := by
    unfold dotProduct
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  exact nonneg_of_mul_nonneg_left h0 hs

theorem rank_gram {N d : ℕ} (V : Fin N → Fin d → ℝ) : (gram V).rank ≤ d := by
  rw [gram_eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem det_gram {N d : ℕ} (V : Fin N → Fin d → ℝ) (hd : d < N) : (gram V).det = 0 := by
  by_contra h
  have := Matrix.rank_of_det_ne_zero h
  have h2 := rank_gram V
  rw [this, Fintype.card_fin] at h2
  omega

theorem zero_eig {N d : ℕ} (V : Fin N → Fin d → ℝ) (hd : d < N) : eigen (gram V) 0 := by
  obtain ⟨x, hx, h⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := gram V)).2 (det_gram V hd)
  exact ⟨x, hx, by rw [h, zero_smul]⟩

end MO485041C2

theorem OMA.solution : type_of% @OMA.S_mo_485041_c2.main := by
  intro N d V h
  exact ⟨MO485041C2.trace_gram V h, MO485041C2.eig_nonneg V, MO485041C2.rank_gram V,
    fun hd => ⟨MO485041C2.det_gram V hd, MO485041C2.zero_eig V hd⟩⟩

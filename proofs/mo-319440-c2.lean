import OMAStatements.S_mo_319440_c2
import Mathlib

namespace P319440
open Matrix OMA.S_mo_319440_c2

theorem normal {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hg : IsMetric g) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.det ≠ 0 ∧ Pᵀ * g * P = 1 := by
  obtain ⟨hs, hd⟩ := hg
  have hB : (Matrix.toBilin' g).IsSymm := by
    refine ⟨fun x y => ?_⟩
    simp only [Matrix.toBilin'_apply']
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  let b := v.reindex (finCongr (Module.finrank_fin_fun ℂ (n := n)))
  have hb : ∀ i j, i ≠ j → b i ⬝ᵥ (g *ᵥ b j) = 0 := by
    intro i j hij
    have := hv (i := (finCongr (Module.finrank_fin_fun ℂ (n := n))).symm i)
      (j := (finCongr (Module.finrank_fin_fun ℂ (n := n))).symm j) (by simpa using hij)
    simpa [Function.onFun, Matrix.toBilin'_apply', b, Module.Basis.reindex_apply] using this
  let P : Matrix (Fin n) (Fin n) ℂ := of fun i j => b j i
  have hP : P.det ≠ 0 := by
    have : IsUnit P := by
      apply linearIndependent_cols_iff_isUnit.mp
      exact b.linearIndependent
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  have entry : ∀ i j, (Pᵀ * g * P) i j = b i ⬝ᵥ (g *ᵥ b j) := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply']
    rfl
  have hD : Pᵀ * g * P = diagonal fun i => b i ⬝ᵥ (g *ᵥ b i) := by
    ext i j
    rw [entry, diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact hb i j h
  have he : ∀ i, b i ⬝ᵥ (g *ᵥ b i) ≠ 0 := by
    have h1 : (Pᵀ * g * P).det ≠ 0 := by
      rw [det_mul, det_mul, det_transpose]
      exact mul_ne_zero (mul_ne_zero hP hd) hP
    rw [hD, det_diagonal] at h1
    exact fun i => (Finset.prod_ne_zero_iff.mp h1) i (Finset.mem_univ i)
  choose r hr using fun i => IsAlgClosed.exists_eq_mul_self (b i ⬝ᵥ (g *ᵥ b i))
  have hr0 : ∀ i, r i ≠ 0 := fun i h => he i (by rw [hr, h, zero_mul])
  refine ⟨P * diagonal fun i => (r i)⁻¹, ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero hP (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hr0 i))
  · have : (P * diagonal fun i => (r i)⁻¹)ᵀ * g * (P * diagonal fun i => (r i)⁻¹) =
        (diagonal fun i => (r i)⁻¹) * (Pᵀ * g * P) * diagonal fun i => (r i)⁻¹ := by
      rw [transpose_mul, diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [this, hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [hr i]
    have := hr0 i
    field_simp

theorem null {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hg : IsMetric g) (hn : 2 ≤ n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ v ⬝ᵥ (g *ᵥ v) = 0 := by
  obtain ⟨P, hP, h⟩ := normal g hg
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let w : Fin n → ℂ := Pi.single i0 1 + Pi.single i1 Complex.I
  have hw : w ≠ 0 := by
    intro h0
    have := congrFun h0 i0
    simp [w, h01] at this
  refine ⟨P *ᵥ w, ?_, ?_⟩
  · intro h0
    exact hw (Matrix.eq_zero_of_mulVec_eq_zero hP h0)
  · have e : (P *ᵥ w) ⬝ᵥ (g *ᵥ (P *ᵥ w)) = w ⬝ᵥ ((Pᵀ * g * P) *ᵥ w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
    rw [e, h, one_mulVec]
    simp [w, h01, h01.symm]

theorem joined {n : ℕ} (g h : Matrix (Fin n) (Fin n) ℂ) (hg : IsMetric g) (hh : IsMetric h) :
    ∃ γ : Path g h, ∀ t, IsMetric (γ t) := by
  let q : Polynomial ℂ := (g.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (h - g).map Polynomial.C).det
  have hq : ∀ z : ℂ, q.eval z = (g + z • (h - g)).det := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  have hq0 : q ≠ 0 := by
    intro h0
    have := hq 0
    rw [h0] at this
    simp at this
    exact hg.2 this.symm
  have hc : ({z : ℂ | q.IsRoot z} : Set ℂ).Countable := (Polynomial.finite_setOfPred_isRoot hq0).countable
  have hp := hc.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have m0 : (0 : ℂ) ∈ {z : ℂ | q.IsRoot z}ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot, hq]
    simpa using hg.2
  have m1 : (1 : ℂ) ∈ {z : ℂ | q.IsRoot z}ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot, hq]
    simpa using hh.2
  obtain ⟨γ, hγ⟩ := hp.joinedIn 0 m0 1 m1
  refine ⟨⟨⟨fun t => g + γ t • (h - g), by fun_prop⟩, by simp, by simp⟩, fun t => ⟨?_, ?_⟩⟩
  · change (g + γ t • (h - g))ᵀ = g + γ t • (h - g)
    rw [transpose_add, transpose_smul, transpose_sub, hg.1, hh.1]
  · change (g + γ t • (h - g)).det ≠ 0
    rw [← hq]
    exact hγ t

end P319440

open Matrix OMA.S_mo_319440_c2 P319440 in
theorem OMA.solution : type_of% @OMA.S_mo_319440_c2.main := by
  refine ⟨fun n g hg => normal g hg, fun n g hg hn => null g hg hn,
    fun n g h hg hh => joined g h hg hh, ?_⟩
  rintro n g h - - h1 h2 ⟨γ, hγ⟩
  have hc : Continuous fun t => (γ t).det := γ.continuous.matrix_det
  have h3 : (0 : ℝ) ∈ Set.Icc (γ 0).det (γ 1).det := by
    rw [γ.source, γ.target]
    exact ⟨h1.le, h2.le⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, h3.1⟩ ⟨1, h3.2⟩
  exact (hγ t).2 ht

import OMAStatements.S_mo_138162
import Mathlib
-- Credit: @pankajarm

open Matrix
open scoped Matrix

namespace OMA.X452a

theorem exists_sub {m : ℕ} {ι : Type} (v : Fin m → (ι → ℝ)) :
    ∃ S : Finset (Fin m), LinearIndependent ℝ (fun i : S => v i) ∧
      ∀ i, v i ∈ Submodule.span ℝ (Set.range (fun i : S => v i)) := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn ℝ v
  refine ⟨s.toFinset, ?_, ?_⟩
  · have : LinearIndepOn ℝ v (↑(s.toFinset) : Set (Fin m)) := by
      rw [Set.coe_toFinset]; exact hs
    exact this
  · intro i
    have hsub : v '' s ⊆ Set.range (fun i : s.toFinset => v i) := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨⟨j, Set.mem_toFinset.mpr hj⟩, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.subset_span (hsub ⟨i, hi, rfl⟩)
    · obtain ⟨a, ha, h⟩ := hmax i hi
      have h2 := Submodule.span_mono hsub h
      have h3 := Submodule.smul_mem _ a⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h3

theorem gram_unit {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (hB : Function.Injective B.mulVec) :
    IsUnit (Bᵀ * B).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro y z hyz
  apply hB
  have h0 : (Bᵀ * B) *ᵥ (y - z) = 0 := by
    rw [Matrix.mulVec_sub, hyz, sub_self]
  have h1 : (B *ᵥ (y - z)) ⬝ᵥ (B *ᵥ (y - z)) = 0 := by
    have := congrArg (fun w => (y - z) ⬝ᵥ w) h0
    simp only [dotProduct_zero] at this
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
    exact this
  have h2 := dotProduct_self_eq_zero.mp h1
  rw [Matrix.mulVec_sub, sub_eq_zero] at h2
  exact h2

end OMA.X452a

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  intro n m A₀ P A _ ⟨x0, hx0⟩
  classical
  obtain ⟨S, hli, hsp⟩ := OMA.X452a.exists_sub (ι := Fin n × Fin n) (fun i p => A i p.1 p.2)
  have hb : (fun p : Fin n × Fin n => (P - A₀) p.1 p.2) ∈
      Submodule.span ℝ (Set.range (fun i : S => (fun p : Fin n × Fin n => A i p.1 p.2))) := by
    have : (fun p : Fin n × Fin n => (P - A₀) p.1 p.2) =
        ∑ i, x0 i • (fun p : Fin n × Fin n => A i p.1 p.2) := by
      funext p
      rw [← hx0]
      simp [Matrix.sum_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hsp i))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
  refine ⟨S, fun i => if h : i ∈ S then c ⟨i, h⟩ else 0, ?_⟩
  intro B
  have hBc : B *ᵥ c = fun p => (P - A₀) p.1 p.2 := by
    rw [← hc]
    funext p
    simp [Matrix.mulVec, dotProduct, B, Finset.sum_apply, mul_comm]
  have hinj : Function.Injective B.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    exact hli
  have hu := OMA.X452a.gram_unit B hinj
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro i
    have hk : ((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ (B *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [← hBc, hk]
    simp
  · intro i hi
    simp [hi]
  · ext a b
    have h := congrFun hBc (a, b)
    simp only [Matrix.mulVec, dotProduct, B, Matrix.sub_apply] at h
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have : ∑ i, (if h : i ∈ S then c ⟨i, h⟩ else 0) * A i a b = ∑ i : S, A i a b * c i := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi]),
        ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
    rw [this, h]; ring

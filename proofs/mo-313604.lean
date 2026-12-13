import OMAStatements.S_mo_313604
import Mathlib
-- Credit: @pankajarm

theorem OMA.x212w4_e1 (n : ℕ) (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (h : Module.finrank ℝ P = Module.finrank ℝ Q) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Submodule.map U.toLinearMap P = Q := by
  let e : P ≃ₗᵢ[ℝ] Q := (stdOrthonormalBasis ℝ P).repr.trans
    ((stdOrthonormalBasis ℝ Q).reindex (finCongr h.symm)).repr.symm
  let L : P →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := Q.subtypeₗᵢ.comp e.toLinearIsometry
  let U := L.extend.toLinearIsometryEquiv rfl
  have hU : ∀ p : P, U p = (e p : EuclideanSpace ℝ (Fin n)) := fun p => by
    show L.extend p = _
    rw [LinearIsometry.extend_apply]
    rfl
  refine ⟨U, ?_⟩
  ext v
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := hU ⟨p, hp⟩
    simp only at this
    show U p ∈ Q
    rw [this]
    exact (e ⟨p, hp⟩).2
  · intro hv
    refine ⟨(e.symm ⟨v, hv⟩ : P), (e.symm ⟨v, hv⟩).2, ?_⟩
    have := hU (e.symm ⟨v, hv⟩)
    show U _ = v
    rw [this]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_313604.main := by
  refine ⟨OMA.x212w4_e1, ?_⟩
  intro n K hK P Q
  obtain ⟨U, hU⟩ := OMA.x212w4_e1 n P.1 Q.1 (P.2.trans Q.2.symm)
  exact hK U P Q hU

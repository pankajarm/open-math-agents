import OMAStatements.S_mo_141086
import Mathlib

open Matrix
open OMA.S_mo_141086 (mainProp rightMulLin ext1Module omega1Module gabberRameroIdeal omega1AnnIdeal)

theorem OMA.solution : type_of% @OMA.S_mo_141086.main := by
  show mainProp
  intro B _ n M
  have h1 : ∀ b : B, b ∈ gabberRameroIdeal M ↔ ∃ X : Matrix (Fin n) (Fin n) B, X * M = b • 1 := by
    intro b
    unfold gabberRameroIdeal
    rw [Submodule.mem_annihilator]
    constructor
    · intro h
      have := h (Submodule.Quotient.mk 1) trivial
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
      obtain ⟨X, hX⟩ := this
      exact ⟨X, hX⟩
    · rintro ⟨X, hX⟩ m _
      obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨Y * X, ?_⟩
      show Y * X * M = b • Y
      rw [Matrix.mul_assoc, hX, Matrix.mul_smul, Matrix.mul_one]
  have h2 : OMA.S_mo_141086.differentIdeal M ≤ gabberRameroIdeal M := by
    unfold OMA.S_mo_141086.differentIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (h1 _).2 ⟨M.adjugate, M.adjugate_mul⟩
  have key : ∀ (b : B) (X : Matrix (Fin n) (Fin n) B), X.det * M.det = (b • (1 : Matrix (Fin n) (Fin n) B)).det →
      b ^ n ∈ OMA.S_mo_141086.differentIdeal M := by
    intro b X h
    rw [det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact Ideal.mem_span_singleton'.2 ⟨X.det, h⟩
  have h3 : ∀ b : B, b ∈ gabberRameroIdeal M → b ^ n ∈ OMA.S_mo_141086.differentIdeal M := by
    intro b hb
    obtain ⟨X, hX⟩ := (h1 b).1 hb
    exact key b X (by rw [← det_mul, hX])
  have h4 : OMA.S_mo_141086.differentIdeal M ≤ omega1AnnIdeal M := by
    unfold OMA.S_mo_141086.differentIdeal omega1AnnIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_annihilator]
    intro m _
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨M.adjugate *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have h5 : ∀ b : B, b ∈ omega1AnnIdeal M → b ^ n ∈ OMA.S_mo_141086.differentIdeal M := by
    intro b hb
    unfold omega1AnnIdeal at hb
    rw [Submodule.mem_annihilator] at hb
    have : ∀ j : Fin n, ∃ v, M *ᵥ v = b • Pi.single j 1 := by
      intro j
      have := hb (Submodule.Quotient.mk (Pi.single j 1)) trivial
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
      exact this
    choose v hv using this
    have hX : M * (Matrix.of fun i j => v j i) = b • 1 := by
      ext i j
      have := congrFun (hv j) i
      simp only [mulVec, dotProduct, Pi.smul_apply, Pi.single_apply] at this
      simp only [mul_apply, of_apply, Matrix.smul_apply, one_apply]
      exact this
    refine key b (Matrix.of fun i j => v j i) ?_
    rw [mul_comm, ← det_mul, hX]
  have rad : ∀ I : Ideal B, OMA.S_mo_141086.differentIdeal M ≤ I → (∀ b ∈ I, b ^ n ∈ OMA.S_mo_141086.differentIdeal M) →
      I.radical = (OMA.S_mo_141086.differentIdeal M).radical := by
    intro I hle hp
    apply le_antisymm
    · rw [Ideal.radical_le_radical_iff]
      intro b hb
      exact ⟨n, hp b hb⟩
    · exact Ideal.radical_mono hle
  have r1 := rad _ h2 h3
  have r2 := rad _ h4 h5
  refine ⟨h1, h2, h3, h4, h5, r1, r2, ?_, ?_⟩
  · intro F _ π
    refine ⟨Ideal.comap_mono h2, ?_, ?_⟩
    · rw [← Ideal.comap_radical, ← Ideal.comap_radical, r1]
    · rw [← Ideal.comap_radical, ← Ideal.comap_radical, r2]
  · intro hn
    constructor
    · refine le_antisymm (fun b hb => ?_) h2
      have := h3 b hb
      subst hn; simpa only [pow_one] using this
    · refine le_antisymm (fun b hb => ?_) h4
      have := h5 b hb
      subst hn; simpa only [pow_one] using this

import OMAStatements.S_arxiv_1802_04840_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi

open OMA.S_arxiv_1802_04840_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04840_c2.main := by
  intro V _ _ H _ _ D G Q A B p m r s commute flip rev dp dm dr ds
  have transport {X : Type} [AddCommGroup X] [Module ℝ X]
      (P R : X → Prop) (a b : Nat) (U : X ≃ₗ[ℝ] X)
      (pa : topDim P a) (rb : topDim R b)
      (u : ∀ v, R (U v) ↔ P v) : a = b := by
    apply Nat.le_antisymm
    · obtain ⟨f,hf,pf⟩ := pa.1
      exact rb.2 a ⟨U.toLinearMap.comp f, U.injective.comp hf,
        fun x hx => (u _).mpr (pf x hx)⟩
    · obtain ⟨f,hf,pf⟩ := rb.1
      refine pa.2 b ⟨U.symm.toLinearMap.comp f, U.symm.injective.comp hf, ?_⟩
      intro x hx
      apply (u (U.symm (f x))).mp
      rw [U.apply_symm_apply]
      exact pf x hx
  have h := transport _ _ _ _ A dp dm (by
    intro v
    simp only [commute, flip, neg_inj, EmbeddingLike.apply_eq_iff_eq, map_eq_zero_iff A A.injective])
  have h' := transport _ _ _ _ B dr ds (by intro v; rw [rev]; exact neg_lt_zero)
  exact ⟨h,h',by omega⟩

import OMAStatements.S_mo_499664
import Mathlib

theorem OMA.S_mo_499664.cardAut_aux (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod p) K] : Nat.card (K ≃+* K) = Module.finrank (ZMod p) K := by
  let e : (K ≃ₐ[ZMod p] K) ≃ (K ≃+* K) :=
    { toFun := AlgEquiv.toRingEquiv
      invFun := fun f => AlgEquiv.ofRingEquiv (f := f) (fun x => by
        have := congrArg (fun g : ZMod p →+* K => g x)
          (Subsingleton.elim (f.toRingHom.comp (algebraMap (ZMod p) K)) (algebraMap _ _))
        simpa using this)
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  rw [← Nat.card_congr e, IsGalois.card_aut_eq_finrank]

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  intro p _ K L _ _ _ _ _ _
  have hK := OMA.S_mo_499664.cardAut_aux p K
  have hL := OMA.S_mo_499664.cardAut_aux p L
  refine ⟨?_, ?_⟩
  · rw [hK, FiniteField.pow_finrank_eq_card]
  · constructor
    · rintro ⟨e⟩
      have h := Nat.card_congr e.toEquiv
      rw [hK, hL] at h
      exact ⟨(FiniteField.algEquivOfCardEq p (by
        rw [← FiniteField.pow_finrank_eq_card p K, ← FiniteField.pow_finrank_eq_card p L, h])).toRingEquiv⟩
    · rintro ⟨e⟩
      exact ⟨{ toFun := fun σ => (e.symm.trans σ).trans e
               invFun := fun τ => (e.trans τ).trans e.symm
               left_inv := fun σ => by ext; simp
               right_inv := fun τ => by ext; simp
               map_mul' := fun σ τ => by ext; simp }⟩

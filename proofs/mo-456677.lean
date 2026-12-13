import OMAStatements.S_mo_456677
import Mathlib

-- Credit: @pankajarm

theorem OMA.fab_aux (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧ Nonempty (G ≃+ ∀ i : Fin n, ZMod (d i)) := by
  obtain ⟨ι, fι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => p (σ.symm j) ^ e (σ.symm j),
    fun j => pow_pos (hp _).pos _, ⟨?_⟩⟩
  exact φ.trans ((DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv.trans
    (RingEquiv.piCongrLeft' (fun i => ZMod (p i ^ e i)) σ).toAddEquiv)

theorem OMA.solution : type_of% @OMA.S_mo_456677.main :=
  fun G _ _ => OMA.fab_aux G

import OMAStatements.S_mo_154432

open OMA.S_mo_154432

namespace OMA.P_mo_154432

theorem proof : type_of% @OMA.S_mo_154432.main := by
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨SimpleGraph.Coloring.mk (fun p => Classical.choose (hA p)) ?_⟩
    rintro p q ⟨j, hp, hq, hne⟩ hcol
    have hp_spec := Classical.choose_spec (hA p) ⟨j, hp⟩
    have hq_spec := Classical.choose_spec (hA q) ⟨j, hq⟩
    rw [hcol] at hp_spec
    exact hne (hp_spec.symm.trans hq_spec)
  · rintro ⟨c⟩
    classical
    let A : Fin n → Fin k → Fin v := fun i j =>
      if h : ∃ p : Interaction k v t, c p = i ∧ j ∈ p.cols then
        let p := Classical.choose h
        p.symbol ⟨j, (Classical.choose_spec h).2⟩
      else
        ⟨0, hv⟩
    refine ⟨A, fun p => ⟨c p, fun ⟨j, hj⟩ => ?_⟩⟩
    have hex : ∃ q : Interaction k v t, c q = c p ∧ j ∈ q.cols := ⟨p, rfl, hj⟩
    dsimp only [A]
    rw [dif_pos hex]
    set q := Classical.choose hex
    have hq_col : c q = c p := (Classical.choose_spec hex).1
    have hq_mem : j ∈ q.cols := (Classical.choose_spec hex).2
    by_contra hne
    have hadj : (conflictGraph k v t).Adj q p := ⟨j, hq_mem, hj, hne⟩
    exact c.valid hadj hq_col

end OMA.P_mo_154432

theorem OMA.solution : type_of% @OMA.S_mo_154432.main :=
  OMA.P_mo_154432.proof

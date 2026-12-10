import OMAStatements.S_mo_208746
import Mathlib

theorem OMA.W292.zero_rep (E : Type) [Group E] :
    ¬ OMA.S_mo_208746.HasNontrivialRep E 0 := by
  rintro ⟨ρ, g, v, h⟩
  exact h (Subsingleton.elim _ _)

noncomputable def OMA.W292.signRep (G : Type) [Group G] :
    Representation ℂ (G × Equiv.Perm (Fin 3)) (Fin 1 → ℂ) :=
  ((algebraMap ℤ (Module.End ℂ (Fin 1 → ℂ))).toMonoidHom.comp (Units.coeHom ℤ)).comp
    (Equiv.Perm.sign.comp (MonoidHom.snd G (Equiv.Perm (Fin 3))))

theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d hd
  constructor
  · rintro ⟨E, _, _, π, -, -, k, hk, hrep⟩
    have : k ≠ 0 := by
      rintro rfl
      exact OMA.W292.zero_rep E hrep
    omega
  · intro _
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance, MonoidHom.fst _ _,
      Prod.fst_surjective, ?_, 1, by omega, ?_⟩
    · intro hle
      have hmem : ((1 : G), Equiv.swap (0 : Fin 3) 1) ∈ (MonoidHom.fst G (Equiv.Perm (Fin 3))).ker := by
        exact MonoidHom.mem_ker.mpr rfl
      have hc := Subgroup.mem_center_iff.mp (hle hmem) ((1 : G), Equiv.swap (1 : Fin 3) 2)
      have := congrArg Prod.snd hc
      simp at this
      revert this
      decide
    · refine ⟨OMA.W292.signRep G, ((1 : G), Equiv.swap (0 : Fin 3) 1), fun _ => 1, ?_⟩
      intro h
      have := congrFun h 0
      simp [OMA.W292.signRep] at this
      norm_num at this

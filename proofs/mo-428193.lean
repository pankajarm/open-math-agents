import OMAStatements.S_mo_428193
import Mathlib

namespace OMA.W256
open OMA.S_mo_428193

section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

noncomputable def Res (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : Submodule ℂ V := N.restrictScalars ℂ

theorem mem_Res (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) (x : V) : x ∈ Res ρ N ↔ x ∈ N :=
  Iff.rfl

theorem Res_inj {N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule} (h : Res ρ N = Res ρ N') :
    N = N' := Submodule.restrictScalars_injective ℂ _ _ h

theorem Res_inf (N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Res ρ (N ⊓ N') = Res ρ N ⊓ Res ρ N' := Submodule.restrictScalars_inf ℂ N N'

theorem Res_sup (N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Res ρ (N ⊔ N') = Res ρ N ⊔ Res ρ N' := Submodule.restrictScalars_sup ℂ N N'

theorem Res_iSup {ι : Sort*} (N : ι → Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Res ρ (⨆ i, N i) = ⨆ i, Res ρ (N i) := Submodule.restrictScalars_iSup ℂ N

theorem Res_bot : Res ρ (⊥ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) = ⊥ :=
  Submodule.restrictScalars_bot ℂ _ _

theorem Res_top : Res ρ (⊤ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) = ⊤ :=
  Submodule.restrictScalars_top ℂ _ _

theorem Res_inv (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : IsInvariant ρ (Res ρ N) :=
  fun g _ hw => (Subrepresentation.ofSubmodule' N).apply_mem_toSubmodule g hw

noncomputable def Lift (U : Submodule ℂ V) (hU : IsInvariant ρ U) : Submodule (MonoidAlgebra ℂ G) ρ.asModule :=
  Subrepresentation.asSubmodule (⟨U, fun g _ hw => hU g _ hw⟩ :
    Subrepresentation ρ)

theorem Res_Lift (U : Submodule ℂ V) (hU : IsInvariant ρ U) : Res ρ (Lift ρ U hU) = U := by
  ext x; exact Iff.rfl

theorem atom_iff (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    IsAtom N ↔ IsIrreducibleSub ρ (Res ρ N) := by
  constructor
  · intro hN
    refine ⟨Res_inv ρ N, ?_, ?_⟩
    · intro h
      exact hN.1 (Res_inj ρ (h.trans (Res_bot ρ).symm))
    · intro U hU hle
      have hle' : Lift ρ U hU ≤ N := fun x hx => hle hx
      rcases (hN.le_iff.1 hle') with h | h
      · left; rw [← Res_Lift ρ U hU, h, Res_bot]
      · right; rw [← Res_Lift ρ U hU, h]
  · rintro ⟨_, hne, hmin⟩
    refine ⟨fun h => hne (by rw [h, Res_bot]), fun N' hlt => ?_⟩
    rcases hmin (Res ρ N') (Res_inv ρ N') (fun x hx => hlt.le hx) with h | h
    · exact Res_inj ρ (h.trans (Res_bot ρ).symm)
    · exact absurd (Res_inj ρ h) hlt.ne

theorem def2_iff : Def2 ρ ↔ ComplementedLattice (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
  constructor
  · intro h
    refine ⟨fun N => ?_⟩
    obtain ⟨U', hU', hc⟩ := h (Res ρ N) (Res_inv ρ N)
    refine ⟨Lift ρ U' hU', ?_⟩
    refine ⟨disjoint_iff.2 (Res_inj ρ ?_), codisjoint_iff.2 (Res_inj ρ ?_)⟩
    · rw [Res_inf, Res_Lift, Res_bot]; exact hc.inf_eq_bot
    · rw [Res_sup, Res_Lift, Res_top]; exact hc.sup_eq_top
  · intro h U hU
    obtain ⟨N', hN'⟩ := h.exists_isCompl (Lift ρ U hU)
    refine ⟨Res ρ N', Res_inv ρ N', ?_⟩
    rw [← Res_Lift ρ U hU]
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [← Res_inf, hN'.inf_eq_bot, Res_bot]
    · rw [← Res_sup, hN'.sup_eq_top, Res_top]

theorem aux1 (h : Def1 ρ) : Def2 ρ := by
  rw [def2_iff, ← isSemisimpleModule_iff, ← sSup_simples_eq_top_iff_isSemisimpleModule]
  obtain ⟨ι, _, W, hW, hint⟩ := h
  have htop := hint.submodule_iSup_eq_top
  have hiS : (⨆ i, Lift ρ (W i) (hW i).1) = ⊤ := by
    apply Res_inj ρ
    rw [Res_iSup, Res_top]
    simp only [Res_Lift]
    exact htop
  apply top_le_iff.1
  rw [← hiS]
  apply iSup_le
  intro i
  apply le_sSup
  show IsSimpleModule _ _
  rw [isSimpleModule_iff_isAtom, atom_iff, Res_Lift]
  exact hW i

theorem aux2 (h : Def2 ρ) : Def1 ρ := by
  rw [def2_iff, ← isSemisimpleModule_iff] at h
  obtain ⟨s, hind, hsup, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top
    (MonoidAlgebra ℂ G) ρ.asModule
  classical
  refine ⟨s, inferInstance, fun i => Res ρ i.1, fun i => ?_, ?_⟩
  · rw [← atom_iff, ← isSimpleModule_iff_isAtom]
    exact hsimple i.1 i.2
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [sSupIndep_iff] at hind
      rw [iSupIndep_def] at hind ⊢
      intro i
      have := hind i
      rw [disjoint_iff] at this ⊢
      have e : (⨆ j, ⨆ (_ : j ≠ i), Res ρ j.1) = Res ρ (⨆ j, ⨆ (_ : j ≠ i), j.1) := by
        rw [Res_iSup]
        congr 1
        funext j
        rw [Res_iSup]
      rw [e, ← Res_inf, this, Res_bot]
    · rw [← Res_iSup, ← sSup_eq_iSup', hsup, Res_top]

end

theorem aux : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V), Def1 ρ ↔ Def2 ρ :=
  fun _ _ _ _ _ ρ => ⟨aux1 ρ, aux2 ρ⟩

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_428193.main := OMA.W256.aux

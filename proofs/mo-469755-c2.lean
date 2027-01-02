import OMAStatements.S_mo_469755_c2
import Mathlib

namespace MO469755
open Set Topology OMA.S_mo_469755_c2

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]

/-- a closed normal subgroup of a profinite group is cut out by open normal subgroups -/
lemma sep (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) {g : G} (hg : g ∉ N) :
    ∃ V : Subgroup G, V.Normal ∧ IsOpen (V : Set G) ∧ N ≤ V ∧ g ∉ V := by
  have hO : IsOpen {v : G | g * v⁻¹ ∉ N} := by
    have : Continuous fun v : G => g * v⁻¹ := by fun_prop
    exact hN.isOpen_compl.preimage this
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (by simpa using hg)
  refine ⟨N ⊔ V.toSubgroup, inferInstance, ?_, le_sup_left, ?_⟩
  · exact Subgroup.isOpen_mono le_sup_right V.isOpen'
  · intro h
    rw [Subgroup.mem_sup_of_normal_right] at h
    obtain ⟨n, hn, v, hv, rfl⟩ := h
    have := hV hv
    simp at this
    exact this hn

section reg
variable {Q : Type} [Group Q] [Finite Q]

/-- regular representation as matrices -/
lemma exists_reg (k : Type) [Field k] : ∃ (n : ℕ) (r : Q →* GL (Fin n) k), Function.Injective r := by
  let b := Module.finBasis k (MonoidAlgebra k Q)
  let m : Q →* Matrix (Fin (Module.finrank k (MonoidAlgebra k Q))) (Fin (Module.finrank k (MonoidAlgebra k Q))) k :=
    (Algebra.leftMulMatrix b : _ →* _).comp (MonoidAlgebra.of k Q)
  refine ⟨_, m.toHomUnits, ?_⟩
  intro x y hxy
  have h1 : m x = m y := congrArg Units.val hxy
  exact MonoidAlgebra.of_injective (Algebra.leftMulMatrix_injective b h1)

end reg

end MO469755

open OMA.S_mo_469755_c2 MO469755 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_469755_c2.main := by
  intro ℓ _ G H ι _ _ _ _ _ _ _ _ _ _ _ _ π I hc hs hI
  have hq : IsQuotientMap π := hc.isClosedMap.isQuotientMap hc hs
  constructor
  · intro hfin n ρ hρ hρI
    have hker : π.ker ≤ ρ.ker := by
      intro g hg
      by_contra hn
      have hcl : IsClosed (ρ.ker : Set G) := by
        have : (ρ.ker : Set G) = ρ ⁻¹' {1} := by ext x; simp [MonoidHom.mem_ker]
        rw [this]; exact isClosed_singleton.preimage hρ
      obtain ⟨V, hV, hVo, hNV, hgV⟩ := sep ρ.ker hcl hn
      obtain ⟨W, _, _, hW⟩ := hfin V hV hVo fun i g hg => hNV (hρI i g hg)
      apply hgV
      rw [← hW, Subgroup.mem_comap, MonoidHom.mem_ker.1 hg]
      exact W.one_mem
    let σ := π.liftOfSurjective hs ⟨ρ, hker⟩
    have hσ : σ.comp π = ρ := MonoidHom.liftOfRightInverse_comp _ _ _ ⟨ρ, hker⟩
    refine ⟨σ, ⟨?_, hσ⟩, ?_⟩
    · rw [hq.continuous_iff]
      have : (σ ∘ π : G → _) = ρ := by ext1 x; exact DFunLike.congr_fun hσ x
      rw [this]; exact hρ
    · rintro τ ⟨_, hτ⟩
      ext1 x
      obtain ⟨g, rfl⟩ := hs x
      exact (DFunLike.congr_fun hτ g).trans (DFunLike.congr_fun hσ g).symm
  · intro hlis V hV hVo hIV
    have : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology hVo
    have : Finite (G ⧸ V) := finite_of_compact_of_discrete
    obtain ⟨n, r, hr⟩ := exists_reg (Q := G ⧸ V) (PadicAlgCl ℓ)
    obtain ⟨σ, ⟨_, hσ⟩, _⟩ := hlis n (r.comp (QuotientGroup.mk' V))
      ((continuous_of_discreteTopology (f := r)).comp QuotientGroup.continuous_mk)
      (fun i g hg => by
        have : (QuotientGroup.mk' V) g = 1 := (QuotientGroup.eq_one_iff g).2 (hIV i hg)
        rw [MonoidHom.comp_apply, this, map_one])
    have hker : π.ker ≤ V := by
      intro g hg
      have h1 := DFunLike.congr_fun hσ g
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one, MonoidHom.comp_apply] at h1
      have h2 : (QuotientGroup.mk' V) g = 1 := hr (h1.symm.trans (map_one r).symm)
      exact (QuotientGroup.eq_one_iff g).1 h2
    have hcm : (V.map π).comap π = V := by
      rw [Subgroup.comap_map_eq, sup_eq_left.2 hker]
    refine ⟨V.map π, hV.map π hs, ?_, hcm⟩
    rw [← hq.isOpen_preimage]
    have : (π ⁻¹' (V.map π : Set H)) = (V : Set G) := by
      rw [← Subgroup.coe_comap, hcm]
    rw [this]; exact hVo

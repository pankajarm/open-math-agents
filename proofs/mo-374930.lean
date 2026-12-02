import OMAStatements.S_mo_374930
import Mathlib

namespace OMA.W268

noncomputable def regRep (k G : Type*) [Field k] [Group G] : Representation k G (G →₀ k) where
  toFun g := Finsupp.lmapDomain k k (fun h => g * h)
  map_one' := by
    ext a b
    simp [Finsupp.lmapDomain_apply]
  map_mul' x y := by
    ext a b
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, mul_assoc]

theorem regRep_apply {k G : Type*} [Field k] [Group G] (g : G) (v : G →₀ k) :
    regRep k G g v = Finsupp.mapDomain (fun h => g * h) v := rfl

noncomputable def aug (k G : Type*) [Field k] [Group G] :
    (regRep k G).IntertwiningMap (Representation.trivial k G k) :=
  { Finsupp.linearCombination k (fun _ : G => (1 : k)) with
    isIntertwining' := fun g => by
      ext a
      simp [regRep_apply, Finsupp.linearCombination_single] }

theorem aug_apply {k G : Type*} [Field k] [Group G] (v : G →₀ k) :
    aug k G v = Finsupp.linearCombination k (fun _ : G => (1 : k)) v := rfl

theorem aug_surj {k G : Type*} [Field k] [Group G] [Nonempty G] :
    Function.Surjective (aug k G) := by
  intro r
  obtain ⟨g⟩ := ‹Nonempty G›
  refine ⟨Finsupp.single g r, ?_⟩
  rw [aug_apply, Finsupp.linearCombination_single]
  simp

end OMA.W268

theorem OMA.solution : type_of% @OMA.S_mo_374930.main := by
  intro k G _ _ _ _ _ hbasis
  constructor
  · intro H
    obtain ⟨K, hKc, hKo, -⟩ := hbasis Set.univ Filter.univ_mem
    have hw : OMA.S_mo_374930.IsSmoothVector (Representation.trivial k G k) (1 : k) :=
      ⟨K, hKc, hKo, fun g _ => by simp⟩
    obtain ⟨v, ⟨L, -, hLo, hL⟩, hv⟩ :=
      H (G →₀ k) k (OMA.W268.regRep k G) (Representation.trivial k G k)
        (OMA.W268.aug k G) OMA.W268.aug_surj 1 hw
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [OMA.W268.aug_apply] at hv
      simp at hv
    obtain ⟨h, hh⟩ := Finsupp.ne_iff.mp hv0
    have hsub : (L : Set G) ⊆ (fun x => x * h⁻¹) '' (v.support : Set G) := by
      intro g hg
      refine ⟨g * h, ?_, by simp⟩
      have e := hL g hg
      rw [OMA.W268.regRep_apply] at e
      have e2 := congrArg (fun u => u (g * h)) e
      rw [Finsupp.mapDomain_apply (mul_right_injective g)] at e2
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      rw [← e2]
      simpa using hh
    have hfin : (L : Set G).Finite := (v.support.finite_toSet.image _).subset hsub
    apply discreteTopology_of_isOpen_singleton_one
    have hcl : IsClosed ((L : Set G) \ {1}) := (hfin.subset Set.sdiff_subset).isClosed
    have : ({1} : Set G) = (L : Set G) ∩ ((L : Set G) \ {1})ᶜ := by
      ext x
      constructor
      · rintro rfl
        exact ⟨L.one_mem, fun h => h.2 rfl⟩
      · rintro ⟨h1, h2⟩
        by_contra hx
        exact h2 ⟨h1, hx⟩
    rw [this]
    exact hLo.inter hcl.isOpen_compl
  · intro hD V W _ _ _ _ ρ σ f hf w _
    obtain ⟨v, rfl⟩ := hf w
    refine ⟨v, ⟨⊥, ?_, isOpen_discrete _, ?_⟩, rfl⟩
    · simp
    · intro g hg
      rw [Subgroup.mem_bot] at hg
      subst hg
      simp

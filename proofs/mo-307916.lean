import OMAStatements.S_mo_307916
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_307916.nd_aux {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] (S : Set X) (hS : DiscreteTopology S) (f : Y → X)
    (hf : Continuous f)
    (hnc : ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ y₁ ∈ U, ∃ y₂ ∈ U, f y₁ ≠ f y₂) :
    IsNowhereDense (f ⁻¹' S) := by
  unfold IsNowhereDense
  by_contra hne
  set U := interior (closure (f ⁻¹' S)) with hUdef
  have hUo : IsOpen U := isOpen_interior
  have hUc : U ⊆ closure (f ⁻¹' S) := interior_subset
  obtain ⟨y0, hy0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hcl := hUc hy0
  rw [mem_closure_iff] at hcl
  obtain ⟨y, hyU, hyA⟩ := hcl U hUo hy0
  have hdS : f y ∈ S := hyA
  have hsing : IsOpen ({⟨f y, hdS⟩} : Set S) := isOpen_discrete _
  rw [isOpen_induced_iff] at hsing
  obtain ⟨V, hVo, hV⟩ := hsing
  have hVd : f y ∈ V := by
    have : (⟨f y, hdS⟩ : S) ∈ Subtype.val ⁻¹' V := by rw [hV]; rfl
    exact this
  have hVS : ∀ w ∈ V, w ∈ S → w = f y := by
    intro w hw hwS
    have : (⟨w, hwS⟩ : S) ∈ Subtype.val ⁻¹' V := hw
    rw [hV] at this
    exact congrArg Subtype.val this
  set W := U ∩ f ⁻¹' V with hWdef
  have hWo : IsOpen W := hUo.inter (hVo.preimage hf)
  have hWne : W.Nonempty := ⟨y, hyU, hVd⟩
  have hconst : ∀ z ∈ W, f z = f y := by
    intro z hz
    by_contra hzd
    have hO : IsOpen (W ∩ f ⁻¹' ({f y}ᶜ)) := hWo.inter (isOpen_compl_singleton.preimage hf)
    have hzc := hUc hz.1
    rw [mem_closure_iff] at hzc
    obtain ⟨w, ⟨⟨_, hwV⟩, hwne⟩, hwA⟩ := hzc _ hO ⟨hz, hzd⟩
    exact hwne (hVS (f w) hwV hwA)
  obtain ⟨y₁, h1, y₂, h2, hne2⟩ := hnc W hWo hWne
  exact hne2 ((hconst y₁ h1).trans (hconst y₂ h2).symm)

theorem OMA.S_mo_307916.aux {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] (D : ℕ → Set X) (hD : ∀ n, DiscreteTopology (D n)) (f : Y → X)
    (hf : Continuous f)
    (hnc : ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ y₁ ∈ U, ∃ y₂ ∈ U, f y₁ ≠ f y₂) :
    IsMeagre (f ⁻¹' (⋃ n, D n)) := by
  rw [Set.preimage_iUnion]
  exact isMeagre_iUnion fun n => (OMA.S_mo_307916.nd_aux (D n) (hD n) f hf hnc).isMeagre

theorem OMA.solution : type_of% @OMA.S_mo_307916.main := by
  intro X Y _ _ _ D hD f hf hnc
  exact OMA.S_mo_307916.aux D hD f hf hnc

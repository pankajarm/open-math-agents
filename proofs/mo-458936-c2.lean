import OMAStatements.S_mo_458936_c2
import Mathlib

namespace RCF458936
open OMA.S_mo_458936_c2

/-- finitely many open subgroups of given index in a topologically finitely generated group -/
lemma finite_index_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : TopFG G) (m : ℕ) (hm : m ≠ 0) :
    {H : Subgroup G | IsOpen (H : Set G) ∧ H.index = m}.Finite := by
  classical
  obtain ⟨S, hS, hd⟩ := hG
  have := hS.to_subtype
  have he : ∀ H : {H : Subgroup G | IsOpen (H : Set G) ∧ H.index = m},
      Nonempty ((G ⧸ H.1) ≃ Fin m) := by
    rintro ⟨H, h1, h2⟩
    have h3 : Nat.card (G ⧸ H) = m := h2
    exact ⟨(Nat.equivFinOfCardPos (by rw [h3]; exact hm)).trans (finCongr h3)⟩
  let e := fun H => (he H).some
  let act : ∀ H : {H : Subgroup G | IsOpen (H : Set G) ∧ H.index = m}, G →* Equiv.Perm (Fin m) :=
    fun H => (e H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H.1))
  have hact : ∀ H g i, act H g i = e H (g • (e H).symm i) := fun H g i => rfl
  have hstab : ∀ H g, g ∈ H.1 ↔ act H g (e H ((1 : G) : G ⧸ H.1)) = e H ((1 : G) : G ⧸ H.1) := by
    intro H g
    rw [hact, Equiv.symm_apply_apply, (e H).apply_eq_iff_eq]
    change g ∈ H.1 ↔ ((g * 1 : G) : G ⧸ H.1) = _
    rw [mul_one, eq_comm, QuotientGroup.eq]
    simp
  have hcont : ∀ H i, Continuous fun g : G => act H g i := by
    intro H i
    have : DiscreteTopology (G ⧸ H.1) := QuotientGroup.discreteTopology H.2.1
    exact (continuous_of_discreteTopology (f := e H)).comp
      (continuous_id.smul continuous_const)
  let Φ : {H : Subgroup G | IsOpen (H : Set G) ∧ H.index = m} →
      (S → Equiv.Perm (Fin m)) × Fin m := fun H =>
    (fun s => act H s, e H ((1 : G) : G ⧸ H.1))
  refine Set.finite_coe_iff.mp ?_
  refine Finite.of_injective Φ ?_
  intro H H' h
  have h1 : ∀ s : S, act H s = act H' s := fun s => congrFun (congrArg Prod.fst h) s
  have h2 : e H ((1 : G) : G ⧸ H.1) = e H' ((1 : G) : G ⧸ H'.1) := congrArg Prod.snd h
  have h3 : Subgroup.closure S ≤ (act H).eqLocus (act H') :=
    (Subgroup.closure_le _).2 fun s hs => h1 ⟨s, hs⟩
  have h4 : IsClosed {g : G | ∀ i, act H g i = act H' g i} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (hcont H i) (hcont H' i)
  have h5 : ∀ g, act H g = act H' g := by
    intro g
    have : closure (Subgroup.closure S : Set G) ⊆ {g : G | ∀ i, act H g i = act H' g i} :=
      closure_minimal (fun x hx i => by rw [show act H x = act H' x from h3 hx]) h4
    exact Equiv.ext (this (by rw [hd]; trivial))
  apply Subtype.ext
  ext g
  rw [hstab, hstab, h5, h2]

variable {K Ks : Type} [Field K] [Field Ks] [Algebra K Ks]

lemma finite_deg [IsGalois K Ks] (h : TopFG (Ks ≃ₐ[K] Ks)) (n : ℕ) :
    Finite {L : IntermediateField K Ks // FiniteDimensional K L ∧ Module.finrank K L ≤ n} := by
  have h1 : (⋃ m ∈ Finset.Icc 1 n, {H : Subgroup (Ks ≃ₐ[K] Ks) |
      IsOpen (H : Set (Ks ≃ₐ[K] Ks)) ∧ H.index = m}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun m hm =>
      finite_index_eq h m (by have := Finset.mem_Icc.1 hm; omega)
  have := h1.to_subtype
  refine Finite.of_injective (β := ↥(⋃ m ∈ Finset.Icc 1 n, {H : Subgroup (Ks ≃ₐ[K] Ks) |
      IsOpen (H : Set (Ks ≃ₐ[K] Ks)) ∧ H.index = m})) (fun L => ⟨L.1.fixingSubgroup, ?_⟩) ?_
  · have := L.2.1
    simp only [Set.mem_iUnion]
    exact ⟨Module.finrank K L.1, Finset.mem_Icc.2 ⟨Module.finrank_pos, L.2.2⟩,
      L.1.fixingSubgroup_isOpen, (IntermediateField.finrank_eq_fixingSubgroup_index (E' := Ks) _).symm⟩
  · intro L L' hL
    have h2 : L.1.fixingSubgroup = L'.1.fixingSubgroup := congrArg Subtype.val hL
    apply Subtype.ext
    rw [← InfiniteGalois.fixedField_fixingSubgroup L.1, h2,
      InfiniteGalois.fixedField_fixingSubgroup]

lemma le_stage (L : IntermediateField K Ks) (h : FiniteDimensional K L) (n : ℕ)
    (hn : Module.finrank K L ≤ n) : L ≤ stage K Ks n :=
  le_iSup (fun L : {L : IntermediateField K Ks //
    FiniteDimensional K L ∧ Module.finrank K L ≤ n} => L.1) ⟨L, h, hn⟩

lemma fix_eq [IsGalois K Ks] (n : ℕ) : (stage K Ks n).fixingSubgroup =
    sInf {H : Subgroup (Ks ≃ₐ[K] Ks) | IsOpen (H : Set (Ks ≃ₐ[K] Ks)) ∧ H.index ≤ n} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro H ⟨h1, h2⟩
    have hc : IsClosed (H : Set (Ks ≃ₐ[K] Ks)) := Subgroup.isClosed_of_isOpen H h1
    have h3 : (IntermediateField.fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
    have h4 : FiniteDimensional K (IntermediateField.fixedField H) := by
      rw [← InfiniteGalois.isOpen_iff_finite, h3]; exact h1
    have h5 := le_stage (IntermediateField.fixedField H) h4 n (by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index, h3]; exact h2)
    calc _ ≤ (IntermediateField.fixedField H).fixingSubgroup :=
          IntermediateField.fixingSubgroup_antitone h5
      _ = H := h3
  · rw [← IntermediateField.le_iff_le]
    refine iSup_le ?_
    rintro ⟨L, h1, h2⟩
    rw [IntermediateField.le_iff_le]
    exact sInf_le ⟨L.fixingSubgroup_isOpen, by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact h2⟩

lemma stage_map (n : ℕ) (σ : Ks ≃ₐ[K] Ks) :
    (stage K Ks n).map (σ : Ks →ₐ[K] Ks) ≤ stage K Ks n := by
  unfold stage
  rw [IntermediateField.map_iSup]
  refine iSup_le ?_
  rintro ⟨L, h1, h2⟩
  let i := IntermediateField.equivMap L (σ : Ks →ₐ[K] Ks)
  exact le_stage _ (LinearEquiv.finiteDimensional i.toLinearEquiv) n
    (by rw [← i.toLinearEquiv.finrank_eq]; exact h2)

theorem all (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    (h : TopFG (Ks ≃ₐ[K] Ks)) :
    (∀ n, FiniteDimensional K (stage K Ks n) ∧ IsGalois K (stage K Ks n)) ∧
    Monotone (stage K Ks) ∧
    (∀ L : IntermediateField K Ks, FiniteDimensional K L → L ≤ stage K Ks (Module.finrank K L)) ∧
    (∀ x : Ks, ∃ n, x ∈ stage K Ks n) ∧
    (∀ n, (stage K Ks n).fixingSubgroup =
        sInf {H : Subgroup (Ks ≃ₐ[K] Ks) | IsOpen (H : Set (Ks ≃ₐ[K] Ks)) ∧ H.index ≤ n} ∧
      IsOpen ((stage K Ks n).fixingSubgroup : Set (Ks ≃ₐ[K] Ks)) ∧
      (stage K Ks n).fixingSubgroup.Normal ∧
      ∀ φ : (Ks ≃ₐ[K] Ks) ≃ₜ* (Ks ≃ₐ[K] Ks),
        (stage K Ks n).fixingSubgroup.map φ.toMulEquiv.toMonoidHom =
          (stage K Ks n).fixingSubgroup) := by
  have hg : IsGalois K Ks := inferInstance
  have hfin : ∀ n, FiniteDimensional K (stage K Ks n) := by
    intro n
    have := finite_deg h n
    have h2 : ∀ L : {L : IntermediateField K Ks //
      FiniteDimensional K L ∧ Module.finrank K L ≤ n}, FiniteDimensional K L.1 := fun L => L.2.1
    exact IntermediateField.finiteDimensional_iSup_of_finite
  have hnorm : ∀ n, Normal K (stage K Ks n) := fun n =>
    IntermediateField.normal_iff_forall_map_le'.2 (stage_map n)
  refine ⟨fun n => ⟨hfin n, ?_⟩, ?_, fun L hL => le_stage L hL _ le_rfl, ?_, ?_⟩
  · have := hnorm n
    exact ⟨⟩
  · intro a b hab
    refine iSup_le ?_
    rintro ⟨L, h1, h2⟩
    exact le_stage L h1 b (h2.trans hab)
  · intro x
    have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    exact ⟨_, le_stage _ (IntermediateField.adjoin.finiteDimensional hx) _ le_rfl
      (IntermediateField.mem_adjoin_simple_self K x)⟩
  · intro n
    have := hfin n
    have := hnorm n
    refine ⟨fix_eq n, (stage K Ks n).fixingSubgroup_isOpen,
      (InfiniteGalois.normal_iff_isGalois _).2 ⟨⟩, ?_⟩
    have key : ∀ φ : (Ks ≃ₐ[K] Ks) ≃ₜ* (Ks ≃ₐ[K] Ks), ∀ g ∈ (stage K Ks n).fixingSubgroup,
        φ g ∈ (stage K Ks n).fixingSubgroup := by
      intro φ g hg
      rw [fix_eq, Subgroup.mem_sInf] at hg ⊢
      rintro H ⟨h1, h2⟩
      have := hg (H.comap φ.toMulEquiv.toMonoidHom) ⟨h1.preimage φ.continuous, by
        rw [Subgroup.index_comap_of_surjective _ φ.surjective]; exact h2⟩
      exact this
    intro φ
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact key φ g hg
    · intro g hg
      exact ⟨φ.symm g, key φ.symm g hg, φ.apply_symm_apply g⟩

end RCF458936

theorem OMA.solution : type_of% @OMA.S_mo_458936_c2.main := RCF458936.all

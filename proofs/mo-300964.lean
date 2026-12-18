import OMAStatements.S_mo_300964

open OMA.S_mo_300964 Set

private lemma isMenger_of_isCompact {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hS : IsCompact S) : IsMenger S := by
  intro U hU
  obtain ⟨F0, hF0_sub, hF0_fin, hF0_cov⟩ := hS.elim_finite_subcover_image (hU 0).1 (hU 0).2
  refine ⟨fun n => if n = 0 then hF0_fin.toFinset else ∅, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · subst hn; simpa using hF0_sub
    · simp [hn]
  · intro y hy
    obtain ⟨V, hV0, hyV⟩ := mem_iUnion₂.mp (hF0_cov hy)
    exact mem_iUnion.mpr ⟨0, mem_iUnion₂.mpr ⟨V, by simpa using hV0, hyV⟩⟩

private lemma isMenger_of_isSigmaCompact {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hS : OMA.S_mo_300964.IsSigmaCompact S) : IsMenger S := by
  obtain ⟨K, hK, rfl⟩ := hS
  intro U hU
  have hcov : ∀ n : ℕ, ∃ F : Finset (Set Y), (F : Set (Set Y)) ⊆ U n ∧ K n ⊆ ⋃ V ∈ F, V := by
    intro n
    have hKn_sub : K n ⊆ ⋃ V ∈ U n, V := subset_trans (subset_iUnion K n) (hU n).2
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := (hK n).elim_finite_subcover_image (hU n).1 hKn_sub
    exact ⟨hF_fin.toFinset, by simpa using hF_sub, by simpa using hF_cov⟩
  choose F hF_sub hF_cov using hcov
  refine ⟨F, hF_sub, ?_⟩
  intro y hy
  obtain ⟨n, hyn⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨n, hF_cov n hyn⟩

private lemma isMenger_of_isRothberger {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hS : IsRothberger S) : IsMenger S := by
  intro U hU
  obtain ⟨V, hV_mem, hV_cov⟩ := hS U hU
  refine ⟨fun n => {V n}, ?_, ?_⟩
  · intro n W hW
    simp only [Finset.coe_singleton, mem_singleton_iff] at hW
    rw [hW]
    exact hV_mem n
  · intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.mp (hV_cov hy)
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨V n, Finset.mem_singleton_self _, hyn⟩⟩

private lemma isLindelof_of_isMenger {Y : Type 0} [TopologicalSpace Y] {S : Set Y}
    (hS : IsMenger S) : IsLindelof S := by
  rw [isLindelof_iff_countable_subcover]
  intro ι U hU_open hU_cov
  let 𝒰 : Set (Set Y) := range U
  have h𝒰 : (∀ V ∈ 𝒰, IsOpen V) ∧ S ⊆ ⋃ V ∈ 𝒰, V := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hU_open i
    · intro y hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp (hU_cov hy)
      exact mem_iUnion₂.mpr ⟨U i, ⟨i, rfl⟩, hyi⟩
  obtain ⟨F, hF_sub, hF_cov⟩ := hS (fun _ => 𝒰) (fun _ => h𝒰)
  let J' : Set ι := ⋃ n : ℕ, range (fun x : F n => Classical.choose (hF_sub n x.2))
  refine ⟨J', ?_, ?_⟩
  · exact countable_iUnion fun n => countable_range _
  · intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.mp (hF_cov hy)
    obtain ⟨V, hVF, hyV⟩ := mem_iUnion₂.mp hyn
    let i := Classical.choose (hF_sub n hVF)
    have hi_eq : U i = V := Classical.choose_spec (hF_sub n hVF)
    refine mem_iUnion₂.mpr ⟨i, ?_, hi_eq.symm ▸ hyV⟩
    exact mem_iUnion.mpr ⟨n, ⟨⟨V, hVF⟩, rfl⟩⟩

private lemma isLindelof_of_secondCountable {Y : Type 0} [TopologicalSpace Y]
    [SecondCountableTopology Y] (S : Set Y) : IsLindelof S := by
  rw [isLindelof_iff_countable_subcover]
  intro ι U hU_open hU_cov
  let B := TopologicalSpace.countableBasis Y
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis Y
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis Y
  let B' : Set (Set Y) := { W ∈ B | ∃ i : ι, W ⊆ U i }
  have hB'_count : B'.Countable := hB_count.mono (fun _ h => h.1)
  have : Countable B' := hB'_count.to_subtype
  let pick : B' → ι := fun W => Classical.choose W.2.2
  refine ⟨range pick, countable_range pick, ?_⟩
  intro y hy
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hU_cov hy)
  obtain ⟨W, hWB, hyW, hW_sub⟩ := hB_basis.isOpen_iff.mp (hU_open i) y hyi
  have hWB' : W ∈ B' := ⟨hWB, i, hW_sub⟩
  let j := pick ⟨W, hWB'⟩
  have hj_sub : W ⊆ U j := Classical.choose_spec hWB'.2
  exact mem_iUnion₂.mpr ⟨j, ⟨⟨W, hWB'⟩, rfl⟩, hj_sub hyW⟩

theorem OMA.solution : type_of% @OMA.S_mo_300964.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y _ S
    exact ⟨isMenger_of_isCompact, isMenger_of_isSigmaCompact,
           isMenger_of_isRothberger, isLindelof_of_isMenger⟩
  · intro X Y _ _ f S hf
    refine ⟨?_, ?_, ?_, fun hS => hS.image hf⟩
    · rintro ⟨K, hK, rfl⟩
      exact ⟨fun n => f '' K n, fun n => (hK n).image hf, image_iUnion⟩
    · intro hS U hU
      let U' : ℕ → Set (Set X) := fun n => (fun V => f ⁻¹' V) '' U n
      have hU' : ∀ n, (∀ W ∈ U' n, IsOpen W) ∧ S ⊆ ⋃ W ∈ U' n, W := by
        intro n
        refine ⟨?_, ?_⟩
        · rintro _ ⟨V, hV, rfl⟩; exact (hU n).1 V hV |>.preimage hf
        · intro x hx
          obtain ⟨V, hV, hfx⟩ := mem_iUnion₂.mp ((hU n).2 ⟨x, hx, rfl⟩)
          exact mem_iUnion₂.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfx⟩
      obtain ⟨W, hW_mem, hW_cov⟩ := hS U' hU'
      choose V hV_mem hV_eq using hW_mem
      refine ⟨V, hV_mem, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hW_cov hx)
      rw [← hV_eq n] at hxn
      exact mem_iUnion.mpr ⟨n, hxn⟩
    · intro hS U hU
      let U' : ℕ → Set (Set X) := fun n => (fun V => f ⁻¹' V) '' U n
      have hU' : ∀ n, (∀ W ∈ U' n, IsOpen W) ∧ S ⊆ ⋃ W ∈ U' n, W := by
        intro n
        refine ⟨?_, ?_⟩
        · rintro _ ⟨V, hV, rfl⟩; exact (hU n).1 V hV |>.preimage hf
        · intro x hx
          obtain ⟨V, hV, hfx⟩ := mem_iUnion₂.mp ((hU n).2 ⟨x, hx, rfl⟩)
          exact mem_iUnion₂.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfx⟩
      obtain ⟨F', hF'_sub, hF'_cov⟩ := hS U' hU'
      let F : ℕ → Finset (Set Y) := fun n =>
        (F' n).attach.image (fun x => Classical.choose (hF'_sub n x.2))
      refine ⟨F, ?_, ?_⟩
      · intro n V hV
        simp only [F, Finset.coe_image, mem_image, Finset.mem_coe] at hV
        obtain ⟨x, _, rfl⟩ := hV
        exact (Classical.choose_spec (hF'_sub n x.2)).1
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, hxn⟩ := mem_iUnion.mp (hF'_cov hx)
        obtain ⟨W, hWF, hxW⟩ := mem_iUnion₂.mp hxn
        let V := Classical.choose (hF'_sub n hWF)
        have hV_spec := Classical.choose_spec (hF'_sub n hWF)
        refine mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨V, ?_, ?_⟩⟩
        · simp only [F, Finset.mem_image]
          exact ⟨⟨W, hWF⟩, Finset.mem_attach _ _, rfl⟩
        · have hV_eq : f ⁻¹' V = W := hV_spec.2
          rw [← hV_eq] at hxW
          exact hxW
  · intro Y _ _ S
    exact isLindelof_of_secondCountable S
  · intro T _ Y _ _ S ι V cond hccc hV_open hdense
    let B := TopologicalSpace.countableBasis Y
    have hB_count : B.Countable := TopologicalSpace.countable_countableBasis Y
    have hB_basis : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis Y
    -- For each W ∈ B, let D_W = { p : T | ∃ i, p ≤ cond i ∧ W ⊆ V i }
    let D : Set Y → Set T := fun W => { p : T | ∃ i : ι, p ≤ cond i ∧ W ⊆ V i }
    have hmax : ∀ W : Set Y, ∃ A : Set T,
        A ⊆ D W ∧ IsForcingAntichain A ∧
        ∀ p ∈ D W, ∃ a ∈ A, ∃ r : T, r ≤ p ∧ r ≤ a := by
      intro W
      let 𝒜 : Set (Set T) := { A | A ⊆ D W ∧ IsForcingAntichain A }
      have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ A ∈ c, A ⊆ ub := by
        intro c hc_sub hc_chain
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
        · rintro p ⟨A, hAc, hpA⟩; exact (hc_sub hAc).1 hpA
        · rintro p ⟨A, hAc, hpA⟩ q ⟨A', hA'c, hqA'⟩ hpq
          rcases hc_chain.total hAc hA'c with hle | hle
          · exact (hc_sub hA'c).2 p (hle hpA) q hqA' hpq
          · exact (hc_sub hAc).2 p hpA q (hle hqA') hpq
      obtain ⟨A, hA_mem, hA_max⟩ := zorn_subset 𝒜 hchain
      refine ⟨A, hA_mem.1, hA_mem.2, ?_⟩
      intro p hpD
      by_contra hno
      push Not at hno
      have hA'_mem : insert p A ∈ 𝒜 := by
        refine ⟨insert_subset hpD hA_mem.1, ?_⟩
        intro x hx y hy hxy
        rcases mem_insert_iff.mp hx with rfl | hxA <;>
        rcases mem_insert_iff.mp hy with rfl | hyA
        · exact absurd rfl hxy
        · rintro ⟨r, hrp, hry⟩; exact hno y hyA r hrp hry
        · rintro ⟨r, hrx, hrp⟩; exact hno x hxA r hrp hrx
        · exact hA_mem.2 x hxA y hyA hxy
      have hp_mem : p ∈ A := hA_max hA'_mem (subset_insert p A) (mem_insert p A)
      exact hno p hp_mem p le_rfl le_rfl
    choose A hA_sub hA_anti hA_max using hmax
    -- For each W ∈ B and a ∈ A W, pick an index i ∈ ι with a ≤ cond i ∧ W ⊆ V i
    let J : Set ι := ⋃ W ∈ B, (fun a : A W => Classical.choose (hA_sub W a.2)) '' univ
    refine ⟨J, ?_, ?_⟩
    · refine hB_count.biUnion fun W _ => ?_
      have hA_count : (A W).Countable := hccc (A W) (hA_anti W)
      have : Countable (A W) := hA_count.to_subtype
      exact (countable_univ).image _
    · intro y hy q
      obtain ⟨p, hpq, i, hp_cond, hyVi⟩ := hdense y hy q
      obtain ⟨W, hWB, hyW, hW_sub⟩ := hB_basis.isOpen_iff.mp (hV_open i) y hyVi
      have hpD : p ∈ D W := ⟨i, hp_cond, hW_sub⟩
      obtain ⟨a, haA, r, hrp, hra⟩ := hA_max W p hpD
      let j := Classical.choose (hA_sub W haA)
      have hj_spec := Classical.choose_spec (hA_sub W haA)
      refine ⟨r, le_trans hrp hpq, j, ?_, le_trans hra hj_spec.1, hj_spec.2 hyW⟩
      exact mem_iUnion₂.mpr ⟨W, hWB, ⟨⟨a, haA⟩, mem_univ _, rfl⟩⟩

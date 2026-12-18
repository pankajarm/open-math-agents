import OMAStatements.S_mo_270673

open Set TopologicalSpace CategoryTheory

namespace OMA.P_mo_270673

open OMA.S_mo_270673

universe u

/-- Principal ultrafilter at a point `x : X`. -/
def principalPoint {X : Type u} (B : BooleanSubalgebra (Set X)) (x : X) : Spectrum B where
  toFun S := x ∈ (S : Set X)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := propext ⟨fun _ => trivial, fun _ => mem_univ x⟩
  map_bot' := propext ⟨fun h => h.elim, fun h => h.elim⟩

lemma basic_subset_iff {X : Type u} {B : BooleanSubalgebra (Set X)} (U V : B) :
    basic U ⊆ basic V ↔ U ≤ V := by
  constructor
  · intro h x hx
    exact @h (principalPoint B x) hx
  · intro h p hp
    exact OrderHomClass.mono p h hp

/-- Construct an ultrafilter on `B` from a `Ultrafilter X` by pulling back along `Subtype.val`. -/
def ofUltrafilter {X : Type u} (B : BooleanSubalgebra (Set X)) (F : Ultrafilter X) : Spectrum B where
  toFun S := (S : Set X) ∈ F
  map_sup' S T := propext (Ultrafilter.union_mem_iff)
  map_inf' S T := propext (Filter.inter_mem_iff)
  map_top' := propext ⟨fun _ => trivial, fun _ => Filter.univ_mem⟩
  map_bot' := propext ⟨fun h => F.empty_notMem h, fun h => h.elim⟩

lemma basic_inter {X : Type u} {B : BooleanSubalgebra (Set X)} (U V : B) :
    basic U ∩ basic V = basic (U ⊓ V) := by
  ext p
  simp only [basic, mem_inter_iff, mem_setOf_eq, map_inf, inf_Prop_eq]

lemma basic_top {X : Type u} (B : BooleanSubalgebra (Set X)) :
    basic (⊤ : B) = univ := by
  ext p
  simp only [basic, mem_setOf_eq, mem_univ, iff_true, map_top]
  trivial

lemma isTopologicalBasis_basic {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X)) :
    IsTopologicalBasis (range (fun U : DefOpen B => basic U.val)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, rfl⟩
    exact GenerateOpen.basic _ ⟨U, rfl⟩
  · intro p W hpW hW
    induction hW with
    | basic s hs =>
      rcases hs with ⟨U, rfl⟩
      exact ⟨basic U.val, ⟨U, rfl⟩, hpW, Subset.rfl⟩
    | univ =>
      refine ⟨basic (⊤ : B), ⟨⟨⊤, isOpen_univ⟩, rfl⟩, ?_, subset_univ _⟩
      rw [basic_top]; trivial
    | inter s t _ _ ihs iht =>
      rcases ihs hpW.1 with ⟨_, ⟨U, rfl⟩, hpU, hUs⟩
      rcases iht hpW.2 with ⟨_, ⟨V, rfl⟩, hpV, hVt⟩
      refine ⟨basic (U.val ⊓ V.val), ⟨⟨U.val ⊓ V.val, U.2.inter V.2⟩, rfl⟩, ?_, ?_⟩
      · rw [← basic_inter]; exact ⟨hpU, hpV⟩
      · rw [← basic_inter]; exact inter_subset_inter hUs hVt
    | sUnion S _ ih =>
      rcases hpW with ⟨s, hsS, hps⟩
      rcases ih s hsS hps with ⟨_, ⟨U, rfl⟩, hpU, hUs⟩
      exact ⟨basic U.val, ⟨U, rfl⟩, hpU, hUs.trans (subset_sUnion_of_mem hsS)⟩

lemma tilde_full {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X)) :
    (tilde B).Full where
  map_surjective {U V} f := by
    have hle : U ≤ V := (basic_subset_iff U.val V.val).mp f.le
    exact ⟨homOfLE hle, Subsingleton.elim _ _⟩

lemma tilde_faithful {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X)) :
    (tilde B).Faithful where
  map_injective _ := Subsingleton.elim _ _

lemma tilde_isCoverDense {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X)) :
    (tilde B).IsCoverDense (spectralSite B) := by
  constructor
  intro W
  rw [spectralSite, Opens.mem_grothendieckTopology]
  intro p hpW
  rcases (isTopologicalBasis_basic B).isOpen_iff.mp W.2 p hpW with ⟨_, ⟨U, rfl⟩, hpU, hUW⟩
  refine ⟨(tilde B).obj U, homOfLE hUW, ?_, hpU⟩
  exact ⟨U, 𝟙 _, homOfLE hUW, by simp⟩

lemma tilde_isDenseSubsite {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X)) :
    (tilde B).IsDenseSubsite (basisSite B) (spectralSite B) := by
  have : (tilde B).IsCoverDense (spectralSite B) := tilde_isCoverDense B
  have : (tilde B).Full := tilde_full B
  have : (tilde B).Faithful := tilde_faithful B
  unfold basisSite
  infer_instance

lemma basisSite_iff_finiteCover {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X))
    (U : DefOpen B) (S : Sieve U) :
    S ∈ basisSite B U ↔ FiniteCover U S := by
  have : (tilde B).IsDenseSubsite (basisSite B) (spectralSite B) := tilde_isDenseSubsite B
  rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff (J := basisSite B) (K := spectralSite B) (G := tilde B)]
  rw [spectralSite, Opens.mem_grothendieckTopology]
  constructor
  · intro hcov
    by_contra hnot
    -- No finite subfamily of S covers U, so {U \ V | V ∈ S} generates a proper filter on X
    let family : Set (Set X) :=
      { (U.val : Set X) } ∪ { s | ∃ (V : DefOpen B) (f : V ⟶ U), S f ∧ s = (U.val : Set X) \ (V.val : Set X) }
    have hfip : ∀ t : Finset (Set X), (↑t : Set (Set X)) ⊆ family → (⋂ s ∈ t, s).Nonempty := by
      intro t ht
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      -- Extract the finite subfamily of S appearing in t
      have hex : ∀ s ∈ t, s = (U.val : Set X) ∨
          ∃ i : Σ V : DefOpen B, {f : V ⟶ U // S f}, s = (U.val : Set X) \ (i.1.val : Set X) := by
        intro s hs
        rcases ht hs with hU | ⟨V, f, hf, rfl⟩
        · exact Or.inl hU
        · exact Or.inr ⟨⟨V, ⟨f, hf⟩⟩, rfl⟩
      classical
      let t' : Finset (Σ V : DefOpen B, {f : V ⟶ U // S f}) :=
        t.attach.biUnion fun s =>
          if h : ∃ i : Σ V : DefOpen B, {f : V ⟶ U // S f}, s.1 = (U.val : Set X) \ (i.1.val : Set X)
          then {Classical.choose h} else ∅
      apply hnot
      refine ⟨t', fun x hxU => ?_⟩
      by_contra hxcov
      push_neg at hxcov
      have hxinter : x ∈ ⋂ s ∈ t, s := by
        rw [mem_iInter₂]
        intro s hs
        rcases hex s hs with rfl | ⟨i, rfl⟩
        · exact hxU
        · have hhex : ∃ j : Σ V : DefOpen B, {f : V ⟶ U // S f},
              (U.val : Set X) \ (i.1.val : Set X) = (U.val : Set X) \ (j.1.val : Set X) := ⟨i, rfl⟩
          let j := Classical.choose hhex
          have hj_eq : (U.val : Set X) \ (i.1.val : Set X) = (U.val : Set X) \ (j.1.val : Set X) :=
            Classical.choose_spec hhex
          have hj_mem : j ∈ t' := by
            simp only [t', Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨(U.val : Set X) \ (i.1.val : Set X), hs, by rw [dif_pos hhex]; exact Finset.mem_singleton_self _⟩
          rw [hj_eq]
          exact ⟨hxU, hxcov j hj_mem⟩
      rw [hempty] at hxinter
      exact hxinter
    have hneBot : (Filter.generate family).NeBot := by
      rw [Filter.generate_neBot_iff]
      intro t ht hfin
      simpa using hfip hfin.toFinset (by simpa using ht)
    let F : Ultrafilter X := Ultrafilter.of (Filter.generate family)
    let p : Spectrum B := ofUltrafilter B F
    have hpU : p ∈ ((tilde B).obj U : Set (Spectrum B)) := by
      change (U.val : Set X) ∈ F
      exact Ultrafilter.of_le _ (Filter.mem_generate_of_mem (Or.inl rfl))
    rcases hcov p hpU with ⟨W, f, hf_push, hpW⟩
    rcases hf_push with ⟨V, g, h, hSg, hcomp⟩
    have hpV : p ∈ ((tilde B).obj V : Set (Spectrum B)) := by
      have hle : W ≤ (tilde B).obj V := h.le
      exact hle hpW
    have hVmem : (V.val : Set X) ∈ F := hpV
    have hdiff_mem : (U.val : Set X) \ (V.val : Set X) ∈ F :=
      Ultrafilter.of_le _ (Filter.mem_generate_of_mem (Or.inr ⟨V, g, hSg, rfl⟩))
    have hempty_mem : (∅ : Set X) ∈ F := by
      have : (V.val : Set X) ∩ ((U.val : Set X) \ (V.val : Set X)) = ∅ := by
        ext x; simp
      rw [← this]
      exact Filter.inter_mem hVmem hdiff_mem
    exact F.empty_notMem hempty_mem
  · rintro ⟨t, ht⟩ p hpU
    -- U = ⨆ i ∈ t, i.1 in B, so p U implies ∃ i ∈ t, p i.1
    have hsup : U.val = t.sup (fun i => i.1.val) := by
      apply le_antisymm
      · intro x hx
        rcases ht x hx with ⟨i, hi, hxi⟩
        have hle : i.1.val ≤ t.sup (fun j => j.1.val) := Finset.le_sup (f := fun j => j.1.val) hi
        exact hle hxi
      · exact Finset.sup_le fun i _ => i.2.1.le
    have hp_sup : p (t.sup fun i => i.1.val) := hsup ▸ hpU
    have hex : ∃ i ∈ t, p i.1.val := by
      clear ht hsup
      induction t using Finset.cons_induction with
      | empty =>
        simp only [Finset.sup_empty, map_bot] at hp_sup
        exact hp_sup.elim
      | cons a s ha ih =>
        rw [Finset.sup_cons, map_sup] at hp_sup
        rcases hp_sup with hpa | hps
        · exact ⟨a, Finset.mem_cons_self a s, hpa⟩
        · rcases ih hps with ⟨i, hi, hpi⟩
          exact ⟨i, Finset.mem_cons_of_mem hi, hpi⟩
    rcases hex with ⟨⟨V, ⟨f, hSf⟩⟩, _, hpV⟩
    exact ⟨(tilde B).obj V, (tilde B).map f, ⟨V, f, 𝟙 _, hSf, by simp⟩, hpV⟩

end OMA.P_mo_270673

theorem OMA.solution : type_of% @OMA.S_mo_270673.main := by
  intro L N _ _ _ _ _ _ _ _ _ m X _
  let B := OMA.S_mo_270673.definableSubsets L X
  refine ⟨OMA.P_mo_270673.basisSite_iff_finiteCover B, ?_⟩
  have := OMA.P_mo_270673.tilde_isDenseSubsite B
  refine ⟨Functor.IsDenseSubsite.sheafEquiv (G := OMA.S_mo_270673.tilde B)
    (OMA.S_mo_270673.basisSite B) (OMA.S_mo_270673.spectralSite B) AddCommGrpCat.{_}, rfl⟩

import OMAStatements.S_mo_395726_c2
import Mathlib

namespace P395726
open OMA.S_mo_395726_c2 Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff

section PV
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Second countable components of preimages of basic open sets. -/
def pieces (g : X → Y) (B : Set (Set Y)) : Set (Set X) :=
  {V | SecondCountableTopology V ∧ ∃ U ∈ B, ∃ x ∈ g ⁻¹' U, V = connectedComponentIn (g ⁻¹' U) x}

def reach (P : Set (Set X)) (V₀ : Set X) : ℕ → Set (Set X)
  | 0 => {V₀}
  | n + 1 => ⋃ V ∈ reach P V₀ n, {V' ∈ P | (V ∩ V').Nonempty}

lemma cover [T2Space X] [LocallyCompactSpace X] [T2Space Y] {g : X → Y} (hg : Continuous g)
    {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (hs : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W)
    (hd : ∀ x, ∀ᶠ y in 𝓝[≠] x, g y ≠ g x) (x : X) : ∃ V ∈ pieces g B, x ∈ V := by
  obtain ⟨W, hW, hxW, hWs⟩ := hs x
  have h1 := hd x
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h1
  obtain ⟨N, hN, hNo, hxN⟩ := h1
  obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset (hW.inter hNo) ⟨hxW, hxN⟩
  have hF : IsCompact (K \ interior K) := hK.diff isOpen_interior
  have hgF : IsClosed (g '' (K \ interior K)) := (hF.image hg).isClosed
  have hx : g x ∈ (g '' (K \ interior K))ᶜ := by
    rintro ⟨y, ⟨hyK, hyi⟩, hy⟩
    refine hN y (hKW hyK).2 ?_ hy
    rintro rfl
    exact hyi hxK
  obtain ⟨U, hU, hxU, hUs⟩ := hB.exists_subset_of_mem_open hx hgF.isOpen_compl
  have hmem : x ∈ connectedComponentIn (g ⁻¹' U) x := mem_connectedComponentIn hxU
  have hsub : connectedComponentIn (g ⁻¹' U) x ⊆ interior K := by
    refine IsPreconnected.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) ?_ ⟨x, hmem, hxK⟩
      isPreconnected_connectedComponentIn
    intro y hy
    have hyU : g y ∈ U := connectedComponentIn_subset (g ⁻¹' U) x hy
    by_cases hyK : y ∈ K
    · by_cases hyi : y ∈ interior K
      · exact Or.inl hyi
      · exact absurd ⟨y, ⟨hyK, hyi⟩, rfl⟩ (hUs hyU)
    · exact Or.inr hyK
  have hsW : connectedComponentIn (g ⁻¹' U) x ⊆ W := fun y hy => (hKW (interior_subset (hsub hy))).1
  exact ⟨_, ⟨(IsEmbedding.inclusion hsW).secondCountableTopology, U, hU, x, hxU, rfl⟩, hmem⟩

lemma piece_open [LocallyConnectedSpace X] {g : X → Y} (hg : Continuous g)
    {B : Set (Set Y)} (hB : IsTopologicalBasis B) {V : Set X} (hV : V ∈ pieces g B) : IsOpen V := by
  obtain ⟨_, U, hU, x, _, rfl⟩ := hV
  exact ((hB.isOpen hU).preimage hg).connectedComponentIn

lemma few [LocallyConnectedSpace X] {g : X → Y} (hg : Continuous g)
    {B : Set (Set Y)} (hB : IsTopologicalBasis B) (hc : B.Countable) {V : Set X}
    (hV : V ∈ pieces g B) : {V' ∈ pieces g B | (V ∩ V').Nonempty}.Countable := by
  have hsc : SecondCountableTopology V := hV.1
  have hsub : {V' ∈ pieces g B | (V ∩ V').Nonempty} ⊆
      ⋃ U ∈ B, {V' | (∃ x ∈ g ⁻¹' U, V' = connectedComponentIn (g ⁻¹' U) x) ∧ (V ∩ V').Nonempty} := by
    rintro V' ⟨⟨_, U, hU, h⟩, h2⟩
    exact mem_biUnion hU ⟨h, h2⟩
  refine (hc.biUnion fun U hU => ?_).mono hsub
  refine PairwiseDisjoint.countable_of_isOpen (α := V) (s := fun V' => Subtype.val ⁻¹' V') ?_ ?_ ?_
  · rintro V₁ ⟨⟨x, hx, rfl⟩, _⟩ V₂ ⟨⟨y, hy, rfl⟩, _⟩ hne
    refine Disjoint.preimage _ ?_
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
  · rintro _ ⟨⟨x, hx, rfl⟩, _⟩
    exact (((hB.isOpen hU).preimage hg).connectedComponentIn).preimage continuous_subtype_val
  · rintro V' ⟨_, z, hz, hz'⟩
    exact ⟨⟨z, hz⟩, hz'⟩

theorem pv [T2Space X] [ConnectedSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [T2Space Y] [SecondCountableTopology Y]
    (g : X → Y) (hs : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W)
    (hg : Continuous g) (hd : ∀ x, ∀ᶠ y in 𝓝[≠] x, g y ≠ g x) : SecondCountableTopology X := by
  have hB := isBasis_countableBasis Y
  have hc := countable_countableBasis Y
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨V₀, hV₀, hx₀⟩ := cover hg hB hs hd x₀
  set P := pieces g (countableBasis Y) with hP
  have hRP : ∀ n, reach P V₀ n ⊆ P := by
    intro n
    cases n with
    | zero => exact singleton_subset_iff.2 hV₀
    | succ n => exact iUnion₂_subset fun V _ V' h => h.1
  have hRc : ∀ n, (reach P V₀ n).Countable := by
    intro n
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact ih.biUnion fun V hV => few hg hB hc (hRP n hV)
  let T : Set (Set X) := ⋃ n, reach P V₀ n
  have hTc : T.Countable := countable_iUnion hRc
  have hTP : T ⊆ P := iUnion_subset hRP
  have hTo : IsOpen (⋃₀ T) := isOpen_sUnion fun V hV => piece_open hg hB (hTP hV)
  have hTcl : IsClosed (⋃₀ T) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨V, hV, hxV⟩ := cover hg hB hs hd x
    refine mem_of_superset ((piece_open hg hB hV).mem_nhds hxV) ?_
    rintro y hy ⟨V', hV', hy'⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hV'
    exact hx ⟨V, mem_iUnion.2 ⟨n + 1, mem_biUnion hn ⟨hV, y, hy', hy⟩⟩, hxV⟩
  have huniv : ⋃₀ T = univ :=
    IsClopen.eq_univ ⟨hTcl, hTo⟩ ⟨x₀, V₀, mem_iUnion.2 ⟨0, rfl⟩, hx₀⟩
  have : Countable T := hTc.to_subtype
  have : ∀ V : T, SecondCountableTopology (V : Set X) := fun V => (hTP V.2).1
  exact secondCountableTopology_of_countable_cover (fun V : T => piece_open hg hB (hTP V.2))
    (by rw [← sUnion_eq_iUnion]; exact huniv)
end PV

lemma invPt_inj : Function.Injective invPt := by
  intro a b h
  unfold invPt at h
  split_ifs at h with ha hb hb
  · rw [ha, hb]
  · exact absurd h (OnePoint.infty_ne_coe _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact inv_injective (OnePoint.coe_injective h)

lemma plane {i : ℂ → OnePoint ℂ} (hi : Function.Injective i) {G : ℂ → OnePoint ℂ} {h : ℂ → ℂ} {z₀ : ℂ}
    (hh : AnalyticAt ℂ h z₀) (hG : ∀ᶠ z in 𝓝 z₀, G z = i (h z)) (c : OnePoint ℂ) :
    (∀ᶠ z in 𝓝 z₀, G z = c) ∨ ∀ᶠ z in 𝓝[≠] z₀, G z ≠ c := by
  by_cases hc : ∃ w, i w = c
  · obtain ⟨w, rfl⟩ := hc
    rcases hh.eventually_eq_or_eventually_ne (analyticAt_const (v := w)) with h1 | h1
    · left
      filter_upwards [hG, h1] with z h2 h3
      rw [h2, h3]
    · right
      filter_upwards [hG.filter_mono nhdsWithin_le_nhds, h1] with z h2 h3
      rw [h2]
      exact fun h => h3 (hi h)
  · right
    filter_upwards [hG.filter_mono nhdsWithin_le_nhds] with z h2 h3
    exact hc ⟨_, h2.symm.trans h3⟩

section Mero
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {g : X → OnePoint ℂ}

lemma local_alt (hg : IsMeromorphicMap g) (x : X) (c : OnePoint ℂ) :
    (∀ᶠ y in 𝓝 x, g y = c) ∨ ∀ᶠ y in 𝓝[≠] x, g y ≠ c := by
  obtain ⟨h, hh, hG⟩ := hg.2 x
  have key : (∀ᶠ z in 𝓝 (chartAt ℂ x x), g ((chartAt ℂ x).symm z) = c) ∨
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ x x), g ((chartAt ℂ x).symm z) ≠ c := by
    rcases hG with hG | hG
    · exact plane OnePoint.coe_injective hh hG c
    · exact plane invPt_inj hh hG c
  have hxs := mem_chart_source ℂ x
  have ht : Tendsto (chartAt ℂ x) (𝓝 x) (𝓝 (chartAt ℂ x x)) := (chartAt ℂ x).continuousAt hxs
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (chartAt ℂ x).source := (chartAt ℂ x).open_source.mem_nhds hxs
  rcases key with h1 | h1
  · left
    filter_upwards [ht.eventually h1, hsrc] with y h2 h3
    rwa [(chartAt ℂ x).left_inv h3] at h2
  · right
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [ht.eventually h1, hsrc] with y h2 h3 h4
    have := h2 fun h => h4 ((chartAt ℂ x).injOn h3 hxs h)
    rwa [(chartAt ℂ x).left_inv h3] at this

lemma discrete [ConnectedSpace X] (hg : IsMeromorphicMap g) (hn : ∃ a b, g a ≠ g b) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, g y ≠ g x := by
  refine (local_alt hg x (g x)).resolve_left fun hx => ?_
  have hA : IsClopen {z | ∀ᶠ y in 𝓝 z, g y = g x} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      have h1 := (local_alt hg z (g x)).resolve_left hz
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with y hy hy'
      by_cases hyz : y = z
      · subst hyz; exact hz hy'
      · exact hy hyz hy'.self_of_nhds
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      exact eventually_eventually_nhds.2 hz
  have hu := hA.eq_univ ⟨x, hx⟩
  have hc : ∀ z, g z = g x := fun z => (hu.symm.subset (mem_univ z) : ∀ᶠ y in 𝓝 z, g y = g x).self_of_nhds
  obtain ⟨a, b, hab⟩ := hn
  exact hab ((hc a).trans (hc b).symm)
end Mero

lemma sphere_sc : SecondCountableTopology (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
    (by simp [Complex.finrank_real_complex])).isEmbedding.secondCountableTopology

end P395726

theorem OMA.solution : type_of% @OMA.S_mo_395726_c2.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ _ _ g hg hn
    have := P395726.sphere_sc
    have := ChartedSpace.locallyCompactSpace ℂ X
    have := ChartedSpace.locallyConnectedSpace ℂ X
    exact P395726.pv g (fun x => ⟨_, (chartAt ℂ x).open_source, mem_chart_source ℂ x,
      (chartAt ℂ x).secondCountableTopology_source⟩) hg.1 (P395726.discrete hg hn)
  · intro X Y _ _ _ _ _ _ _ _ g hs hg hd
    exact P395726.pv g hs hg hd

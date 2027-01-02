import OMAStatements.S_mo_364611_c2
import Mathlib

open Topology Filter Set

namespace MO364611

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed sets of the quotient are detected on the images of a compact exhaustion. -/
lemma isClosed_of_inter {q : X → Y} (hq : IsQuotientMap q) (K : CompactExhaustion X)
    {F : Set Y} (hF : ∀ n, IsClosed (F ∩ q '' K n)) : IsClosed F := by
  rw [← hq.isClosed_preimage, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hn⟩ := K.exists_mem_nhds x
  have h1 : (q ⁻¹' (F ∩ q '' K n))ᶜ ∈ 𝓝 x :=
    ((hF n).preimage hq.continuous).isOpen_compl.mem_nhds (fun h => hx h.1)
  filter_upwards [hn, h1] with z hz hz' hzF
  exact hz' ⟨hzF, mem_image_of_mem q hz⟩

/-- Every compact subset of the quotient lies in the image of one member of the exhaustion. -/
lemma compact_subset {q : X → Y} [T1Space Y] (hq : IsQuotientMap q) (K : CompactExhaustion X)
    {S : Set Y} (hS : IsCompact S) : ∃ p, S ⊆ q '' K p := by
  by_contra hcon
  have hx : ∀ p, ∃ x, x ∈ S ∧ x ∉ q '' K p := fun p => not_subset.mp (fun h => hcon ⟨p, h⟩)
  choose x hxS hxC using hx
  have hmono : ∀ {m p : ℕ}, m ≤ p → q '' K m ⊆ q '' K p := fun h => image_mono (K.subset h)
  have hcl : ∀ n, IsClosed (x '' Ici n) := by
    intro n
    apply isClosed_of_inter hq K
    intro m
    apply Set.Finite.isClosed
    apply ((Set.finite_lt_nat m).image x).subset
    rintro _ ⟨⟨p, -, rfl⟩, hpm⟩
    refine ⟨p, ?_, rfl⟩
    by_contra hlt
    exact hxC p (hmono (not_lt.mp hlt) hpm)
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => x '' Ici n)
    (fun n => image_mono (Ici_subset_Ici.mpr n.le_succ))
    (fun n => ⟨x n, n, mem_Ici.mpr le_rfl, rfl⟩)
    (hS.of_isClosed_subset (hcl 0) (by rintro _ ⟨p, -, rfl⟩; exact hxS p)) hcl
  obtain ⟨z, hz⟩ := hne
  obtain ⟨x0, rfl⟩ := hq.surjective z
  obtain ⟨m, hm⟩ := K.exists_mem x0
  obtain ⟨p, hp, hpz⟩ := mem_iInter.mp hz m
  apply hxC p
  rw [hpz]
  exact hmono hp (mem_image_of_mem q hm)

/-- If `A k` avoids the image of `K k` for every `k`, the closure of the union of the `A k` is the
union of the closures. This is where the Fréchet–Urysohn property is used. -/
lemma closure_iUnion_subset {q : X → Y} [T2Space Y] [FrechetUrysohnSpace Y]
    (hq : IsQuotientMap q) (K : CompactExhaustion X) {A : ℕ → Set Y}
    (hA : ∀ k, A k ⊆ (q '' K k)ᶜ) : closure (⋃ k, A k) ⊆ ⋃ k, closure (A k) := by
  intro y hy
  obtain ⟨a, ha, hay⟩ := mem_closure_iff_seq_limit.mp hy
  obtain ⟨p, hp⟩ := compact_subset hq K hay.isCompact_insert_range
  have h1 : ∀ i, a i ∈ ⋃ k ∈ {k | k < p}, A k := by
    intro i
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ha i)
    refine mem_biUnion (x := k) ?_ hk
    by_contra hlt
    exact hA k hk (image_mono (K.subset (not_lt.mp hlt))
      (hp (mem_insert_of_mem _ (mem_range_self i))))
  have h2 : y ∈ closure (⋃ k ∈ {k | k < p}, A k) :=
    mem_closure_of_tendsto hay (Eventually.of_forall h1)
  rw [(Set.finite_lt_nat p).closure_biUnion] at h2
  obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp h2
  exact mem_iUnion.mpr ⟨k, hk⟩

/-- Every nonempty open set of the quotient meets the interior of the image of some `K n`. -/
lemma exists_interior {q : X → Y} [T2Space Y] [FrechetUrysohnSpace Y] (hq : IsQuotientMap q)
    (K : CompactExhaustion X) {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n, (U ∩ interior (q '' K n)).Nonempty := by
  by_contra hcon
  have hdense : ∀ n, U ⊆ closure (U ∩ (q '' K n)ᶜ) := by
    intro n z hz
    rw [mem_closure_iff_nhds]
    intro t ht
    by_contra hemp
    apply hcon
    refine ⟨n, z, hz, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (inter_mem ht (hU.mem_nhds hz)) ?_)⟩
    intro w hw
    by_contra hwC
    exact hemp ⟨w, hw.1, hw.2, hwC⟩
  obtain ⟨y, hyU⟩ := hne
  obtain ⟨x0, rfl⟩ := hq.surjective y
  obtain ⟨n0, hn0⟩ := K.exists_mem x0
  have hyC : q x0 ∈ q '' K n0 := mem_image_of_mem q hn0
  obtain ⟨b, hb, hby⟩ := mem_closure_iff_seq_limit.mp (hdense n0 hyU)
  have hsep : ∀ k, ∃ u v : Set Y, IsOpen u ∧ IsOpen v ∧ b k ∈ u ∧ q x0 ∈ v ∧ Disjoint u v := by
    intro k
    exact t2_separation (fun h => (hb k).2 (h ▸ hyC))
  choose u v hu hv hbu hyv huv using hsep
  let A : ℕ → Set Y := fun k => u k ∩ (U ∩ (q '' K k)ᶜ)
  have hbA : ∀ k, b k ∈ closure (A k) := fun k =>
    (hu k).inter_closure ⟨hbu k, hdense k (hb k).1⟩
  have hyA : ∀ k, q x0 ∉ closure (A k) := by
    intro k hk
    obtain ⟨w, hwv, hwA⟩ := mem_closure_iff.mp hk (v k) (hv k) (hyv k)
    exact Set.disjoint_left.mp (huv k) hwA.1 hwv
  have h3 : q x0 ∈ closure (⋃ k, A k) := by
    have h4 : q x0 ∈ closure (range b) :=
      mem_closure_of_tendsto hby (Eventually.of_forall mem_range_self)
    have h5 : range b ⊆ closure (⋃ k, A k) := by
      rintro _ ⟨k, rfl⟩
      exact closure_mono (subset_iUnion A k) (hbA k)
    exact closure_minimal h5 isClosed_closure h4
  obtain ⟨k, hk⟩ := mem_iUnion.mp
    (closure_iUnion_subset hq K (A := A) (fun k w hw => hw.2.2) h3)
  exact hyA k hk

/-- A point in the interior of the image of some `K n` has a countable neighbourhood base. -/
lemma countablyGenerated_of_mem_interior {q : X → Y} [SecondCountableTopology X] [T2Space Y]
    (hq : IsQuotientMap q) (K : CompactExhaustion X) {n : ℕ} {y : Y}
    (hy : y ∈ interior (q '' K n)) : (𝓝 y).IsCountablyGenerated := by
  have hbc : (TopologicalSpace.countableBasis X).Countable :=
    TopologicalSpace.countable_countableBasis X
  have hbb : TopologicalSpace.IsTopologicalBasis (TopologicalSpace.countableBasis X) :=
    TopologicalSpace.isBasis_countableBasis X
  let G : Set (Set X) → Set Y := fun s => q '' (K n \ ⋃ u ∈ s, u)
  have hGc : ∀ s, s ⊆ TopologicalSpace.countableBasis X → IsClosed (G s) := by
    intro s hs
    have ho : IsOpen (⋃ u ∈ s, u) := isOpen_biUnion (fun u hu => hbb.isOpen (hs hu))
    exact (((K.isCompact n).diff ho).image hq.continuous).isClosed
  have hbasis : (𝓝 y).HasBasis
      (fun s : Set (Set X) => (s.Finite ∧ s ⊆ TopologicalSpace.countableBasis X) ∧ y ∉ G s)
      (fun s => interior (q '' K n) \ G s) := by
    refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
    · obtain ⟨V, hVt, hVo, hyV⟩ := mem_nhds_iff.mp ht
      have hP : IsCompact (K n ∩ q ⁻¹' {y}) :=
        (K.isCompact n).inter_right (isClosed_singleton.preimage hq.continuous)
      obtain ⟨s, hs, hsf, hPs⟩ := hP.elim_finite_subcover_image
        (b := {u | u ∈ TopologicalSpace.countableBasis X ∧ u ⊆ q ⁻¹' V}) (c := id)
        (fun u hu => hbb.isOpen hu.1) (by
          rintro x ⟨hxK, hxy⟩
          have hxy' : q x = y := hxy
          have hxV : x ∈ q ⁻¹' V := by
            show q x ∈ V
            rw [hxy']
            exact hyV
          obtain ⟨w, hw, hxw, hwV⟩ :=
            hbb.exists_subset_of_mem_open hxV (hVo.preimage hq.continuous)
          exact mem_biUnion (x := w) ⟨hw, hwV⟩ hxw)
      refine ⟨s, ⟨⟨hsf, fun u hu => (hs hu).1⟩, ?_⟩, ?_⟩
      · rintro ⟨x, ⟨hxK, hxs⟩, hxy⟩
        exact hxs (hPs ⟨hxK, hxy⟩)
      · rintro z ⟨hzW, hzG⟩
        obtain ⟨x, hxK, rfl⟩ := interior_subset hzW
        apply hVt
        by_contra hxV
        apply hzG
        refine ⟨x, ⟨hxK, fun hxs => ?_⟩, rfl⟩
        obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxs
        exact hxV ((hs hw).2 hxw)
    · rintro ⟨s, ⟨⟨hsf, hsb⟩, hys⟩, hst⟩
      exact mem_of_superset ((isOpen_interior.sdiff (hGc s hsb)).mem_nhds ⟨hy, hys⟩) hst
  exact HasCountableBasis.isCountablyGenerated
    ⟨hbasis, (Set.countable_ofPred_finite_subset hbc).mono (fun s hs => hs.1)⟩

/-- The points of first countability are dense in the quotient. -/
theorem dense_firstCountable [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space Y]
    [FrechetUrysohnSpace Y] {q : X → Y} (hq : IsQuotientMap q) :
    Dense {y : Y | (𝓝 y).IsCountablyGenerated} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨n, y, hyU, hyI⟩ := exists_interior hq (default : CompactExhaustion X) hU hne
  exact ⟨y, hyU, countablyGenerated_of_mem_interior hq _ hyI⟩

end MO364611

theorem OMA.solution : type_of% @OMA.S_mo_364611_c2.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ _ q hq
    exact MO364611.dense_firstCountable hq
  · rintro ⟨X, Y, tX, tY, q, hne, h2, hlc, ht2, hq, hfu, h35, hall⟩
    obtain ⟨y, hy⟩ := (MO364611.dense_firstCountable hq).nonempty
    exact hall y hy

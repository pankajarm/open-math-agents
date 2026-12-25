import OMAStatements.S_mo_375615
import Mathlib

namespace OMA_H_S
open OMA.S_mo_375615
variable {A : Type} [CommRing A] {G : Type} [Group G] [MulSemiringAction G A]

lemma mem_act (g : G) (x : PrimeSpectrum A) (a : A) : a ∈ (act G g x).asIdeal ↔ g • a ∈ x.asIdeal := Iff.rfl

lemma max_orb [Finite G] (p : PrimeSpectrum A) (g h : G) (le : (act G h p).asIdeal ≤ (act G g p).asIdeal) :
    act G g p = act G h p := by
  have step : ∀ b ∈ p.asIdeal, (g * h⁻¹) • b ∈ p.asIdeal := by
    intro b hb
    have : h⁻¹ • b ∈ (act G h p).asIdeal := by rw [mem_act, smul_inv_smul]; exact hb
    have := le this
    rwa [mem_act, smul_smul] at this
  have pw : ∀ n : ℕ, ∀ b ∈ p.asIdeal, (g * h⁻¹)^n • b ∈ p.asIdeal := by
    intro n
    induction n with
    | zero => intro b hb; simpa using hb
    | succ n ih =>
      intro b hb
      rw [pow_succ', mul_smul]
      exact step _ (ih b hb)
  have inv : ∀ b, (g * h⁻¹) • b ∈ p.asIdeal → b ∈ p.asIdeal := by
    intro b hb
    have := pw (orderOf (g * h⁻¹) - 1) _ hb
    rwa [smul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one, one_smul] at this
  refine PrimeSpectrum.ext (le_antisymm (fun a ha => ?_) le)
  rw [mem_act] at ha ⊢
  apply inv
  rwa [smul_smul, inv_mul_cancel_right]

lemma avoid [Finite G] (p : PrimeSpectrum A) (I : Ideal A) (h : (I : Set A) ⊆ ⋃ g : G, ((act G g p).asIdeal : Set A)) :
    ∃ g : G, I ≤ (act G g p).asIdeal := by
  have := Fintype.ofFinite G
  have := (Ideal.subset_union_prime (s := Finset.univ) (f := fun g : G => (act G g p).asIdeal) 1 1
    (fun i _ _ _ => (act G i p).isPrime) (I := I)).1 (by simpa using h)
  simpa using this

lemma prod_inv [Fintype G] (a : A) (k : G) : k • (∏ g : G, g • a) = ∏ g : G, g • a := by
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (Equiv.mulLeft k) _ _ (fun g => by simp [mul_smul])

lemma disj_iff [Finite G] (p q : PrimeSpectrum A) :
    Disjoint (away G p : Set A) (q.asIdeal : Set A) ↔ ∃ g : G, q.asIdeal ≤ (act G g p).asIdeal := by
  have := Fintype.ofFinite G
  constructor
  · intro hd
    apply avoid
    intro a ha
    have hN : (∏ g : G, g • a) ∈ q.asIdeal := by
      refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (1:G))) ?_
      rwa [one_smul]
    have : (∏ g : G, g • a) ∈ p.asIdeal := by
      by_contra hc
      exact Set.disjoint_left.1 hd ⟨fun k => prod_inv a k, hc⟩ hN
    obtain ⟨g, _, hg⟩ := p.isPrime.prod_mem_iff.1 this
    exact Set.mem_iUnion.2 ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    rw [Set.disjoint_left]
    intro s hs hq
    have := hg hq
    rw [mem_act, hs.1 g] at this
    exact hs.2 this

end OMA_H_S

open OMA.S_mo_375615 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_375615.main := by
  intro A _ G _ _ _ p
  classical
  have := Fintype.ofFinite G
  have emb : Topology.IsEmbedding (toSpec G p) :=
    PrimeSpectrum.localization_comap_isEmbedding (Loc G p) (away G p)
  have rng : Set.range (toSpec G p) = {q | ∃ g : G, q.asIdeal ≤ (act G g p).asIdeal} := by
    unfold toSpec
    rw [PrimeSpectrum.localization_comap_range (Loc G p) (away G p)]
    ext q
    exact disj_iff p q
  have basic : ∀ f ∈ away G p, InvOpen G (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ∧
      p ∈ PrimeSpectrum.basicOpen f := by
    intro f hf
    refine ⟨⟨(PrimeSpectrum.basicOpen f).isOpen, fun g x hx => ?_⟩, hf.2⟩
    change f ∉ (act G g x).asIdeal
    rw [mem_act, hf.1 g]
    exact hx
  have sub : ∀ U : Set (PrimeSpectrum A), InvOpen G U → p ∈ U → Set.range (toSpec G p) ⊆ U := by
    intro U hU hp q hq
    rw [rng] at hq
    obtain ⟨g, hg⟩ := hq
    have h1 : q ⤳ act G g p := (PrimeSpectrum.le_iff_specializes _ _).1 hg
    exact h1.mem_open hU.1 (hU.2 g p hp)
  have orb : orbit G p ⊆ Set.range (toSpec G p) := by
    rintro _ ⟨g, rfl⟩
    rw [rng]
    exact ⟨g, le_rfl⟩
  have closedpt : ∀ y : PrimeSpectrum (Loc G p), IsClosed ({y} : Set (PrimeSpectrum (Loc G p))) ↔
      toSpec G p y ∈ orbit G p := by
    intro y
    constructor
    · intro hy
      have : toSpec G p y ∈ Set.range (toSpec G p) := ⟨y, rfl⟩
      rw [rng] at this
      obtain ⟨g, hg⟩ := this
      obtain ⟨z, hz⟩ := orb ⟨g, rfl⟩
      have h1 : toSpec G p y ⤳ toSpec G p z := by
        rw [hz]; exact (PrimeSpectrum.le_iff_specializes _ _).1 hg
      rw [emb.isInducing.specializes_iff] at h1
      have h2 := h1.mem_closed hy rfl
      rw [Set.mem_singleton_iff] at h2
      subst h2
      exact ⟨g, hz.symm⟩
    · rintro ⟨h, hh⟩
      have hh : act G h p = toSpec G p y := hh
      refine isClosed_of_closure_subset fun z hz => ?_
      rw [← specializes_iff_mem_closure] at hz
      have h1 := (PrimeSpectrum.le_iff_specializes _ _).2 (hz.map emb.continuous)
      have h2 : toSpec G p z ∈ Set.range (toSpec G p) := ⟨z, rfl⟩
      rw [rng] at h2
      obtain ⟨g, hg⟩ := h2
      have h3 : (act G h p).asIdeal ≤ (toSpec G p z).asIdeal := by rw [hh]; exact h1
      have h4 := max_orb p g h (h3.trans hg)
      rw [h4] at hg
      exact emb.injective ((PrimeSpectrum.ext (le_antisymm hg h3)).trans hh)
  refine ⟨basic, ?_, emb, ?_, ?_, ?_, orb, ?_, closedpt, ?_⟩
  · intro U hU hp
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hU.1.isClosed_compl
    have : ¬ (I : Set A) ⊆ ⋃ g : G, ((act G g p).asIdeal : Set A) := by
      intro h
      obtain ⟨g, hg⟩ := avoid p I h
      have : act G g p ∈ Uᶜ := by rw [hI]; exact hg
      exact this (hU.2 g p hp)
    obtain ⟨a, haI, ha⟩ := Set.not_subset.1 this
    refine ⟨∏ g : G, g • a, ⟨fun k => prod_inv a k, fun h => ?_⟩, fun q hq => ?_⟩
    · obtain ⟨g, _, hg⟩ := p.isPrime.prod_mem_iff.1 h
      exact ha (Set.mem_iUnion.2 ⟨g, hg⟩)
    · by_contra hc
      have h1 : q ∈ Uᶜ := hc
      rw [hI] at h1
      apply hq
      refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (1:G))) ?_
      rw [one_smul]
      exact h1 haI
  · apply Set.Subset.antisymm
    · exact Set.subset_sInter fun U hU => sub U hU.1 hU.2
    · intro q hq
      unfold toSpec
      rw [PrimeSpectrum.localization_comap_range (Loc G p) (away G p)]
      refine Set.disjoint_left.2 fun s hs hsq => ?_
      exact (Set.mem_sInter.1 hq _ ⟨(basic s hs).1, (basic s hs).2⟩) hsq
  · rw [rng]
    ext q
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨_, ⟨g, rfl⟩, (PrimeSpectrum.le_iff_specializes _ _).1 hg⟩
    · rintro ⟨_, ⟨g, rfl⟩, h⟩
      exact ⟨g, (PrimeSpectrum.le_iff_specializes _ _).2 h⟩
  · intro g
    have hm : Submonoid.map (MulSemiringAction.toRingEquiv G A g).toMonoidHom (away G p) = away G p := by
      ext s
      constructor
      · rintro ⟨t, ht, rfl⟩
        change g • t ∈ away G p
        rwa [ht.1 g]
      · intro hs
        exact ⟨s, hs, hs.1 g⟩
    refine ⟨IsLocalization.ringEquivOfRingEquiv (Loc G p) (Loc G p) (MulSemiringAction.toRingEquiv G A g) hm, fun a => ?_⟩
    rw [IsLocalization.ringEquivOfRingEquiv_eq]
    rfl
  · have : toSpec G p ⁻¹' orbit G p = ⋃ y ∈ toSpec G p ⁻¹' orbit G p, {y} := (Set.biUnion_of_singleton _).symm
    rw [this]
    refine Set.Finite.isClosed_biUnion ?_ (fun y hy => (closedpt y).2 hy)
    exact Set.Finite.preimage emb.injective.injOn (Set.finite_range _)
  · intro B _ φ hφ
    have hu : ∀ s : away G p, IsUnit (φ s) := by
      intro s
      by_contra h
      obtain ⟨m, hm, hs⟩ := exists_max_ideal_of_mem_nonunits h
      have := hφ _ (basic s.1 s.2).1 (basic s.1 s.2).2 ⟨m, hm.isPrime⟩
      exact this hs
    refine ⟨IsLocalization.lift (M := away G p) (g := φ) hu, IsLocalization.lift_comp hu, fun ψ hψ => ?_⟩
    apply IsLocalization.ringHom_ext (away G p)
    rw [hψ, IsLocalization.lift_comp]

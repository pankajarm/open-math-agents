import OMAStatements.S_mo_160577_c2
import Mathlib

open OMA.S_mo_160577_c2 Pointwise

namespace ChainInclusion

/-- A finite group whose subgroups form a chain is cyclic of prime power order. -/
lemma cyclic_of_chain (Q : Type) [Group Q] [Finite Q] (h : ∀ K L : Subgroup Q, K ≤ L ∨ L ≤ K) :
    IsCyclic Q ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card Q = p ^ k := by
  constructor
  · obtain ⟨g, hg⟩ := Finite.exists_max (fun x : Q => orderOf x)
    refine ⟨g, fun x => ?_⟩
    rcases h (Subgroup.zpowers x) (Subgroup.zpowers g) with h1 | h1
    · exact h1 (Subgroup.mem_zpowers x)
    · have h2 : Subgroup.zpowers g = Subgroup.zpowers x := by
        refine Subgroup.eq_of_le_of_card_ge h1 ?_
        rw [Nat.card_zpowers, Nat.card_zpowers]
        exact hg x
      have h3 : x ∈ Subgroup.zpowers g := h2 ▸ Subgroup.mem_zpowers x
      exact h3
  · by_cases h1 : Nat.card Q = 1
    · exact ⟨2, 0, Nat.prime_two, by rw [h1, pow_zero]⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      refine ⟨p, _, hp, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqd => ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpd
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqd
      rcases h (Subgroup.zpowers x) (Subgroup.zpowers y) with h2 | h2
      · have := Subgroup.card_dvd_of_le h2
        rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at this
        exact ((Nat.prime_dvd_prime_iff_eq hp hq).1 this).symm
      · have := Subgroup.card_dvd_of_le h2
        rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at this
        exact (Nat.prime_dvd_prime_iff_eq hq hp).1 this

/-- In a cyclic group a subgroup contains every element whose order divides its cardinality. -/
lemma mem_of_pow_card {Q : Type} [Group Q] [Finite Q] [IsCyclic Q] (L : Subgroup Q) (x : Q)
    (hx : x ^ Nat.card L = 1) : x ∈ L := by
  classical
  have := Fintype.ofFinite Q
  have h1 : (Finset.univ.filter fun y : Q => y ∈ L) ⊆ Finset.univ.filter fun y : Q => y ^ Nat.card L = 1 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard L hy)
  have h2 := IsCyclic.card_pow_eq_one_le (α := Q) (n := Nat.card L) Nat.card_pos
  have h3 : (Finset.univ.filter fun y : Q => y ∈ L).card = Nat.card L := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h4 := Finset.eq_of_subset_of_card_le h1 (by rw [h3]; exact h2)
  have h5 : x ∈ Finset.univ.filter fun y : Q => y ^ Nat.card L = 1 := by simpa using hx
  rw [← h4] at h5
  simpa using h5

lemma chain_of_cyclic (Q : Type) [Group Q] [Finite Q] [IsCyclic Q] {p k : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p ^ k) (K L : Subgroup Q) : K ≤ L ∨ L ≤ K := by
  have key : ∀ K L : Subgroup Q, Nat.card K ∣ Nat.card L → K ≤ L := fun K L h x hx =>
    mem_of_pow_card L x (orderOf_dvd_iff_pow_eq_one.1 ((Subgroup.orderOf_dvd_natCard K hx).trans h))
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 (hQ ▸ Subgroup.card_subgroup_dvd_card K)
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 (hQ ▸ Subgroup.card_subgroup_dvd_card L)
  rcases le_total a b with h | h
  · exact Or.inl (key _ _ (by rw [ha, hb]; exact pow_dvd_pow p h))
  · exact Or.inr (key _ _ (by rw [ha, hb]; exact pow_dvd_pow p h))

variable {G : Type} [Group G] (H : Subgroup G) [H.Normal]

lemma singleChain_iff : SingleChain H ↔ ∀ K L : Subgroup (G ⧸ H), K ≤ L ∨ L ≤ K := by
  constructor
  · intro h K L
    have h1 := h.total (QuotientGroup.le_comap_mk' H K) (QuotientGroup.le_comap_mk' H L)
    have hs := QuotientGroup.mk'_surjective H
    exact h1.imp (Subgroup.comap_le_comap_of_surjective hs).1 (Subgroup.comap_le_comap_of_surjective hs).1
  · intro h K hK L hL _
    have e : ∀ K : Subgroup G, H ≤ K → (K.map (QuotientGroup.mk' H)).comap (QuotientGroup.mk' H) = K := by
      intro K hK
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hK]
    have h1 := h (K.map (QuotientGroup.mk' H)) (L.map (QuotientGroup.mk' H))
    rw [← e K hK, ← e L hL]
    exact h1.imp (fun h => Subgroup.comap_mono h) (fun h => Subgroup.comap_mono h)

/-- With a cyclic quotient, everything above `H` is normal. -/
lemma normal_of_cyclic [IsCyclic (G ⧸ H)] {K : Subgroup G} (hK : H ≤ K) : K.Normal := by
  let _ : CommGroup (G ⧸ H) := IsCyclic.commGroup
  have h1 : (K.map (QuotientGroup.mk' H)).Normal := inferInstance
  have h2 := h1.comap (QuotientGroup.mk' H)
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hK] at h2

/-- A step `A ⋖ B` with `A` normal in `G` and finite index has prime index. -/
lemma prime_step {A B : Subgroup G} [A.Normal] (hAB : A ⋖ B) (hfin : A.index ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ Nat.card (B ⧸ A.subgroupOf B) = q ∧ q ∣ A.index := by
  have hcard : Nat.card (B ⧸ A.subgroupOf B) = A.relIndex B := rfl
  have hdvd : A.relIndex B ∣ A.index := Subgroup.relIndex_dvd_index_of_normal A B
  have h0 : A.relIndex B ≠ 0 := fun h => hfin (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
  have h1 : A.relIndex B ≠ 1 := fun h => hAB.lt.not_ge (Subgroup.relIndex_eq_one.1 h)
  have : Finite (B ⧸ A.subgroupOf B) := Nat.finite_of_card_ne_zero (hcard ▸ h0)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := B ⧸ A.subgroupOf B) q hqd
  let C : Subgroup B := (Subgroup.zpowers x).comap (QuotientGroup.mk' (A.subgroupOf B))
  have hAC : A.subgroupOf B ≤ C := QuotientGroup.le_comap_mk' _ _
  have hA : (A.subgroupOf B).map B.subtype = A := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hAB.le]
  have h2 : A ≤ C.map B.subtype := by
    conv_lhs => rw [← hA]
    exact Subgroup.map_mono hAC
  have h3 : C.map B.subtype ≤ B := Subgroup.map_subtype_le C
  have h4 : C = ⊤ := by
    rcases hAB.eq_or_eq h2 h3 with h | h
    · exfalso
      have h5 : C = A.subgroupOf B := by
        apply Subgroup.map_injective B.subtype_injective
        rw [h, hA]
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf B) x
      have h6 : y ∈ C := Subgroup.mem_zpowers _
      rw [h5] at h6
      have h7 : QuotientGroup.mk' (A.subgroupOf B) y = 1 := (QuotientGroup.eq_one_iff y).2 h6
      rw [h7, orderOf_one] at hx
      exact hq.one_lt.ne hx
    · apply Subgroup.map_injective B.subtype_injective
      rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h5 : Subgroup.zpowers x = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf B) y
    have : z ∈ C := h4 ▸ Subgroup.mem_top z
    exact this
  have h6 : Nat.card (B ⧸ A.subgroupOf B) = q := by
    rw [← hx, ← Nat.card_zpowers, h5, Subgroup.card_top]
  exact ⟨q, hq, h6, (hqd.trans hdvd)⟩

lemma core_eq {A B : Subgroup G} [A.Normal] : core A B = A.subgroupOf B := Subgroup.normalCore_eq_self _

lemma img_eq_bot {A B : Subgroup G} [A.Normal] : img A B = ⊥ := by
  rw [img, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk', core_eq]

/-- Steps of the same prime index between normal subgroups are equivalent. -/
lemma incEquiv_of_card {A B C D : Subgroup G} [A.Normal] [C.Normal] {p : ℕ} (hp : p.Prime)
    (h1 : Nat.card (B ⧸ A.subgroupOf B) = p) (h2 : Nat.card (D ⧸ C.subgroupOf D) = p) : IncEquiv A B C D := by
  have : Fact p.Prime := ⟨hp⟩
  have h1' : Nat.card (B ⧸ core A B) = p := by rw [core_eq]; exact h1
  have h2' : Nat.card (D ⧸ core C D) = p := by rw [core_eq]; exact h2
  exact ⟨mulEquivOfPrimeCardEq h1' h2', by rw [img_eq_bot, img_eq_bot, Subgroup.map_bot]⟩

lemma hsc_of_cyclic [IsCyclic (G ⧸ H)] [H.FiniteIndex] {p k : ℕ} (hp : p.Prime) (hH : H.index = p ^ k) :
    HSC H := by
  refine ⟨(singleChain_iff H).2 (chain_of_cyclic (G ⧸ H) hp hH), fun A B C D hA hAB hC hCD => ?_⟩
  have := normal_of_cyclic H hA
  have := normal_of_cyclic H hC
  have step : ∀ {A B : Subgroup G} [A.Normal], H ≤ A → A ⋖ B → Nat.card (B ⧸ A.subgroupOf B) = p := by
    intro A B _ hA hAB
    have h1 : A.index ∣ p ^ k := hH ▸ Subgroup.index_dvd_of_le hA
    have h0 : A.index ≠ 0 := fun h => (pow_pos hp.pos k).ne' (Nat.eq_zero_of_zero_dvd (h ▸ h1))
    obtain ⟨q, hq, h2, h3⟩ := prime_step hAB h0
    rw [h2]
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (h3.trans h1))
  exact incEquiv_of_card hp (step hA hAB) (step hC hCD)

/-- If `H ≤ K` are both normal, then `HgK = gK = KgH`. -/
lemma double_coset {K : Subgroup G} [hKn : K.Normal] (hK : H ≤ K) (g : G) :
    (H : Set G) * {g} * (K : Set G) = (K : Set G) * {g} * (H : Set G) := by
  have hHn : H.Normal := inferInstance
  ext x
  simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨h, hh, g', hg, rfl⟩, k, hk, rfl⟩
    rw [hg]
    refine ⟨h * (g * k * g⁻¹) * g, ⟨h * (g * k * g⁻¹), K.mul_mem (hK hh) (hKn.conj_mem k hk g), g, rfl, rfl⟩,
      1, H.one_mem, by group⟩
  · rintro ⟨_, ⟨k, hk, g', hg, rfl⟩, h, hh, rfl⟩
    rw [hg]
    refine ⟨1 * g, ⟨1, H.one_mem, g, rfl, rfl⟩, g⁻¹ * k * g * h, K.mul_mem ?_ (hK hh), by group⟩
    simpa using hKn.conj_mem k hk g⁻¹

end ChainInclusion

open ChainInclusion in
theorem OMA.solution : type_of% @OMA.S_mo_160577_c2.main := by
  intro G _ H _ _
  have h1 : SingleChain H → IsCyclic (G ⧸ H) ∧ ∃ p k : ℕ, p.Prime ∧ H.index = p ^ k := fun h =>
    cyclic_of_chain (G ⧸ H) ((singleChain_iff H).1 h)
  have h2 : (IsCyclic (G ⧸ H) ∧ ∃ p k : ℕ, p.Prime ∧ H.index = p ^ k) → HSC H := by
    rintro ⟨hc, p, k, hp, hH⟩
    exact hsc_of_cyclic H hp hH
  refine ⟨⟨fun h => h1 h.1, h2⟩, ⟨fun h => h.1, fun h => h2 (h1 h)⟩, fun h K hK => ?_⟩
  have := (h1 h.1).1
  have hn := normal_of_cyclic H hK
  exact ⟨hn, double_coset H hK⟩

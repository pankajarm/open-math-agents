import OMAStatements.S_erdos_1163_c2

open Equiv Equiv.Perm Finset Subgroup

private theorem countGenerators (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) =
      (Finset.univ.filter fun g : G => orderOf g = p).card := by
  classical
  letI : Finite (Subgroup G) := Finite.of_injective
    (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  letI := Fintype.ofFinite (Subgroup G)
  let s := univ.filter fun g : G => orderOf g = p
  let t := univ.filter fun H : Subgroup G => Nat.card H = p
  have hz (g : G) : Nat.card (zpowers g) = orderOf g := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
  have hm : (s : Set G).MapsTo zpowers t := by
    intro g hg
    exact mem_filter.mpr ⟨mem_univ _, (hz g).trans (mem_filter.mp hg).2⟩
  have ht : Nat.card {H : Subgroup G // Nat.card H = p} = t.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [ht, card_eq_sum_card_fiberwise hm, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro H hH
  have hc := (mem_filter.mp hH).2
  let u := univ.filter (fun g : G => g ∈ H)
  have hu : #u = p := by
    rw [← hc, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun g : G => g ∈ H)).symm
  have he : s.filter (fun g => zpowers g = H) = u.erase 1 := by
    ext g
    simp only [s, u, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨hg, rfl⟩
      exact ⟨(orderOf_eq_prime_iff.mp hg).2, mem_zpowers g⟩
    · rintro ⟨hg,hgH⟩
      have h : orderOf g = p :=
        orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.mp (hc ▸ H.orderOf_dvd_natCard hgH)) hg
      refine ⟨h, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hgH) ?_⟩
      rw [hc, hz, h]
  rw [he, card_erase_of_mem (show (1 : G) ∈ u from mem_filter.mpr ⟨mem_univ _, H.one_mem⟩), hu]

theorem OMA.solution : type_of% @OMA.S_erdos_1163_c2.main := by
  classical
  intro n p hp
  letI : Fact p.Prime := ⟨hp⟩
  rw [countGenerators]
  let s := univ.filter (fun g : Perm (Fin n) => orderOf g = p)
  have hm : (s : Set (Perm (Fin n))).MapsTo (fun g => g.cycleType.card) (Icc 1 (n / p)) := by
    intro g hg
    obtain ⟨hpow,hne⟩ := orderOf_eq_prime_iff.mp (mem_filter.mp hg).2
    have hl := g.sum_cycleType_le
    rw [cycleType_of_pow_prime_eq_one hpow, Multiset.sum_replicate, smul_eq_mul,
        Fintype.card_fin] at hl
    exact mem_Icc.mpr ⟨card_cycleType_pos.mpr hne, (Nat.le_div_iff_mul_le hp.pos).mpr hl⟩
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have hk₀ : k ≠ 0 := Nat.ne_of_gt hk₁
  have he : s.filter (fun g => g.cycleType.card = k) =
      univ.filter (fun g : Perm (Fin n) => g.cycleType = Multiset.replicate k p) := by
    ext g
    simp only [s, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h,hk'⟩
      exact (cycleType_of_pow_prime_eq_one (orderOf_eq_prime_iff.mp h).1).trans
        (by rw [hk'])
    · intro h
      have hc : g.cycleType.card = k := by rw [h, Multiset.card_replicate]
      refine ⟨orderOf_eq_prime (pow_prime_eq_one_iff.mpr ?_) (card_cycleType_pos.mp ?_), hc⟩
      · rw [h]
        exact fun _ hx => Multiset.eq_of_mem_replicate hx
      · rw [hc]; exact hk₁
  have ht : (Multiset.replicate k p).toFinset = {p} := by
    ext x
    simp [hk₀]
  have hlen := (Nat.le_div_iff_mul_le hp.pos).mp hk₂
  rw [he, card_of_cycleType, if_pos, ht, prod_singleton, Multiset.count_replicate_self,
    Multiset.prod_replicate, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · simpa only [Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] using hlen
  · intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
    exact hp.two_le

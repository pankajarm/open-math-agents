import OMAStatements.S_arxiv_2511_16403_c2
import Mathlib

namespace PrimeGraphNil

open OMA.S_arxiv_2511_16403_c2

/-- a finite nilpotent group has an element of order `p q` for distinct primes dividing its order -/
lemma nil_elt (H : Type) [Group H] [Finite H] (hH : Group.IsNilpotent H) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (h1 : p ∣ Nat.card H) (h2 : q ∣ Nat.card H) :
    ∃ h : H, orderOf h = p * q := by
  have fp := Fact.mk hp
  have fq := Fact.mk hq
  have hn : ∀ (r : ℕ) (_ : Fact r.Prime) (P : Sylow r H), (P : Subgroup H).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := H)).out 0 3).1 hH
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p h1
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' q h2
  have pa : IsPGroup p (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
  have pb : IsPGroup q (Subgroup.zpowers b) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hb, pow_one])
  obtain ⟨P, hP⟩ := pa.exists_le_sylow
  obtain ⟨Q, hQ⟩ := pb.exists_le_sylow
  have hd : Disjoint (P : Subgroup H) (Q : Subgroup H) :=
    IsPGroup.disjoint_of_ne p q hpq _ _ P.isPGroup' Q.isPGroup'
  have hc : Commute a b := Subgroup.commute_of_normal_of_disjoint _ _ (hn p fp P) (hn q fq Q) hd a b
    (hP (Subgroup.mem_zpowers a)) (hQ (Subgroup.mem_zpowers b))
  refine ⟨a * b, ?_⟩
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime, ha, hb]
  rw [ha, hb]
  exact (Nat.coprime_primes hp hq).2 hpq

/-- orders of elements lift along surjective homomorphisms of finite groups -/
lemma lift_elt {K H : Type} [Group K] [Group H] [Finite K] (f : K →* H)
    (hf : Function.Surjective f) {n : ℕ} (hn : ∃ h : H, orderOf h = n) : ∃ k : K, orderOf k = n := by
  obtain ⟨h, rfl⟩ := hn
  obtain ⟨k, rfl⟩ := hf h
  have hd : orderOf (f k) ∣ orderOf k := orderOf_map_dvd f k
  exact ⟨k ^ (orderOf k / orderOf (f k)), orderOf_pow_orderOf_div (orderOf_pos k).ne' hd⟩

/-- primes in the same nilpotent section are not joined in the complement of the prime graph -/
lemma not_adj {G : Type} [Group G] [Finite G] (K : Subgroup G) (H : Type) [Group H] [Finite H]
    (hH : Group.IsNilpotent H) (f : K →* H) (hf : Function.Surjective f)
    {p q : {p : ℕ // p.Prime ∧ p ∣ Nat.card G}} (hp : p.1 ∣ Nat.card H) (hq : q.1 ∣ Nat.card H) :
    ¬ (primeGraphCompl G).Adj p q := by
  rintro ⟨hne, h⟩
  refine h ?_
  obtain ⟨k, hk⟩ := lift_elt f hf
    (nil_elt H hH p.2.1 q.2.1 (fun e => hne (Subtype.ext e)) hp hq)
  exact ⟨k, by rw [Subgroup.orderOf_coe, hk]⟩

lemma top_surj {G : Type} [Group G] (M : Subgroup G) [M.Normal] :
    Function.Surjective ((QuotientGroup.mk' M).comp (⊤ : Subgroup G).subtype) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
  exact ⟨⟨g, trivial⟩, rfl⟩

lemma two {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hN : Group.IsNilpotent N)
    (hQ : Group.IsNilpotent (G ⧸ N)) : (primeGraphCompl G).Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun p => if p.1 ∣ Nat.card N then 0 else 1) ?_⟩
  intro p q hpq he
  have hq : ∀ r : {p : ℕ // p.Prime ∧ p ∣ Nat.card G}, ¬ r.1 ∣ Nat.card N →
      r.1 ∣ Nat.card (G ⧸ N) := by
    intro r hr
    have := r.2.2.trans (dvd_of_eq (Subgroup.card_eq_card_quotient_mul_card_subgroup N))
    exact (r.2.1.dvd_mul.1 this).resolve_right hr
  by_cases h1 : p.1 ∣ Nat.card N <;> by_cases h2 : q.1 ∣ Nat.card N
  · exact not_adj N N hN (MonoidHom.id N) Function.surjective_id h1 h2 hpq
  · simp [h1, h2] at he
  · simp [h1, h2] at he
  · exact not_adj ⊤ (G ⧸ N) hQ _ (top_surj N) (hq p h1) (hq q h2) hpq

lemma three {G : Type} [Group G] [Finite G] (N M : Subgroup G) [N.Normal] [M.Normal] (hNM : N ≤ M)
    (hN : Group.IsNilpotent N) (hMN : Group.IsNilpotent (M ⧸ N.subgroupOf M))
    (hQ : Group.IsNilpotent (G ⧸ M)) : (primeGraphCompl G).Colorable 3 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun p => if p.1 ∣ Nat.card N then 0 else
    if p.1 ∣ Nat.card (M ⧸ N.subgroupOf M) then 1 else 2) ?_⟩
  intro p q hpq he
  have hq : ∀ r : {p : ℕ // p.Prime ∧ p ∣ Nat.card G}, ¬ r.1 ∣ Nat.card N →
      ¬ r.1 ∣ Nat.card (M ⧸ N.subgroupOf M) → r.1 ∣ Nat.card (G ⧸ M) := by
    intro r hr hr'
    have := r.2.2.trans (dvd_of_eq (Subgroup.card_eq_card_quotient_mul_card_subgroup M))
    refine (r.2.1.dvd_mul.1 this).resolve_right fun h => ?_
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf M),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv] at h
    exact (r.2.1.dvd_mul.1 h).elim hr' hr
  by_cases h1 : p.1 ∣ Nat.card N <;> by_cases h2 : q.1 ∣ Nat.card N
  · exact not_adj N N hN (MonoidHom.id N) Function.surjective_id h1 h2 hpq
  · by_cases h3 : q.1 ∣ Nat.card (M ⧸ N.subgroupOf M) <;> simp [h1, h2, h3] at he
  · by_cases h3 : p.1 ∣ Nat.card (M ⧸ N.subgroupOf M) <;> simp [h1, h2, h3] at he
  · by_cases h3 : p.1 ∣ Nat.card (M ⧸ N.subgroupOf M) <;>
      by_cases h4 : q.1 ∣ Nat.card (M ⧸ N.subgroupOf M)
    · exact not_adj M _ hMN (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) h3 h4 hpq
    · simp [h1, h2, h3, h4] at he
    · simp [h1, h2, h3, h4] at he
    · exact not_adj ⊤ (G ⧸ M) hQ _ (top_surj M) (hq p h1 h3) (hq q h2 h4) hpq

end PrimeGraphNil

open PrimeGraphNil OMA.S_arxiv_2511_16403_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16403_c2.main := by
  intro G _ _
  refine ⟨?_, ?_⟩
  · intro N _ hN hQ
    have h2 := two N hN hQ
    exact ⟨h2.cliqueFree (by norm_num), h2.mono (by norm_num), h2⟩
  · intro N M _ _ hNM hN hMN hQ
    exact three N M hNM hN hMN hQ

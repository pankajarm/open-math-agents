import OMAStatements.S_arxiv_2410_18008_c2
import Mathlib

open Finset in
lemma OMA.P2410c2.sumcls (n : ℕ) (I Γ : Finset (Fin (n + 3))) (t : ℤ) :
    ∑ k ∈ Γ, (if k ∈ I then t + 1 else t) = ((Γ ∩ I).card : ℤ) + (Γ.card : ℤ) * t := by
  have : ∀ k ∈ Γ, (if k ∈ I then t + 1 else t) = t + (if k ∈ I then 1 else 0) := by
    intro k _; split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole,
    Finset.filter_mem_eq_inter, nsmul_eq_mul]
  ring

open Finset in
private theorem OMA.P2410c2.parent_main : ∀ (n : ℕ) (I Γ : Finset (Fin (n + 3))) (t : ℤ),
    Γ.card = n + 1 →
      (I ⊆ Γ → OMA.S_arxiv_2410_18008_c2.cremona n Γ (OMA.S_arxiv_2410_18008_c2.cls n I t) =
        OMA.S_arxiv_2410_18008_c2.cls n (I ∪ Γᶜ) (t - 1)) ∧
      (Iᶜ ⊆ Γ → OMA.S_arxiv_2410_18008_c2.cremona n Γ (OMA.S_arxiv_2410_18008_c2.cls n I t) =
        OMA.S_arxiv_2410_18008_c2.cls n (I \ Γᶜ) (t + 1)) ∧
      (¬ I ⊆ Γ → ¬ Iᶜ ⊆ Γ →
        OMA.S_arxiv_2410_18008_c2.cremona n Γ (OMA.S_arxiv_2410_18008_c2.cls n I t) =
          OMA.S_arxiv_2410_18008_c2.cls n I t) := by
  intro n I Γ t hΓ
  have hc : (Γᶜ).card = 2 := by rw [Finset.card_compl, hΓ, Fintype.card_fin]; omega
  have key : ∀ J : Finset (Fin (n + 3)), ∀ t' : ℤ,
      (∀ i, (if i ∈ Γ then (if i ∈ I then t + 1 else t) - (((Γ ∩ I).card : ℤ) - I.card + 1)
        else (if i ∈ I then t + 1 else t)) = (if i ∈ J then t' + 1 else t')) →
      (I.card : ℤ) + ((n : ℤ) + 1) * t - 1 - ((n : ℤ) - 1) * (((Γ ∩ I).card : ℤ) - I.card + 1)
        = (J.card : ℤ) + ((n : ℤ) + 1) * t' - 1 →
      OMA.S_arxiv_2410_18008_c2.cremona n Γ (OMA.S_arxiv_2410_18008_c2.cls n I t)
        = OMA.S_arxiv_2410_18008_c2.cls n J t' := by
    intro J t' h2 h1
    have ha : (∑ k ∈ Γ, (OMA.S_arxiv_2410_18008_c2.cls n I t).2 k)
        - (OMA.S_arxiv_2410_18008_c2.cls n I t).1 = ((Γ ∩ I).card : ℤ) - I.card + 1 := by
      simp only [OMA.S_arxiv_2410_18008_c2.cls]
      rw [OMA.P2410c2.sumcls, hΓ]; push_cast; ring
    unfold OMA.S_arxiv_2410_18008_c2.cremona
    rw [ha]
    refine Prod.ext ?_ ?_
    · simpa [OMA.S_arxiv_2410_18008_c2.cls] using h1
    · funext i; simpa [OMA.S_arxiv_2410_18008_c2.cls] using h2 i
  have hsplit := Finset.card_sdiff_add_card_inter I Γ
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have hi : Γ ∩ I = I := Finset.inter_eq_right.mpr h
    have hd : Disjoint I Γᶜ := Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_compl.mp hx') (h hx))
    have hu : (I ∪ Γᶜ).card = I.card + 2 := by rw [Finset.card_union_of_disjoint hd, hc]
    apply key
    · intro i
      rw [hi]
      by_cases hiΓ : i ∈ Γ <;> by_cases hiI : i ∈ I <;> simp [hiΓ, hiI] <;> try ring
      exact hiΓ (h hiI)
    · rw [hi, hu]; push_cast; ring
  · have hsub : Γᶜ ⊆ I := fun x hx => by
      by_contra hxI; exact (Finset.mem_compl.mp hx) (h (Finset.mem_compl.mpr hxI))
    have he : I \ Γ = Γᶜ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]
      exact ⟨fun hx => hx.2, fun hx => ⟨hsub (Finset.mem_compl.mpr hx), hx⟩⟩
    rw [he, hc, Finset.inter_comm] at hsplit
    have hJ : (I \ Γᶜ).card = I.card - 2 := by rw [Finset.card_sdiff_of_subset hsub, hc]
    have hz : ((Γ ∩ I).card : ℤ) - I.card + 1 = -1 := by omega
    apply key
    · intro i
      rw [hz]
      by_cases hiΓ : i ∈ Γ <;> by_cases hiI : i ∈ I <;> simp [hiΓ, hiI]
      exact hiI (hsub (Finset.mem_compl.mpr hiΓ))
    · rw [hz, hJ]
      push_cast [show 2 ≤ I.card by omega]; ring
  · obtain ⟨x, hxI, hxΓ⟩ := Finset.not_subset.mp h1
    obtain ⟨y, hyI, hyΓ⟩ := Finset.not_subset.mp h2
    have h3 := Finset.card_sdiff_add_card_inter Γᶜ I
    rw [hc] at h3
    have p1 : 1 ≤ (Γᶜ ∩ I).card := Finset.card_pos.mpr ⟨x, by simp [hxI, hxΓ]⟩
    have p2 : 1 ≤ (Γᶜ \ I).card := Finset.card_pos.mpr ⟨y, by simp_all⟩
    have he : I \ Γ = Γᶜ ∩ I := by ext z; simp [and_comm]
    rw [he] at hsplit
    have hz : ((Γ ∩ I).card : ℤ) - I.card + 1 = 0 := by
      rw [Finset.inter_comm Γ I]; omega
    apply key
    · intro i
      rw [hz]
      by_cases hiΓ : i ∈ Γ <;> by_cases hiI : i ∈ I <;> simp [hiΓ, hiI]
    · rw [hz]; ring

namespace OMA.P2410c2

open OMA.S_arxiv_2410_18008_c2

theorem cls_t_inj (n : ℕ) (J J' : Finset (Fin (n + 3))) (u u' : ℤ)
    (h : cls n J u = cls n J' u') : u = u' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => ∑ i ∈ (Finset.univ : Finset (Fin (n + 3))), x.2 i) h
  simp only [cls] at h1 h2
  rw [sumcls, sumcls] at h2
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h2
  push_cast at h2
  have h3 : 2 * u = 2 * u' := by linear_combination h2 - h1
  omega

theorem card_pair_compl (n : ℕ) (a b : Fin (n + 3)) (hab : a ≠ b) :
    (({a, b} : Finset (Fin (n + 3)))ᶜ).card = n + 1 := by
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
  omega

theorem stepDown (n : ℕ) (I : Finset (Fin (n + 3))) (t : ℤ) (a b : Fin (n + 3)) (hab : a ≠ b)
    (ha : a ∈ I) (hb : b ∈ I) (ht : 0 ≤ t) :
    Step n (cls n I t) (cls n (I \ {a, b}) (t + 1)) := by
  have hsub : Iᶜ ⊆ ({a, b} : Finset (Fin (n + 3)))ᶜ := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rintro (rfl | rfl) <;> contradiction
  have e := (parent_main n I _ t (card_pair_compl n a b hab)).2.1 hsub
  rw [compl_compl] at e
  exact ⟨⟨_, card_pair_compl n a b hab, e.symm⟩, _, _, by omega, rfl⟩

theorem stepUp (n : ℕ) (I : Finset (Fin (n + 3))) (t : ℤ) (a b : Fin (n + 3)) (hab : a ≠ b)
    (ha : a ∉ I) (hb : b ∉ I) (ht : 1 ≤ t) :
    Step n (cls n I t) (cls n (I ∪ {a, b}) (t - 1)) := by
  have hsub : I ⊆ ({a, b} : Finset (Fin (n + 3)))ᶜ := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> contradiction
  have e := (parent_main n I _ t (card_pair_compl n a b hab)).1 hsub
  rw [compl_compl] at e
  exact ⟨⟨_, card_pair_compl n a b hab, e.symm⟩, _, _, by omega, rfl⟩

theorem exchange (n : ℕ) (I : Finset (Fin (n + 3))) (t : ℤ) (j k : Fin (n + 3))
    (hj : j ∈ I) (hk : k ∉ I) (ht : 0 ≤ t) (hc : 2 ≤ I.card ∨ 1 ≤ t) :
    Relation.ReflTransGen (Step n) (cls n I t) (cls n (insert k (I.erase j)) t) := by
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  by_cases hc2 : 2 ≤ I.card
  · obtain ⟨i, hi, hij⟩ : ∃ i ∈ I, i ≠ j := by
      have : 1 < I.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 this
      by_cases hxj : x = j
      · exact ⟨y, hy, fun h => hxy (hxj.trans h.symm)⟩
      · exact ⟨x, hx, hxj⟩
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have s1 := stepDown n I t i j hij hi hj ht
    have s2 := stepUp n (I \ {i, j}) (t + 1) i k hik (by simp) (by simp [hk]) (by omega)
    have eq : I \ {i, j} ∪ {i, k} = insert k (I.erase j) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | h3 | h4)
        · exact Or.inr ⟨fun h => h2 (Or.inr h), h1⟩
        · exact Or.inr ⟨h3 ▸ hij, h3 ▸ hi⟩
        · exact Or.inl h4
      · rintro (h1 | ⟨h2, h3⟩)
        · exact Or.inr (Or.inr h1)
        · by_cases hxi : x = i
          · exact Or.inr (Or.inl hxi)
          · exact Or.inl ⟨h3, fun h => h.elim hxi h2⟩
    rw [eq, add_sub_cancel_right] at s2
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2
  · obtain ⟨l, hl, hlk⟩ : ∃ l ∉ I, l ≠ k := by
      have hcard : 1 < (Iᶜ).card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hcard
      rw [Finset.mem_compl] at hx hy
      by_cases hxk : x = k
      · exact ⟨y, hy, fun h => hxy (hxk.trans h.symm)⟩
      · exact ⟨x, hx, hxk⟩
    have hkl : k ≠ l := fun h => hlk h.symm
    have hjl : j ≠ l := fun h => hl (h ▸ hj)
    have ht1 : 1 ≤ t := hc.resolve_left hc2
    have s1 := stepUp n I t k l hkl hk hl ht1
    have s2 := stepDown n (I ∪ {k, l}) (t - 1) j l hjl (by simp [hj]) (by simp) (by omega)
    have eq : (I ∪ {k, l}) \ {j, l} = insert k (I.erase j) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · rintro ⟨h1 | h2 | h3, h4⟩
        · exact Or.inr ⟨fun h => h4 (Or.inl h), h1⟩
        · exact Or.inl h2
        · exact absurd (Or.inr h3) h4
      · rintro (h1 | ⟨h2, h3⟩)
        · refine ⟨Or.inr (Or.inl h1), ?_⟩
          rintro (h | h)
          · exact hjk (h.symm.trans h1)
          · exact hkl (h1.symm.trans h)
        · refine ⟨Or.inl h3, ?_⟩
          rintro (h | h)
          · exact h2 h
          · exact hl (h ▸ h3)
    rw [eq, sub_add_cancel] at s2
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2

theorem exchangeAll (n : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    ∀ (m : ℕ) (I J : Finset (Fin (n + 3))), (I \ J).card = m → I.card = J.card →
      (2 ≤ I.card ∨ 1 ≤ t) → Relation.ReflTransGen (Step n) (cls n I t) (cls n J t) := by
  intro m
  induction m with
  | zero =>
    intro I J hm hIJ _
    have hsub : I ⊆ J := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hm)
    rw [Finset.eq_of_subset_of_card_le hsub hIJ.ge]
  | succ m ih =>
    intro I J hm hIJ hc
    obtain ⟨j, hj⟩ : (I \ J).Nonempty := Finset.card_pos.1 (by omega)
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h2
    obtain ⟨k, hk⟩ : (J \ I).Nonempty := Finset.card_pos.1 (by omega)
    rw [Finset.mem_sdiff] at hj hk
    have s := exchange n I t j k hj.1 hk.2 ht hc
    have hcard : (insert k (I.erase j)).card = I.card := by
      rw [Finset.card_insert_of_notMem (fun h => hk.2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hj.1]
      have : 1 ≤ I.card := Finset.card_pos.2 ⟨j, hj.1⟩
      omega
    have hsd : insert k (I.erase j) \ J = (I \ J).erase j := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | ⟨h2, h3⟩, h4⟩
        · exact absurd (h1 ▸ hk.1) h4
        · exact ⟨h2, h3, h4⟩
      · rintro ⟨h2, h3, h4⟩
        exact ⟨Or.inr ⟨h2, h3⟩, h4⟩
    have hm' : (insert k (I.erase j) \ J).card = m := by
      rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hj)]
      omega
    exact s.trans (ih _ J hm' (hcard.trans hIJ) (by rw [hcard]; exact hc))

theorem reach (n : ℕ) (r : ℤ) (hr : 1 ≤ r) (hrn : r ≤ (n : ℤ) - 2)
    (𝓘 : Finset (Fin (n + 3))) (h𝓘 : (𝓘.card : ℤ) = r + 1) :
    ∀ (s : ℕ) (I : Finset (Fin (n + 3))), (I.card : ℤ) + 2 * (s : ℤ) - 1 = r →
      Relation.ReflTransGen (Step n) (cls n 𝓘 0) (cls n I s) := by
  intro s
  induction s with
  | zero =>
    intro I hI
    push_cast at hI ⊢
    exact exchangeAll n 0 le_rfl _ 𝓘 I rfl (by omega) (Or.inl (by omega))
  | succ s ih =>
    intro I hI
    have hcard : 1 < (Iᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      push_cast at hI
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    rw [Finset.mem_compl] at ha hb
    have hdisj : Disjoint I {a, b} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl <;> contradiction
    have hK : ((I ∪ {a, b}).card : ℤ) + 2 * (s : ℤ) - 1 = r := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab]
      push_cast at hI ⊢
      omega
    have s1 := ih _ hK
    have s2 := stepDown n (I ∪ {a, b}) s a b hab (by simp) (by simp) (by omega)
    have eq : (I ∪ {a, b}) \ {a, b} = I := Finset.union_sdiff_cancel_right hdisj
    rw [eq] at s2
    push_cast
    exact Relation.ReflTransGen.tail s1 s2

theorem closed (n : ℕ) (r : ℤ) (x y : ℤ × (Fin (n + 3) → ℤ)) (hx : InSigma n r x)
    (hs : Step n x y) : InSigma n r y := by
  obtain ⟨I, t, ht, hr, rfl⟩ := hx
  obtain ⟨⟨Γ, hΓ, rfl⟩, J, u, hu, hy⟩ := hs
  have hc : (Γᶜ).card = 2 := by rw [Finset.card_compl, hΓ, Fintype.card_fin]; omega
  obtain ⟨c1, c2, c3⟩ := parent_main n I Γ t hΓ
  by_cases h1 : I ⊆ Γ
  · rw [c1 h1] at hy ⊢
    have htu := cls_t_inj n _ _ _ _ hy
    have hd : Disjoint I Γᶜ := Finset.disjoint_left.mpr (fun x hx hx' =>
      (Finset.mem_compl.mp hx') (h1 hx))
    refine ⟨_, _, by omega, ?_, rfl⟩
    rw [Finset.card_union_of_disjoint hd, hc]
    push_cast
    omega
  · by_cases h2 : Iᶜ ⊆ Γ
    · rw [c2 h2]
      have hsub : Γᶜ ⊆ I := fun x hx => by
        by_contra hxI; exact (Finset.mem_compl.mp hx) (h2 (Finset.mem_compl.mpr hxI))
      refine ⟨_, _, by omega, ?_, rfl⟩
      have hJ : (I \ Γᶜ).card + 2 = I.card := by
        rw [← hc, Finset.card_sdiff_add_card_eq_card hsub]
      omega
    · rw [c3 h1 h2]
      exact ⟨I, t, ht, hr, rfl⟩

end OMA.P2410c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18008_c2.main := by
  refine ⟨OMA.P2410c2.parent_main, ?_, ?_⟩
  · intro n r hr hrn 𝓘 h𝓘 y
    constructor
    · intro h
      induction h with
      | refl => exact ⟨𝓘, 0, le_rfl, by omega, rfl⟩
      | tail _ hs ih => exact OMA.P2410c2.closed n r _ _ ih hs
    · rintro ⟨I, t, ht, hI, rfl⟩
      obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      exact OMA.P2410c2.reach n r hr hrn 𝓘 h𝓘 s I hI
  · intro n r J hrn hJ
    simp only [OMA.S_arxiv_2410_18008_c2.cls]
    omega

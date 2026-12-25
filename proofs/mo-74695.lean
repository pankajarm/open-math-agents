import OMAStatements.S_mo_74695
import Mathlib
namespace OMA_H_O
open Cardinal OMA.S_mo_74695
universe u

lemma prodBool {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) {A : Type u} (h : #A < k) : #(A × Bool) < k := by
  have e : #(A × Bool) = #A * 2 := by simp
  rw [e]
  exact mul_lt_of_lt hk h ((ofNat_lt_aleph0 (n := 2)).trans_le hk)

lemma two (k l : Cardinal.{u}) (hkl : k ≤ 2 ^ l) : ∃ (V : Type u) (T : Set (Set (V × Bool))),
      #V = l ∧ (∀ c ∈ T, #c = l) ∧ SmallSat k T ∧ ¬ Sat T := by
  classical
  obtain ⟨V, rfl⟩ : ∃ V : Type u, #V = l := ⟨l.out, mk_out l⟩
  let F : (V → Bool) → Set (V × Bool) := fun f => Set.range (fun x => (x, f x))
  have hF : Function.Injective F := by
    intro f g h
    funext x
    have h1 : (x, f x) ∈ F g := by rw [← h]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h1
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, h2⟩ := hy
    exact h2.symm
  refine ⟨V, Set.range F, rfl, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact mk_range_eq _ (fun x y h => (Prod.mk.inj h).1)
  · intro T' hT' hc
    have : ∃ f, F f ∉ T' := by
      by_contra hh
      push_neg at hh
      have h1 : #(V → Bool) ≤ #T' := mk_le_of_injective (f := fun f => (⟨F f, hh f⟩ : T'))
        (fun f g h => hF (congrArg Subtype.val h))
      have h2 : #(V → Bool) = 2 ^ #V := by simp
      rw [h2] at h1
      exact absurd (hkl.trans h1) (not_le.2 hc)
    obtain ⟨f, hf⟩ := this
    refine ⟨fun x => !f x, fun c hc => ?_⟩
    obtain ⟨g, rfl⟩ := hT' hc
    have hne : g ≠ f := by rintro rfl; exact hf hc
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    refine ⟨(x, g x), ⟨x, rfl⟩, ?_⟩
    show (!f x) = g x
    revert hx
    cases f x <;> cases g x <;> simp
  · rintro ⟨v, hv⟩
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := hv _ ⟨fun x => !v x, rfl⟩
    simp at h

lemma smallU {k : Cardinal.{u}} (hk : k.IsRegular) {I A : Type u} (t : I → Set A) (hI : #I < k)
    (h : ∀ i, #(t i) < k) : #(⋃ i, t i : Set A) < k :=
  (card_iUnion_lt_iff_forall_of_isRegular hk hI).2 h

lemma oneTP (k : Cardinal.{u}) (hk : k.IsRegular) (H : ClauseCompact k) : TP k := by
  classical
  intro L d hd _
  let cl : Set L → Set L → Set (L × Bool) := fun c e => {l | l.1 ∈ c ∧ (l.2 = true ↔ l.1 ∉ e)}
  obtain ⟨v, hv⟩ := H L {s | ∃ c e : Set L, #c < k ∧ e ⊆ c ∧ e ∉ traces k d c ∧ s = cl c e} (by
      rintro _ ⟨c, e, hc, -, -, rfl⟩
      refine lt_of_le_of_lt (mk_le_of_injective
        (f := fun l : cl c e => ((⟨l.1.1, l.2.1⟩ : c), l.1.2)) ?_) (prodBool hk.aleph0_le hc)
      rintro ⟨⟨x, b⟩, h⟩ ⟨⟨y, b'⟩, h'⟩ hh
      simpa using hh) (by
      intro T' hT' hc
      choose c e h1 h2 h3 h4 using fun s : T' => hT' s.2
      have ha : #(⋃ s, c s : Set L) < k := smallU hk c hc h1
      refine ⟨fun x => decide (x ∈ d (⋃ s, c s)), fun s hs => ?_⟩
      have h5 : d (⋃ s, c s) ∩ c ⟨s, hs⟩ ∈ traces k d (c ⟨s, hs⟩) :=
        ⟨_, ha, Set.subset_iUnion c ⟨s, hs⟩, rfl⟩
      have h6 : e ⟨s, hs⟩ ≠ d (⋃ s, c s) ∩ c ⟨s, hs⟩ := by
        intro h; exact h3 ⟨s, hs⟩ (h ▸ h5)
      have h7 : ∃ x, ¬ (x ∈ e ⟨s, hs⟩ ↔ x ∈ d (⋃ s, c s) ∩ c ⟨s, hs⟩) := by
        by_contra hh; push_neg at hh; exact h6 (Set.ext hh)
      obtain ⟨x, hx⟩ := h7
      have h8 := @h2 ⟨s, hs⟩ x
      have hxc : x ∈ c ⟨s, hs⟩ := by
        by_contra hn
        exact hx ⟨fun h => absurd (h8 h) hn, fun h => absurd h.2 hn⟩
      have h9 : s = cl (c ⟨s, hs⟩) (e ⟨s, hs⟩) := h4 ⟨s, hs⟩
      refine ⟨(x, decide (x ∉ e ⟨s, hs⟩)), ?_, ?_⟩
      · exact h9.symm.subset ⟨hxc, by simp⟩
      · show decide _ = decide _
        rw [decide_eq_decide]
        have : x ∈ d (⋃ s, c s) ∩ c ⟨s, hs⟩ ↔ x ∈ d (⋃ s, c s) := ⟨fun h => h.1, fun h => ⟨h, hxc⟩⟩
        rw [this] at hx
        tauto)
  refine ⟨{x | v x = true}, fun c hc => ?_⟩
  by_contra h
  obtain ⟨⟨x, b⟩, ⟨h1, h2⟩, h3⟩ := hv _ ⟨c, _, hc, Set.inter_subset_right, h, rfl⟩
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at h1 h2 h3
  rw [h3] at h2
  tauto

lemma oneCC (k : Cardinal.{u}) (hk : k.IsRegular) (hl : ∀ l < k, 2 ^ l < k) (H : TP k) :
    ClauseCompact k := by
  classical
  intro V T hT hS
  have h1 : ∀ a : Set V, ∃ v : V → Bool, #a < k → ∀ c ∈ T, (∀ l ∈ c, l.1 ∈ a) → Holds v c := by
    intro a
    by_cases ha : #a < k
    · obtain ⟨v, hv⟩ := hS {c | c ∈ T ∧ ∀ l ∈ c, l.1 ∈ a} (fun c h => h.1) (by
        refine lt_of_le_of_lt (mk_le_of_injective
          (f := fun c : {c | c ∈ T ∧ ∀ l ∈ c, l.1 ∈ a} =>
            ({p | (p.1.1, p.2) ∈ c.1} : Set (a × Bool))) ?_) (?_ : #(Set (a × Bool)) < k)
        · rintro ⟨c, _, hc⟩ ⟨c', _, hc'⟩ h
          apply Subtype.ext
          ext ⟨x, b⟩
          constructor
          · intro hx
            exact (Set.ext_iff.1 h (⟨x, hc _ hx⟩, b)).1 hx
          · intro hx
            exact (Set.ext_iff.1 h (⟨x, hc' _ hx⟩, b)).2 hx
        · rw [mk_set]; exact hl _ (prodBool hk.aleph0_le ha))
      exact ⟨v, fun _ c h h' => hv c ⟨h, h'⟩⟩
    · exact ⟨fun _ => true, fun h => absurd h ha⟩
  choose w hw using h1
  obtain ⟨b, hb⟩ := H V (fun a => {x | x ∈ a ∧ w a x = true}) (fun a _ x hx => hx.1)
    ⟨{c | #c < k}, ⟨fun c h => h, fun a h => ⟨a, h, subset_rfl⟩, fun S hS _ _ hc => by
        rw [Set.sUnion_eq_iUnion]
        exact smallU hk _ hc (fun i => hS i.2)⟩, fun c hc => by
      have : traces k (fun a => {x | x ∈ a ∧ w a x = true}) c ⊆ 𝒫 c := by
        rintro _ ⟨a, _, _, rfl⟩; exact Set.inter_subset_right
      refine (mk_le_mk_of_subset this).trans_lt ?_
      rw [mk_powerset]; exact hl _ hc⟩
  refine ⟨fun x => decide (x ∈ b), fun c hc => ?_⟩
  obtain ⟨a, ha, hca, h⟩ := hb (Prod.fst '' c) (mk_image_le.trans_lt (hT c hc))
  obtain ⟨l, hlc, hl'⟩ := hw a ha c hc (fun l h => hca ⟨l, h, rfl⟩)
  refine ⟨l, hlc, ?_⟩
  have hm : l.1 ∈ Prod.fst '' c := ⟨l, hlc, rfl⟩
  have h2 := Set.ext_iff.1 h l.1
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hm, hca hm, and_true, true_and] at h2
  rw [← hl', Bool.eq_iff_iff, decide_eq_true_iff]
  exact h2

lemma gen (P : Type u) [PartialOrder P] (DD : Set (Set P)) :
    Sat (genTheory P DD) ↔ ∃ G, IsFilt G ∧ ∀ D ∈ DD, (G ∩ D).Nonempty := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨{p | v p = true}, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨l, h1, h2⟩ := hv _ (Or.inl (Or.inl (Or.inl rfl)))
      exact ⟨l.1, h2.trans h1⟩
    · intro p hp q hpq
      obtain ⟨l, h1, h2⟩ := hv _ (Or.inl (Or.inl (Or.inr ⟨p, q, hpq, rfl⟩)))
      have hp' : v p = true := hp
      rcases h1 with rfl | rfl
      · simp [hp'] at h2
      · exact h2
    · intro p hp q hq
      obtain ⟨l, h1, h2⟩ := hv _ (Or.inl (Or.inr ⟨p, q, rfl⟩))
      have hp' : v p = true := hp
      have hq' : v q = true := hq
      rcases h1 with (rfl | rfl) | ⟨h3, h4, h5⟩
      · simp [hp'] at h2
      · simp [hq'] at h2
      · exact ⟨l.1, h2.trans h5, h3, h4⟩
    · intro D hD
      obtain ⟨l, h1, h2⟩ := hv _ (Or.inr ⟨D, hD, rfl⟩)
      exact ⟨l.1, h2.trans h1.2, h1.1⟩
  · rintro ⟨G, ⟨⟨g, hg⟩, h2, h3⟩, h4⟩
    refine ⟨fun p => decide (p ∈ G), ?_⟩
    rintro c (((rfl | ⟨p, q, hpq, rfl⟩) | ⟨p, q, rfl⟩) | ⟨D, hD, rfl⟩)
    · exact ⟨(g, true), rfl, by simpa using hg⟩
    · by_cases hp : p ∈ G
      · exact ⟨(q, true), Or.inr rfl, by simpa using h2 p hp q hpq⟩
      · exact ⟨(p, false), Or.inl rfl, by simpa using hp⟩
    · by_cases hp : p ∈ G
      · by_cases hq : q ∈ G
        · obtain ⟨r, hr, h5, h6⟩ := h3 p hp q hq
          exact ⟨(r, true), Or.inr ⟨h5, h6, rfl⟩, by simpa using hr⟩
        · exact ⟨(q, false), Or.inl (Or.inr rfl), by simpa using hq⟩
      · exact ⟨(p, false), Or.inl (Or.inl rfl), by simpa using hp⟩
    · obtain ⟨x, hx, hx'⟩ := h4 D hD
      exact ⟨(x, true), ⟨hx', rfl⟩, by simpa using hx⟩

lemma atl (P : Type u) [PartialOrder P] (h : Atomless P) :
    ¬ Sat (genTheory P {D | IsDense D}) := by
  rw [gen]
  rintro ⟨G, ⟨_, _, h3⟩, h4⟩
  obtain ⟨x, hx, hx'⟩ := h4 Gᶜ (by
    intro p
    obtain ⟨q, r, hq, hr, hn⟩ := h p
    by_cases hqG : q ∈ G
    · refine ⟨r, fun hrG => ?_, hr⟩
      obtain ⟨s, _, h5, h6⟩ := h3 q hqG r hrG
      exact hn ⟨s, h5, h6⟩
    · exact ⟨q, hqG, hq⟩)
  exact hx' hx

lemma fas (P : Type u) [PartialOrder P] (k : Cardinal.{u}) (h : FA k P) :
    SmallSat k (genTheory P {D | IsDense D}) := by
  intro T' hT' hc
  let F : Set P → Set (P × Bool) := fun D => {l | l.1 ∈ D ∧ l.2 = true}
  have hF : Function.Injective F := by
    intro D E hh
    ext x
    have := Set.ext_iff.1 hh (x, true)
    simpa [F] using this
  obtain ⟨v, hv⟩ := (gen P {D | IsDense D ∧ F D ∈ T'}).2 (h _ (fun D h => h.1)
    (lt_of_le_of_lt (mk_le_of_injective
      (f := fun D : {D | IsDense D ∧ F D ∈ T'} => (⟨F D.1, D.2.2⟩ : T'))
      (fun D E hh => Subtype.ext (hF (congrArg Subtype.val hh)))) hc))
  refine ⟨v, fun c hcT => hv c ?_⟩
  rcases hT' hcT with h1 | ⟨D, hD, rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨D, ⟨hD, hcT⟩, rfl⟩

end OMA_H_O

open Cardinal OMA.S_mo_74695 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_74695.main := by
  refine ⟨fun k hk => ⟨fun H => ⟨fun l hl => ?_, oneTP k hk H⟩, fun H => oneCC k hk H.1 H.2⟩,
    two, fun P _ => ⟨gen P, atl P, fun k hk hF => ⟨fas P k hF, fun hA hP H => ?_⟩⟩, fun P _ => ?_⟩
  · by_contra hn
    obtain ⟨V, T, _, h2, h3, h4⟩ := two k l (not_lt.1 hn)
    exact h4 (H V T (fun c hc => by rw [h2 c hc]; exact hl) h3)
  · exact atl P hA (H P _ (fun c _ => (mk_set_le c).trans_lt (prodBool hk hP)) (fas P k hF))
  · refine ⟨WithBot P, inferInstance, WithBot.coeOrderHom, fun D => (fun p : P => (p : WithBot P)) '' D ∪ {⊥},
      Set.univ, ⟨⟨⊥, trivial⟩, fun _ _ _ _ => trivial, fun p _ q _ => ⟨⊥, trivial, bot_le, bot_le⟩⟩,
      fun D => ⟨?_, ⟨⊥, trivial, Or.inr rfl⟩⟩⟩
    ext x
    simp [WithBot.coeOrderHom]

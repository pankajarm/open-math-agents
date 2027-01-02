import OMAStatements.S_mo_509742_c2
import Mathlib

namespace W4_mo_509742

open OMA.S_mo_509742_c2

variable {V : Type} [DecidableEq V]

def sw (a b : V) (s : Finset V) : Finset V := s.map (Equiv.swap a b).toEmbedding

theorem mem_sw (a b x : V) (s : Finset V) : x ∈ sw a b s ↔ Equiv.swap a b x ∈ s := by
  unfold sw
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

theorem sw_sw (a b : V) (s : Finset V) : sw a b (sw a b s) = s := by
  ext x; rw [mem_sw, mem_sw, Equiv.swap_apply_self]

theorem sw_fix {a b : V} {s : Finset V} (h : a ∈ s ↔ b ∈ s) : sw a b s = s := by
  ext x
  rw [mem_sw]
  by_cases h1 : x = a
  · subst h1; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases h2 : x = b
  · subst h2; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem sw_sub {a b : V} {s t : Finset V} : sw a b s ⊆ sw a b t ↔ s ⊆ t := by
  unfold sw; exact Finset.map_subset_map

theorem sw_comm (a b : V) (s : Finset V) : sw a b s = sw b a s := by
  unfold sw; rw [Equiv.swap_comm]

/-- the gap data -/
structure Gap (K : Set (Finset V)) (c : Finset (Finset V)) (r s : Finset V) (a b : V) : Prop where
  cx : IsComplex K
  sK : s ∈ K
  sc : s ∈ c
  rc : ∀ t ∈ c, t ⊆ r ∨ s ⊆ t
  rc' : ∀ t, (∀ k ∈ c, t ⊆ k ∨ k ⊆ t) → t ⊆ r ∨ r ⊆ t
  rs : r ⊆ s
  ne : a ≠ b
  as : a ∈ s
  bs : b ∈ s
  ar : a ∉ r
  br : b ∉ r

variable {K : Set (Finset V)} {c : Finset (Finset V)} {r s : Finset V} {a b : V}

theorem Gap.symm (G : Gap K c r s a b) : Gap K c r s b a :=
  ⟨G.cx, G.sK, G.sc, G.rc, G.rc', G.rs, G.ne.symm, G.bs, G.as, G.br, G.ar⟩

/-- a set strictly inside the gap is a link vertex -/
theorem Gap.mk' (G : Gap K c r s a b) {t : Finset V} (h1 : r ⊆ t) (h2 : t ⊆ s) (h3 : t ≠ s)
    (h4 : ¬ t ⊆ r) : t ∈ K ∧ t ∉ c ∧ ∀ k ∈ c, t ⊆ k ∨ k ⊆ t := by
  refine ⟨G.cx.2 s G.sK t ?_ h2, ?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; exact h4 (Finset.empty_subset _)
  · intro h
    rcases G.rc t h with h' | h'
    · exact h4 h'
    · exact h3 (Finset.Subset.antisymm h2 h')
  · intro k hk
    rcases G.rc k hk with h' | h'
    · right; exact h'.trans h1
    · left; exact h2.trans h'

theorem Gap.tri (G : Gap K c r s a b) (x : LinkVert K c) :
    x.1 ⊆ r ∨ s ⊆ x.1 ∨ (r ⊆ x.1 ∧ x.1 ⊆ s ∧ x.1 ≠ s) := by
  rcases G.rc' x.1 x.2.2.2 with h | h
  · exact Or.inl h
  · rcases x.2.2.2 s G.sc with h' | h'
    · by_cases e : x.1 = s
      · exact Or.inr (Or.inl e.ge)
      · exact Or.inr (Or.inr ⟨h, h', e⟩)
    · exact Or.inr (Or.inl h')

theorem Gap.sw_mem (G : Gap K c r s a b) (x : LinkVert K c) :
    sw a b x.1 ∈ K ∧ sw a b x.1 ∉ c ∧ ∀ k ∈ c, sw a b x.1 ⊆ k ∨ k ⊆ sw a b x.1 := by
  have hs : sw a b s = s := sw_fix ⟨fun _ => G.bs, fun _ => G.as⟩
  have hr : sw a b r = r := sw_fix ⟨fun h => absurd h G.ar, fun h => absurd h G.br⟩
  rcases G.tri x with h | h | ⟨h1, h2, h3⟩
  · rw [sw_fix ⟨fun q => absurd (h q) G.ar, fun q => absurd (h q) G.br⟩]; exact x.2
  · rw [sw_fix ⟨fun _ => h G.bs, fun _ => h G.as⟩]; exact x.2
  · by_cases h4 : x.1 ⊆ r
    · rw [sw_fix ⟨fun q => absurd (h4 q) G.ar, fun q => absurd (h4 q) G.br⟩]; exact x.2
    · apply G.mk'
      · rw [← hr]; exact sw_sub.mpr h1
      · rw [← hs]; exact sw_sub.mpr h2
      · intro e
        apply h3
        rw [← sw_sw a b x.1, e, hs]
      · intro e
        apply h4
        rw [← hr] at e
        exact sw_sub.mp e

def phi (G : Gap K c r s a b) : Equiv.Perm (LinkVert K c) where
  toFun x := ⟨sw a b x.1, G.sw_mem x⟩
  invFun x := ⟨sw a b x.1, G.sw_mem x⟩
  left_inv x := Subtype.ext (sw_sw a b x.1)
  right_inv x := Subtype.ext (sw_sw a b x.1)

theorem phi_symm (G : Gap K c r s a b) : phi G.symm = phi G := by
  ext1 x; exact Subtype.ext (sw_comm b a x.1)

/-- a link vertex comparable with a facet lies in it -/
theorem mem_of_comp {F : Set (LinkVert K c)} (hF : IsFacet F) (x : LinkVert K c)
    (h : ∀ y ∈ F, x.1 ⊆ y.1 ∨ y.1 ⊆ x.1) : x ∈ F := by
  have hc : IsChain (fun x y : LinkVert K c => x.1 ⊆ y.1) (insert x F) :=
    hF.1.insert (fun y hy _ => h y hy)
  have := hF.2 hc (Set.subset_insert _ _)
  rw [this]; exact Set.mem_insert _ _

theorem comp {F : Set (LinkVert K c)} (hF : IsFacet F) {x y : LinkVert K c} (hx : x ∈ F)
    (hy : y ∈ F) : x.1 ⊆ y.1 ∨ y.1 ⊆ x.1 := by
  by_cases e : x = y
  · subst e; exact Or.inl (Finset.Subset.refl _)
  · exact hF.1 hx hy e

theorem phi_facet (G : Gap K c r s a b) {F : Set (LinkVert K c)} (hF : IsFacet F) :
    IsFacet (phi G '' F) := by
  let e : (fun x y : LinkVert K c => x.1 ⊆ y.1) ≃r (fun x y : LinkVert K c => x.1 ⊆ y.1) :=
    ⟨phi G, sw_sub⟩
  exact hF.image e

/-- the next step above A -/
theorem next (G : Gap K c r s a b) {F : Set (LinkVert K c)} (hF : IsFacet F) {A : LinkVert K c}
    (hA : A ∈ F) (hr : r ⊆ A.1) (hs : A.1 ⊆ s) (hb : b ∉ A.1) :
    ∃ x, x ∉ A.1 ∧ insert x A.1 ⊆ s ∧ (x ≠ b → b ∉ insert x A.1) ∧
      (∀ t ∈ F, ¬ t.1 ⊆ A.1 → insert x A.1 ⊆ t.1) ∧
      (insert x A.1 = s ∨ ∃ N ∈ F, N.1 = insert x A.1) := by
  classical
  have hex : ∃ m, ∃ N : Finset V, N.card = m ∧ A.1 ⊆ N ∧ N ≠ A.1 ∧ N ⊆ s ∧
      (N = s ∨ ∃ t ∈ F, t.1 = N) :=
    ⟨_, s, rfl, hs, fun e => hb (e ▸ G.bs), Finset.Subset.refl _, Or.inl rfl⟩
  obtain ⟨N, hNm, hAN, hNA, hNs, hN⟩ := Nat.find_spec hex
  have hmin := fun m hm => Nat.find_min hex (m := m) hm
  have habove : ∀ t ∈ F, ¬ t.1 ⊆ A.1 → N ⊆ t.1 := by
    intro t ht hta
    have hAt : A.1 ⊆ t.1 := (comp hF ht hA).resolve_left hta
    have hcmp : t.1 ⊆ N ∨ N ⊆ t.1 := by
      rcases hN with e | ⟨u, hu, e⟩
      · rw [e]; exact t.2.2.2 s G.sc
      · rw [← e]; exact comp hF ht hu
    rcases hcmp with h | h
    · by_contra hnot
      have hlt : t.1.card < N.card := Finset.card_lt_card ⟨h, hnot⟩
      exact hmin t.1.card (by omega) ⟨t.1, rfl, hAt, fun e => hta e.le, h.trans hNs,
        Or.inr ⟨t, ht, rfl⟩⟩
    · exact h
  have hstep : ∀ x ∈ N, x ∉ A.1 → insert x A.1 = N := by
    intro x hxN hxA
    have hMN : insert x A.1 ⊆ N := Finset.insert_subset hxN hAN
    by_contra hne
    have hlt : (insert x A.1).card < N.card :=
      Finset.card_lt_card ⟨hMN, fun h => hne (Finset.Subset.antisymm hMN h)⟩
    have hMs : insert x A.1 ≠ s := by
      intro e
      rw [e] at hlt
      exact absurd (Finset.card_le_card hNs) (by omega)
    have hxr : x ∉ r := fun h => hxA (hr h)
    have hv := G.mk' (hr.trans (Finset.subset_insert x _)) (hMN.trans hNs) hMs
      (fun h => hxr (h (Finset.mem_insert_self _ _)))
    have hmem : (⟨_, hv⟩ : LinkVert K c) ∈ F := by
      apply mem_of_comp hF
      intro y hy
      by_cases hyA : y.1 ⊆ A.1
      · exact Or.inr (hyA.trans (Finset.subset_insert _ _))
      · exact Or.inl (hMN.trans (habove y hy hyA))
    exact hmin _ (by omega) ⟨_, rfl, Finset.subset_insert _ _,
      fun e => hxA (e ▸ Finset.mem_insert_self _ _), hMN.trans hNs, Or.inr ⟨_, hmem, rfl⟩⟩
  have hdone : ∀ x ∈ N, x ∉ A.1 → (x ≠ b → b ∉ insert x A.1) →
      ∃ x, x ∉ A.1 ∧ insert x A.1 ⊆ s ∧ (x ≠ b → b ∉ insert x A.1) ∧
      (∀ t ∈ F, ¬ t.1 ⊆ A.1 → insert x A.1 ⊆ t.1) ∧
      (insert x A.1 = s ∨ ∃ N ∈ F, N.1 = insert x A.1) := by
    intro x h1 h2 h3
    have e := hstep x h1 h2
    refine ⟨x, h2, by rw [e]; exact hNs, h3, by rw [e]; exact habove, by rw [e]; exact hN⟩
  by_cases hbN : b ∈ N
  · exact hdone b hbN hb (fun h => absurd rfl h)
  · obtain ⟨x, hx, hxA⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hAN, fun e => hNA e.symm⟩)
    exact hdone x hx hxA (fun _ h => hbN (hstep x hx hxA ▸ h))

/-- exchange of a with the next vertex x -/
theorem exch (G : Gap K c r s a b) {F : Set (LinkVert K c)} (hF : IsFacet F) {A : LinkVert K c}
    (hA : A ∈ F) (hr : r ⊆ A.1) (ha : a ∈ A.1)
    (hmin : ∀ t ∈ F, a ∈ t.1 → A.1 ⊆ t.1) {x : V} (hx : x ∉ A.1) (hxs : insert x A.1 ⊆ s)
    (hab : ∀ t ∈ F, ¬ t.1 ⊆ A.1 → insert x A.1 ⊆ t.1)
    (hN : insert x A.1 = s ∨ ∃ N ∈ F, N.1 = insert x A.1) :
    ∃ A' : LinkVert K c, A'.1 = insert x (A.1.erase a) ∧ A' ∉ F ∧
      IsFacet (insert A' (F \ {A})) := by
  have hax : a ≠ x := fun e => hx (e ▸ ha)
  have haA' : a ∉ insert x (A.1.erase a) := by simp [hax]
  have hP : r ⊆ A.1.erase a := Finset.subset_erase.mpr ⟨hr, G.ar⟩
  have hA's : insert x (A.1.erase a) ⊆ insert x A.1 :=
    Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  have hxr : x ∉ r := fun h => hx (hr h)
  have hv := G.mk' (t := insert x (A.1.erase a)) (hP.trans (Finset.subset_insert _ _))
    (hA's.trans hxs) (fun e => haA' (e ▸ G.as)) (fun h => hxr (h (Finset.mem_insert_self _ _)))
  have hnc : ∀ u : LinkVert K c, u.1 = insert x (A.1.erase a) → ¬ (A.1 ⊆ u.1 ∨ u.1 ⊆ A.1) := by
    intro u hu h
    rw [hu] at h
    rcases h with h | h
    · exact haA' (h ha)
    · exact hx (h (Finset.mem_insert_self _ _))
  refine ⟨⟨_, hv⟩, rfl, fun h => hnc _ rfl (comp hF hA h), ?_, ?_⟩
  · apply IsChain.insert (hF.1.mono Set.sdiff_subset)
    intro t ht _
    have htF : t ∈ F := ht.1
    by_cases h : t.1 ⊆ A.1
    · right
      have : a ∉ t.1 := fun h' =>
        ht.2 (Subtype.ext (Finset.Subset.antisymm h (hmin t htF h')))
      exact (Finset.subset_erase.mpr ⟨h, this⟩).trans (Finset.subset_insert _ _)
    · left; exact hA's.trans (hab t htF h)
  · intro H hH hsub
    refine Set.Subset.antisymm hsub ?_
    intro g hg
    have hcA' : g.1 ⊆ insert x (A.1.erase a) ∨ insert x (A.1.erase a) ⊆ g.1 := by
      have h1 : (⟨_, hv⟩ : LinkVert K c) ∈ H := hsub (Set.mem_insert _ _)
      by_cases e : g = ⟨_, hv⟩
      · left; rw [e]
      · exact hH hg h1 e
    have hcF : ∀ t ∈ F, t ≠ A → g.1 ⊆ t.1 ∨ t.1 ⊆ g.1 := by
      intro t ht hne
      by_cases e : g = t
      · left; rw [e]
      · exact hH hg (hsub (Set.mem_insert_of_mem _ ⟨ht, hne⟩)) e
    by_cases hgA : g = A
    · exfalso
      apply hnc ⟨_, hv⟩ rfl
      have := congrArg Subtype.val hgA
      change g.1 = A.1 at this
      change A.1 ⊆ insert x (A.1.erase a) ∨ insert x (A.1.erase a) ⊆ A.1
      generalize insert x (A.1.erase a) = B at hcA' ⊢
      rw [← this]; exact hcA'
    by_cases hgF : g ∈ F
    · exact Set.mem_insert_of_mem _ ⟨hgF, hgA⟩
    · left
      have hnA : ¬ (g.1 ⊆ A.1 ∨ A.1 ⊆ g.1) := by
        intro h
        apply hgF
        apply mem_of_comp hF
        intro y hy
        by_cases e : y = A
        · rw [e]; exact h
        · exact hcF y hy e
      push Not at hnA
      -- g lies below insert x A
      have hup : g.1 ⊆ insert x A.1 := by
        have : g.1 ⊆ insert x A.1 ∨ insert x A.1 ⊆ g.1 := by
          rcases hN with e | ⟨N, hNF, e⟩
          · rw [e]; exact g.2.2.2 s G.sc
          · rw [← e]
            apply hcF N hNF
            intro e'
            rw [e'] at e
            exact hx (e ▸ Finset.mem_insert_self _ _)
        rcases this with h | h
        · exact h
        · exact absurd ((Finset.subset_insert _ _).trans h) hnA.2
      have hxg : x ∈ g.1 := by
        by_contra h
        exact hnA.1 ((Finset.subset_insert_iff_of_notMem h).mp hup)
      have hlow : insert x (A.1.erase a) ⊆ g.1 := by
        rcases hcA' with h | h
        · -- use the set A minus a, which is in F or equal to r
          have hP' : A.1.erase a ⊆ g.1 := by
            by_cases hPr : A.1.erase a ⊆ r
            · rcases G.rc' g.1 g.2.2.2 with h' | h'
              · exact absurd (h' hxg) hxr
              · exact hPr.trans h'
            · have hAs : A.1 ⊆ s := (Finset.subset_insert _ _).trans hxs
              have hw := G.mk' (t := A.1.erase a) hP ((Finset.erase_subset _ _).trans hAs)
                (fun e => Finset.notMem_erase a A.1 (e ▸ G.as)) hPr
              have hwF : (⟨_, hw⟩ : LinkVert K c) ∈ F := by
                apply mem_of_comp hF
                intro y hy
                by_cases hya : a ∈ y.1
                · left; exact (Finset.erase_subset _ _).trans (hmin y hy hya)
                · right
                  rcases comp hF hy hA with h' | h'
                  · exact Finset.subset_erase.mpr ⟨h', hya⟩
                  · exact absurd (h' ha) hya
              have hwne : (⟨_, hw⟩ : LinkVert K c) ≠ A := by
                intro e
                have e' : A.1.erase a = A.1 := congrArg Subtype.val e
                exact Finset.notMem_erase a A.1 (e'.symm ▸ ha)
              rcases hcF _ hwF hwne with h' | h'
              · exact absurd (Finset.mem_of_mem_erase (h' hxg)) hx
              · exact h'
          exact Finset.insert_subset hxg hP'
        · exact h
      have hag : a ∉ g.1 := by
        intro h
        apply hnA.2
        intro y hy
        by_cases e : y = a
        · rw [e]; exact h
        · exact hlow (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hy⟩))
      apply Subtype.ext
      refine Finset.Subset.antisymm ?_ hlow
      intro y hy
      rcases Finset.mem_insert.mp (hup hy) with e | h
      · rw [e]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hag (e ▸ hy), h⟩)

theorem flip (G : Gap K c r s a b) {e : Set (LinkVert K c) → ℤ} (he : IsOrientation e) (m : ℕ) :
    ∀ (F : Set (LinkVert K c)) (_ : IsFacet F) (A : LinkVert K c), A ∈ F → a ∈ A.1 → b ∉ A.1 →
      (∀ t ∈ F, a ∈ t.1 → A.1 ⊆ t.1) → (s \ A.1).card ≤ m → e (phi G '' F) = -e F := by
  induction m with
  | zero =>
    intro F _ A _ _ hb _ hm
    exfalso
    have : b ∈ s \ A.1 := Finset.mem_sdiff.mpr ⟨G.bs, hb⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hm)] at this
    exact absurd this (Finset.notMem_empty _)
  | succ m ih =>
    intro F hF A hA ha hb hmin hm
    have hrA : r ⊆ A.1 ∧ A.1 ⊆ s := by
      rcases G.tri A with h | h | h
      · exact absurd (h ha) G.ar
      · exact absurd (h G.bs) hb
      · exact ⟨h.1, h.2.1⟩
    obtain ⟨x, hx, hxs, hxb, hab, hN⟩ := next G hF hA hrA.1 hrA.2 hb
    obtain ⟨A', hA', hA'F, hF'⟩ := exch G hF hA hrA.1 ha hmin hx hxs hab hN
    have hax : a ≠ x := fun e => hx (e ▸ ha)
    have e1 := he.2 F _ A A' hF hF' hA hA'F rfl
    have hfixsmall : ∀ t ∈ F, t ≠ A → ¬ insert x A.1 ⊆ t.1 → a ∉ t.1 ∧ x ∉ t.1 ∧ t.1 ⊆ A.1 := by
      intro t ht hne h
      have h1 : t.1 ⊆ A.1 := by
        by_contra h'
        exact h (hab t ht h')
      exact ⟨fun h' => hne (Subtype.ext (Finset.Subset.antisymm h1 (hmin t ht h'))),
        fun h' => hx (h1 h'), h1⟩
    by_cases hxe : x = b
    · subst hxe
      have : phi G '' F = insert A' (F \ {A}) := by
        have hfix : ∀ t ∈ F, t ≠ A → phi G t = t := by
          intro t ht hne
          apply Subtype.ext
          change sw a x t.1 = t.1
          apply sw_fix
          by_cases h : insert x A.1 ⊆ t.1
          · exact ⟨fun _ => h (Finset.mem_insert_self _ _),
              fun _ => h (Finset.mem_insert_of_mem ha)⟩
          · have := hfixsmall t ht hne h
            exact ⟨fun h' => absurd h' this.1, fun h' => absurd h' this.2.1⟩
        have hAA' : phi G A = A' := by
          apply Subtype.ext
          rw [hA']
          change sw a x A.1 = _
          ext y
          rw [mem_sw]
          by_cases h1 : y = a
          · subst h1; rw [Equiv.swap_apply_left]; simp [hax, hx]
          by_cases h2 : y = x
          · subst h2; rw [Equiv.swap_apply_right]; simp [ha]
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
        ext t
        constructor
        · rintro ⟨u, hu, rfl⟩
          by_cases h : u = A
          · subst h; left; exact hAA'
          · right; rw [hfix u hu h]; exact ⟨hu, h⟩
        · rintro (rfl | ⟨ht, hne⟩)
          · exact ⟨A, hA, hAA'⟩
          · exact ⟨t, ht, hfix t ht hne⟩
      rw [this, e1]
    · -- recursive case
      have hbN := hxb hxe
      have hNF : ∃ N ∈ F, N.1 = insert x A.1 :=
        hN.resolve_left (fun e => hbN (e ▸ G.bs))
      obtain ⟨N, hNF, hNe⟩ := hNF
      have hNA : N ≠ A := fun e => hx (e ▸ hNe ▸ Finset.mem_insert_self _ _)
      have ih' := ih _ hF' N (Set.mem_insert_of_mem _ ⟨hNF, hNA⟩)
        (by rw [hNe]; exact Finset.mem_insert_of_mem ha) (by rw [hNe]; exact hbN)
        (by
          rintro t (rfl | ⟨ht, hne⟩) hat
          · exfalso; rw [hA'] at hat; simp [hax] at hat
          · rw [hNe]
            by_contra h
            exact (hfixsmall t ht hne h).1 hat)
        (by
          have h1 : s \ N.1 ⊂ s \ A.1 := by
            refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
              (by rw [hNe]; exact Finset.subset_insert _ _), fun h => ?_⟩
            have h2 := h (Finset.mem_sdiff.mpr ⟨hxs (Finset.mem_insert_self _ _), hx⟩)
            exact (Finset.mem_sdiff.mp h2).2 (by rw [hNe]; exact Finset.mem_insert_self _ _)
          have := Finset.card_lt_card h1
          omega)
      have hset : phi G '' (insert A' (F \ {A})) =
          insert (phi G A') ((phi G '' F) \ {phi G A}) := by
        rw [Set.image_insert_eq, Set.image_sdiff (phi G).injective, Set.image_singleton]
      have e2 := he.2 (phi G '' F) _ (phi G A) (phi G A') (phi_facet G hF) (phi_facet G hF')
        ⟨A, hA, rfl⟩ (fun ⟨u, hu, h⟩ => hA'F ((phi G).injective h ▸ hu)) hset
      rw [ih', e1] at e2
      linarith

/-- start of the induction -/
theorem flip_all (G : Gap K c r s a b) {e : Set (LinkVert K c) → ℤ} (he : IsOrientation e)
    {F : Set (LinkVert K c)} (hF : IsFacet F) : e (phi G '' F) = -e F := by
  classical
  have start : ∀ {a b : V} (G : Gap K c r s a b), (∃ t ∈ F, a ∈ t.1 ∧ b ∉ t.1) →
      e (phi G '' F) = -e F := by
    intro a b G ⟨t, ht, hat, hbt⟩
    have hex : ∃ m, ∃ A ∈ F, A.1.card = m ∧ a ∈ A.1 := ⟨_, t, ht, rfl, hat⟩
    obtain ⟨A, hA, hAm, haA⟩ := Nat.find_spec hex
    have hmin : ∀ u ∈ F, a ∈ u.1 → A.1 ⊆ u.1 := by
      intro u hu hau
      rcases comp hF hA hu with h | h
      · exact h
      · have h1 := Nat.find_min' hex ⟨u, hu, rfl, hau⟩
        exact (Finset.eq_of_subset_of_card_le h (by omega)).ge
    exact flip G he _ F hF A hA haA (fun h => hbt (hmin t ht hat h)) hmin le_rfl
  by_cases h1 : ∃ t ∈ F, a ∈ t.1 ∧ b ∉ t.1
  · exact start G h1
  by_cases h2 : ∃ t ∈ F, b ∈ t.1 ∧ a ∉ t.1
  · rw [← phi_symm G]; exact start G.symm h2
  exfalso
  have hex : ∃ m, ∃ N : Finset V, N.card = m ∧ a ∈ N ∧ b ∈ N ∧ r ⊆ N ∧ N ⊆ s ∧
      (N = s ∨ ∃ t ∈ F, t.1 = N) :=
    ⟨_, s, rfl, G.as, G.bs, G.rs, Finset.Subset.refl _, Or.inl rfl⟩
  obtain ⟨N, hNm, haN, hbN, hrN, hNs, hN⟩ := Nat.find_spec hex
  have hv := G.mk' (t := N.erase a) (Finset.subset_erase.mpr ⟨hrN, G.ar⟩)
    ((Finset.erase_subset _ _).trans hNs) (fun e => Finset.notMem_erase a N (e ▸ G.as))
    (fun h => G.br (h (Finset.mem_erase.mpr ⟨G.ne.symm, hbN⟩)))
  apply h2
  refine ⟨⟨_, hv⟩, ?_, Finset.mem_erase.mpr ⟨G.ne.symm, hbN⟩, Finset.notMem_erase a N⟩
  apply mem_of_comp hF
  intro y hy
  have hcmp : y.1 ⊆ N ∨ N ⊆ y.1 := by
    rcases hN with e | ⟨u, hu, e⟩
    · rw [e]; exact y.2.2.2 s G.sc
    · rw [← e]; exact comp hF hy hu
  by_cases hya : a ∈ y.1
  · left
    have hyb : b ∈ y.1 := by
      by_contra h
      exact h1 ⟨y, hy, hya, h⟩
    rcases hcmp with h | h
    · have hry : r ⊆ y.1 := (G.rc' y.1 y.2.2.2).resolve_left (fun h => G.ar (h hya))
      have := Nat.find_min' hex ⟨y.1, rfl, hya, hyb, hry, h.trans hNs, Or.inr ⟨y, hy, rfl⟩⟩
      have := Finset.eq_of_subset_of_card_le h (by omega)
      rw [this]; exact Finset.erase_subset _ _
    · exact (Finset.erase_subset _ _).trans h
  · right
    rcases hcmp with h | h
    · exact Finset.subset_erase.mpr ⟨h, hya⟩
    · exact absurd (h haN) hya

theorem exists_gap (hK : IsComplex K) (hc : ∀ s ∈ c, s ∈ K)
    (hch : ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) (hs : ¬ Saturated c) :
    ∃ r s a b, Gap K c r s a b := by
  classical
  unfold Saturated at hs
  push Not at hs
  obtain ⟨s, hsc, h2, hno⟩ := hs
  -- r is the largest member of c strictly below s, or empty
  obtain ⟨r, hr, hrs, hr1, hr2⟩ : ∃ r : Finset V, r.card + 2 ≤ s.card ∧ r ⊆ s ∧
      (∀ t ∈ c, t ⊆ r ∨ s ⊆ t) ∧ (∀ t, (∀ k ∈ c, t ⊆ k ∨ k ⊆ t) → t ⊆ r ∨ r ⊆ t) := by
    by_cases hemp : (c.filter (fun t => t ⊂ s)).Nonempty
    · obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ Finset.card hemp
      obtain ⟨hrc, hrs⟩ := Finset.mem_filter.mp hr
      refine ⟨r, ?_, hrs.1, ?_, fun t ht => ht r hrc⟩
      · have h1 := Finset.card_lt_card hrs
        have h3 := hno r hrc hrs.1
        omega
      · intro t ht
        rcases hch t ht s hsc with h | h
        · by_cases e : t = s
          · right; rw [e]
          · left
            have h4 := hmax t (Finset.mem_filter.mpr
              ⟨ht, Finset.ssubset_iff_subset_ne.mpr ⟨h, e⟩⟩)
            rcases hch t ht r hrc with h5 | h5
            · exact h5
            · exact (Finset.eq_of_subset_of_card_le h5 h4).ge
        · exact Or.inr h
    · refine ⟨∅, by simpa using h2, Finset.empty_subset _, ?_, fun t _ => Or.inr (Finset.empty_subset _)⟩
      intro t ht
      right
      rcases hch t ht s hsc with h | h
      · by_cases e : t = s
        · rw [e]
        · exact absurd ⟨t, Finset.mem_filter.mpr
            ⟨ht, Finset.ssubset_iff_subset_ne.mpr ⟨h, e⟩⟩⟩ hemp
      · exact h
  have : 1 < (s \ r).card := by
    rw [Finset.card_sdiff_of_subset hrs]; omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp this
  rw [Finset.mem_sdiff] at ha hb
  exact ⟨r, s, a, b, hK, hc s hsc, hsc, hr1, hr2, hrs, hne, ha.1, hb.1, ha.2, hb.2⟩

end W4_mo_509742

theorem OMA.solution : type_of% @OMA.S_mo_509742_c2.main := by
  classical
  intro V K hK c hc hch hs
  obtain ⟨r, s, a, b, G⟩ := W4_mo_509742.exists_gap hK hc hch hs
  exact ⟨W4_mo_509742.phi G, fun x y => W4_mo_509742.sw_sub, fun x => Finset.card_map _,
    fun e he F hF => W4_mo_509742.flip_all G he hF⟩

import OMAStatements.S_mo_159481_c2
import Mathlib

open OMA.S_mo_159481_c2 Cardinal

namespace W4hLevy

private lemma up_inj {κ θ : Cardinal.{0}} (i : κ.ord.ToType ≤i θ.ord.ToType) :
    Function.Injective fun x : κ.ord.ToType × ℕ × κ.ord.ToType => (i x.1, x.2.1, i x.2.2) := by
  rintro ⟨a, n, b⟩ ⟨a', n', b'⟩ h
  simp only [Prod.mk.injEq] at h
  rw [i.injective h.1, h.2.1, i.injective h.2.2]

private lemma mem_pre {κ θ : Cardinal.{0}} (i : κ.ord.ToType ≤i θ.ord.ToType)
    (p : Finset (θ.ord.ToType × ℕ × θ.ord.ToType)) (a n b) :
    (a, n, b) ∈ p.preimage (fun x => (i x.1, x.2.1, i x.2.2)) (up_inj i).injOn ↔
      (i a, n, i b) ∈ p := by
  rw [Finset.mem_preimage]

/-- restriction of a condition to the smaller index set -/
private noncomputable def restr {κ θ : Cardinal.{0}} (i : κ.ord.ToType ≤i θ.ord.ToType)
    (p : Levy θ) : Levy κ :=
  ⟨p.1.preimage (fun x => (i x.1, x.2.1, i x.2.2)) (up_inj i).injOn,
    fun a n b b' h h' => i.injective
      (p.2.1 _ _ _ _ ((mem_pre i _ _ _ _).mp h) ((mem_pre i _ _ _ _).mp h')),
    fun a n b h => i.lt_iff_lt.mp (p.2.2 _ _ _ ((mem_pre i _ _ _ _).mp h))⟩

private lemma mem_restr {κ θ : Cardinal.{0}} (i : κ.ord.ToType ≤i θ.ord.ToType) (p : Levy θ)
    (a n b) : (a, n, b) ∈ (restr i p).1 ↔ (i a, n, i b) ∈ p.1 := mem_pre i _ _ _ _

private lemma restr_ext {κ θ : Cardinal.{0}} (i : κ.ord.ToType ≤i θ.ord.ToType) (r : Levy θ)
    (s : Levy κ) (hs : s ≤ restr i r) : ∃ r' ≤ r, restr i r' ≤ s := by
  classical
  let u := fun x : κ.ord.ToType × ℕ × κ.ord.ToType => (i x.1, x.2.1, i x.2.2)
  have hmem : ∀ a n b, (a, n, b) ∈ s.1.image u → ∃ a' b', (a', n, b') ∈ s.1 ∧ i a' = a ∧ i b' = b := by
    intro a n b h
    obtain ⟨⟨a', n', b'⟩, h1, h2⟩ := Finset.mem_image.mp h
    simp only [u, Prod.mk.injEq] at h2
    obtain ⟨h3, rfl, h4⟩ := h2
    exact ⟨a', b', h1, h3, h4⟩
  -- a value of r at a point of the smaller index set is already in s
  have hmix : ∀ a' n b b', (i a', n, b) ∈ r.1 → (a', n, b') ∈ s.1 → b = i b' := by
    intro a' n b b' h h'
    obtain ⟨b₀, rfl⟩ := i.mem_range_of_le (r.2.2 _ _ _ h).le
    rw [s.2.1 _ _ _ _ (hs ((mem_restr i r a' n b₀).mpr h)) h']
  refine ⟨⟨r.1 ∪ s.1.image u, ?_, ?_⟩, Finset.subset_union_left, ?_⟩
  · intro a n b b' h h'
    rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_union.mp h' with h' | h'
    · exact r.2.1 _ _ _ _ h h'
    · obtain ⟨a', c, h1, rfl, rfl⟩ := hmem _ _ _ h'
      exact hmix _ _ _ _ h h1
    · obtain ⟨a', c, h1, rfl, rfl⟩ := hmem _ _ _ h
      exact (hmix _ _ _ _ h' h1).symm
    · obtain ⟨a', c, h1, rfl, rfl⟩ := hmem _ _ _ h
      obtain ⟨a'', c', h2, h3, rfl⟩ := hmem _ _ _ h'
      rw [i.injective h3] at h2
      rw [s.2.1 _ _ _ _ h1 h2]
  · intro a n b h
    rcases Finset.mem_union.mp h with h | h
    · exact r.2.2 _ _ _ h
    · obtain ⟨a', c, h1, rfl, rfl⟩ := hmem _ _ _ h
      exact i.lt_iff_lt.mpr (s.2.2 _ _ _ h1)
  · rintro ⟨a, n, b⟩ h
    exact (mem_restr i _ a n b).mpr
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))

private lemma card_levy {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) : #(Levy κ) ≤ κ := by
  have : Infinite κ.ord.ToType := by
    rw [Cardinal.infinite_iff, mk_ord_toType]; exact h
  refine (Cardinal.mk_subtype_le _).trans ?_
  rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_prod, Cardinal.mk_prod]
  simp [Cardinal.aleph0_mul_eq h, Cardinal.mul_eq_self h]

/-- the condition `{(a, 0) ↦ b}` -/
private def single {θ : Cardinal.{0}} (a b : θ.ord.ToType) (h : b < a) : Levy θ :=
  ⟨{(a, 0, b)}, by
    intro a' n c c' h1 h2
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rw [h1.2.2, h2.2.2], by
    intro a' n c h1
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1
    rw [h1.1, h1.2.2]; exact h⟩

end W4hLevy

open W4hLevy in
theorem OMA.solution : type_of% @OMA.S_mo_159481_c2.main := by
  intro κ θ hκ hθ
  have hle : κ.ord ≤ θ.ord := Cardinal.ord_le_ord.mpr ((Order.le_succ κ).trans hθ.le)
  let i := Ordinal.initialSegToType hle
  refine ⟨⟨Sum.elim id (restr i), ?_, ?_⟩, ⟨Sum.inl, fun _ _ h => Sum.inl_le_inl_iff.mpr h, ?_⟩, ?_⟩
  · rintro (x | x) (y | y) h
    · exact Sum.inl_le_inl_iff.mp h
    · exact absurd h Sum.not_inl_le_inr
    · exact absurd h Sum.not_inr_le_inl
    · rintro ⟨a, n, b⟩ hm
      exact (mem_restr i x a n b).mpr (Sum.inr_le_inr_iff.mp h ((mem_restr i y a n b).mp hm))
  · rintro (r | r) s hs
    · exact ⟨Sum.inl s, Sum.inl_le_inl_iff.mpr hs, le_rfl⟩
    · obtain ⟨r', h1, h2⟩ := restr_ext i r s hs
      exact ⟨Sum.inr r', Sum.inr_le_inr_iff.mpr h1, h2⟩
  · rintro r (s | s) hs
    · exact ⟨s, Sum.inl_le_inl_iff.mp hs, le_rfl⟩
    · exact absurd hs Sum.not_inr_le_inl
  · rintro ⟨R, _, e, d, ⟨_, he, _⟩, ⟨hd, _, hdd⟩⟩
    let j := Ordinal.principalSegToType (Cardinal.ord_lt_ord.mpr hθ)
    let c : (Order.succ κ).ord.ToType → Levy θ := fun x => single j.top (j x) (j.lt_top x)
    choose g hg using fun x => hdd (e (Sum.inr (c x)))
    have hinj : Function.Injective g := by
      intro x y hxy
      obtain ⟨z, hz1, hz2⟩ := he _ _ ⟨d (g x), hg x, hxy ▸ hg y⟩
      rcases z with z | z
      · exact absurd hz1 Sum.not_inl_le_inr
      · have h1 := Sum.inr_le_inr_iff.mp hz1 (Finset.mem_singleton_self _)
        have h2 := Sum.inr_le_inr_iff.mp hz2 (Finset.mem_singleton_self _)
        exact j.injective (z.2.1 _ _ _ _ h1 h2)
    have h1 := Cardinal.mk_le_of_injective hinj
    rw [mk_ord_toType] at h1
    exact absurd (h1.trans (card_levy hκ)) (not_le.mpr (Order.lt_succ κ))

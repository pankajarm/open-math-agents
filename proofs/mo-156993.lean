import OMAStatements.S_mo_156993
import Mathlib

namespace OMA.W256
open Cardinal OMA.S_mo_156993 Classical

theorem out_nonempty {κ : Cardinal.{0}} (h : κ ≠ 0) : Nonempty κ.out := by
  rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]; exact h

noncomputable def single {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) (β : μ.out) : Coll κ μ :=
  ⟨fun x => if x = x0 then some β else none, by
    have : supp (fun x : κ.out => if x = x0 then some β else none) = {x0} := by
      ext x; by_cases hx : x = x0 <;> simp [supp, hx]
    rw [this, Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le hκ⟩

theorem single_le {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) (β β' : μ.out)
    (h : CollLE (single hκ x0 β) (single hκ x0 β')) : β = β' := by
  have := h x0 (by simp [single])
  simpa [single] using this

theorem disproof_aux (κ μ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (hμ : κ < μ) :
    ∃ P : Set (Coll κ μ), LtClosed κ (SubLE P) ∧ #P = μ ∧ ¬ ForcingEquiv (SubLE P) (@CollLE κ μ) := by
  have hκ0 : κ ≠ 0 := by
    intro h; rw [h] at hκ; exact Cardinal.aleph0_ne_zero (le_antisymm hκ zero_le)
  obtain ⟨x0⟩ := out_nonempty hκ0
  have hμ1 : 1 < #μ.out := by
    rw [Cardinal.mk_out]
    exact (Cardinal.one_lt_aleph0.trans_le hκ).trans hμ
  obtain ⟨β1, β2, hβ⟩ := Cardinal.one_lt_iff_nontrivial.1 hμ1 |>.exists_pair_ne
  let P : Set (Coll κ μ) := Set.range (single hκ x0)
  have hinj : Function.Injective (single (μ := μ) hκ x0) := by
    intro b b' h
    exact single_le hκ x0 b b' (by rw [h]; intro x _; rfl)
  -- in P, order implies equality
  have hPeq : ∀ a b : P, SubLE P a b → a = b := by
    rintro ⟨_, ⟨β, rfl⟩⟩ ⟨_, ⟨β', rfl⟩⟩ h
    have := single_le hκ x0 β β' h
    subst this; rfl
  have hrefl : ∀ a : P, SubLE P a a := fun a x _ => rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · intro C hC _
    by_cases hne : C.Nonempty
    · obtain ⟨c, hc⟩ := hne
      refine ⟨c, fun c' hc' => ?_⟩
      by_cases he : c = c'
      · subst he; exact hrefl c
      · rcases hC hc hc' he with h | h
        · exact h
        · have := hPeq _ _ h; subst this; exact hrefl _
    · exact ⟨⟨single hκ x0 β1, β1, rfl⟩, fun c hc => absurd ⟨c, hc⟩ hne⟩
  · show #(Set.range (single hκ x0)) = μ
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_out]
  · rintro ⟨R, rR, hRr, hRt, e, f, ⟨_, he2, he3⟩, ⟨hf1, hf2, hf3⟩⟩
    let a0 : P := ⟨single hκ x0 β1, β1, rfl⟩
    obtain ⟨q, hq⟩ := hf3 (e a0)
    -- a free point outside the support of q
    have hx : ∃ x, x ∉ supp q.1 := by
      by_contra hall
      push Not at hall
      have : supp q.1 = Set.univ := Set.eq_univ_of_forall hall
      have h2 := q.2
      rw [this, Cardinal.mk_univ, Cardinal.mk_out] at h2
      exact lt_irrefl _ h2
    obtain ⟨x, hx⟩ := hx
    have hxn : q.1 x = none := by simpa [supp] using hx
    let ext : μ.out → Coll κ μ := fun β => ⟨fun z => if z = x then some β else q.1 z, by
      have hsub : supp (fun z => if z = x then some β else q.1 z) ⊆ insert x (supp q.1) := by
        intro z hz
        by_cases hzx : z = x
        · exact Or.inl hzx
        · right; simpa [supp, hzx] using hz
      calc #(supp (fun z => if z = x then some β else q.1 z))
          ≤ #(insert x (supp q.1) : Set κ.out) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(supp q.1) + 1 := Cardinal.mk_insert_le
        _ < κ := Cardinal.add_lt_of_lt hκ q.2 (Cardinal.one_lt_aleph0.trans_le hκ)⟩
    have hextle : ∀ β, CollLE (ext β) q := by
      intro β z hz
      have : z ≠ x := by rintro rfl; exact hz hxn
      simp [ext, this]
    have hincomp : ¬ Compat (@CollLE κ μ) (ext β1) (ext β2) := by
      rintro ⟨r, hr1, hr2⟩
      have h1 := hr1 x (by simp [ext])
      have h2 := hr2 x (by simp [ext])
      simp [ext] at h1 h2
      exact hβ (Option.some.inj (h1.symm.trans h2))
    have key : ∀ β, rR (e a0) (f (ext β)) := by
      intro β
      obtain ⟨a1, ha1⟩ := he3 (f (ext β))
      have hle : rR (e a1) (e a0) := hRt ha1 (hRt (hf1 _ _ (hextle β)) hq)
      have hc : Compat (SubLE P) a1 a0 := by
        by_contra hnc
        exact he2 _ _ hnc ⟨e a1, hRr _, hle⟩
      obtain ⟨c, hc1, hc2⟩ := hc
      have e1 := hPeq _ _ hc1
      have e2 := hPeq _ _ hc2
      rw [← e2, e1]
      exact ha1
    exact hf2 _ _ hincomp ⟨e a0, key β1, key β2⟩

end OMA.W256

open Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) := by
  intro h
  obtain ⟨P, h1, h2, h3⟩ := OMA.W256.disproof_aux ℵ₀ (2 ^ ℵ₀) le_rfl (Cardinal.cantor _)
  exact h3 (h ℵ₀ (2 ^ ℵ₀) le_rfl Cardinal.isRegular_aleph0 (Cardinal.cantor _) P h1 h2)

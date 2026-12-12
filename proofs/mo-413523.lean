import OMAStatements.S_mo_413523
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_413523

theorem cube_aux : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
    Nonempty (P n i j ≃o (Fin (j.val - i.val - 1) → Bool)) := by
  intro n i j hij
  have hij' : i.val ≤ j.val := hij
  let g : Fin (j.val - i.val - 1) → Fin (n + 1) := fun t => ⟨i.val + 1 + t.val, by omega⟩
  have hg_inj : Function.Injective g := by
    intro a b h; simp only [g, Fin.mk.injEq] at h; ext; omega
  have hgi : ∀ t, g t ≠ i := by
    intro t h; have := congrArg Fin.val h; simp only [g] at this; omega
  have hgj : ∀ t, g t ≠ j := by
    intro t h; have := congrArg Fin.val h; simp only [g] at this; omega
  have key : ∀ I : P n i j, ∀ k ∈ I.1, k = i ∨ k = j ∨ ∃ t, g t = k := by
    intro I k hk
    obtain ⟨h1, h2⟩ := I.2.2.2 k hk
    have h1' : i.val ≤ k.val := h1
    have h2' : k.val ≤ j.val := h2
    by_cases a : k = i
    · exact Or.inl a
    by_cases b : k = j
    · exact Or.inr (Or.inl b)
    have a' : k.val ≠ i.val := fun h => a (Fin.ext h)
    have b' : k.val ≠ j.val := fun h => b (Fin.ext h)
    refine Or.inr (Or.inr ⟨⟨k.val - i.val - 1, by omega⟩, ?_⟩)
    ext; simp only [g]; omega
  let toF : P n i j → (Fin (j.val - i.val - 1) → Bool) := fun I t => decide (g t ∈ I.1)
  let invF : (Fin (j.val - i.val - 1) → Bool) → P n i j := fun b =>
    ⟨insert i (insert j ((Finset.univ.filter (fun t => b t = true)).image g)), by
      refine ⟨by simp, by simp, ?_⟩
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hk
      rcases hk with rfl | rfl | ⟨t, _, rfl⟩
      · exact ⟨le_refl _, hij⟩
      · exact ⟨hij, le_refl _⟩
      · constructor
        · show i.val ≤ i.val + 1 + t.val; omega
        · show i.val + 1 + t.val ≤ j.val; have := t.isLt; omega⟩
  let e : P n i j ≃ (Fin (j.val - i.val - 1) → Bool) :=
    { toFun := toF
      invFun := invF
      left_inv := by
        intro I
        apply Subtype.ext
        ext k
        simp only [invF, toF, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq]
        constructor
        · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
          · exact I.2.1
          · exact I.2.2.1
          · exact ht
        · intro hk
          rcases key I k hk with h | h | ⟨t, rfl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨t, hk, rfl⟩)
      right_inv := by
        intro b
        funext t
        simp only [invF, toF, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, hgi t, hgj t, false_or]
        cases hb : b t
        · simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro s hs hst
          rw [hg_inj hst] at hs
          simp [hs] at hb
        · simp only [decide_eq_true_eq]
          exact ⟨t, hb, rfl⟩ }
  refine ⟨⟨e, ?_⟩⟩
  intro I J
  show toF I ≤ toF J ↔ I ≤ J
  constructor
  · intro h k hk
    rcases key I k hk with rfl | rfl | ⟨t, rfl⟩
    · exact J.2.1
    · exact J.2.2.1
    · have := h t
      simp only [toF] at this
      have h1 : decide (g t ∈ I.1) = true := by simpa using hk
      rw [h1] at this
      simpa using (Bool.eq_true_of_true_le this)
  · intro h t
    simp only [toF]
    by_cases ht : g t ∈ I.1
    · have : g t ∈ J.1 := h ht
      simp [ht, this]
    · simp [ht]

end OMA.S_mo_413523

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := OMA.S_mo_413523.cube_aux

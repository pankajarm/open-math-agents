import OMAStatements.S_mo_433157
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198w7A

/-- end-extension relation -/
def EndExt {A : Type*} [Lattice A] (S T : Set A) : Prop :=
  S ⊆ T ∧ ∀ t ∈ T, t ∉ S → ∀ s ∈ S, s ≤ t

lemma endExt_trans {A : Type*} [Lattice A] {S T V : Set A}
    (h1 : EndExt S T) (h2 : EndExt T V) : EndExt S V := by
  refine ⟨h1.1.trans h2.1, fun t ht htS s hs => ?_⟩
  by_cases htT : t ∈ T
  · exact h1.2 t htT htS s hs
  · exact h2.2 t ht htT s (h1.1 hs)

lemma exists_wo {A : Type*} [Lattice A] (hA : ¬ ∃ t : A, ∀ x : A, x ≤ t) :
    ∃ W : Set A, IsChain (· ≤ ·) W ∧ W.IsWF ∧ ∀ a : A, ¬ ∀ w ∈ W, w ≤ a := by
  let X := {S : Set A // IsChain (· ≤ ·) S ∧ S.IsWF}
  let r : X → X → Prop := fun S T => EndExt S.1 T.1
  have key : ∀ c : Set X, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    let U : Set A := ⋃ S ∈ c, S.1
    have cmp : ∀ S ∈ c, ∀ T ∈ c, r S T ∨ r T S := by
      intro S hS T hT
      by_cases h : S = T
      · subst h; left; exact ⟨subset_rfl, fun t ht htS => absurd ht htS⟩
      · exact hc hS hT h
    have hU1 : IsChain (· ≤ ·) U := by
      intro x hx y hy hxy
      simp only [U, Set.mem_iUnion] at hx hy
      obtain ⟨S, hS, hxS⟩ := hx
      obtain ⟨T, hT, hyT⟩ := hy
      rcases cmp S hS T hT with h | h
      · exact T.2.1 (h.1 hxS) hyT hxy
      · exact S.2.1 hxS (h.1 hyT) hxy
    have hU2 : U.IsWF := by
      rw [Set.isWF_iff_no_descending_seq]
      intro f hf hfU
      have h0 := hfU 0
      simp only [U, Set.mem_iUnion] at h0
      obtain ⟨S, hS, h0S⟩ := h0
      have hall : ∀ n, f n ∈ S.1 := by
        intro n
        have hn := hfU n
        simp only [U, Set.mem_iUnion] at hn
        obtain ⟨T, hT, hnT⟩ := hn
        rcases cmp S hS T hT with h | h
        · by_contra hns
          have hle := h.2 _ hnT hns _ h0S
          rcases Nat.eq_zero_or_pos n with hn0 | hn0
          · subst hn0; exact hns h0S
          · exact absurd hle (not_le_of_gt (hf hn0))
        · exact h.1 hnT
      exact (Set.isWF_iff_no_descending_seq.mp S.2.2) f hf hall
    refine ⟨⟨U, hU1, hU2⟩, fun S hS => ⟨fun x hx => ?_, fun t ht htS s hs => ?_⟩⟩
    · simp only [U, Set.mem_iUnion]; exact ⟨S, hS, hx⟩
    · simp only [U, Set.mem_iUnion] at ht
      obtain ⟨T, hT, htT⟩ := ht
      rcases cmp S hS T hT with h | h
      · exact h.2 t htT htS s hs
      · exact absurd (h.1 htT) htS
  obtain ⟨M, hM⟩ := exists_maximal_of_chains_bounded key
    (fun {a b c} h1 h2 => endExt_trans h1 h2)
  refine ⟨M.1, M.2.1, M.2.2, fun a ha => ?_⟩
  push Not at hA
  obtain ⟨x, hx⟩ := hA a
  have hlt : ∀ w ∈ M.1, w ≤ a ⊔ x := fun w hw => (ha w hw).trans le_sup_left
  have hne : a ⊔ x ∉ M.1 := by
    intro h
    exact hx ((le_sup_right).trans (ha _ h))
  let T : X := ⟨insert (a ⊔ x) M.1, by
    refine ⟨M.2.1.insert fun b hb _ => Or.inr (hlt b hb), ?_⟩
    exact (Set.isWF_singleton (a := a ⊔ x)).union M.2.2 |>.mono (by
      intro y hy; rcases hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr hy)⟩
  have h1 : r M T := ⟨Set.subset_insert _ _, fun t ht htM s hs => by
    rcases ht with rfl | ht
    · exact hlt s hs
    · exact absurd ht htM⟩
  exact hne ((hM T h1).1 (Set.mem_insert _ _))

end OMA.X198w7A

theorem OMA.solution : type_of% @OMA.S_mo_433157.main :=
  fun _ _ hA => OMA.X198w7A.exists_wo hA

import OMAStatements.S_mo_185090_c2
import Mathlib

namespace W4a185090

open OMA.S_mo_185090_c2

/-- The reference colouring by quadrants. -/
def c0 (p : Cell) : Fin 4 :=
  if p.1.val < 3 then (if p.2.val < 3 then 0 else 1) else (if p.2.val < 3 then 2 else 3)

def rep (a : Fin 4) : Cell := if a = 0 then (0, 0) else if a = 1 then (0, 3) else if a = 2 then (3, 0) else (3, 3)

theorem c0_rep : ∀ a, c0 (rep a) = a := by decide

theorem same_rep (p : Cell) : SameQuadrant p (rep (c0 p)) := by
  unfold SameQuadrant c0 rep
  split_ifs <;> simp_all

theorem c0_card : ∀ a, (Finset.univ.filter fun p => c0 p = a).card = 9 := by decide

/-- The total permutation of a word. -/
def word : List (Fin 4 × Fin 6) → Equiv.Perm Cell
  | [] => 1
  | m :: w => (slide m.1 m.2).symm * word w

theorem play_eq (w : List (Fin 4 × Fin 6)) : ∀ c, play c w = c ∘ word w := by
  induction w with
  | nil => intro c; rfl
  | cons m w ih =>
    intro c
    change play (c ∘ (slide m.1 m.2).symm) w = _
    rw [ih]
    rfl

theorem slide_zero : (slide 0 0).symm = 1 := by
  ext p : 1
  rw [Equiv.Perm.one_apply, Equiv.symm_apply_eq]
  change p = slideFun 0 0 p
  unfold slideFun
  split_ifs <;> simp

theorem word_pad (k : ℕ) (w : List (Fin 4 × Fin 6)) : word (w ++ List.replicate k (0, 0)) = word w := by
  induction w with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change (slide 0 0).symm * word ([] ++ List.replicate k (0, 0)) = _
      rw [ih, slide_zero, one_mul]
  | cons m w ih =>
    change (slide m.1 m.2).symm * word (w ++ List.replicate k (0, 0)) = (slide m.1 m.2).symm * word w
    rw [ih]

/-- The index set: words of length 13 and a naming of the four colours. -/
abbrev Idx := List.Vector (Fin 4 × Fin 6) 13 × Equiv.Perm (Fin 4)

theorem exists_idx (π : Equiv.Perm Cell)
    (h : ∃ w : List (Fin 4 × Fin 6), w.length ≤ 13 ∧ Solved (play (c0 ∘ π) w)) :
    ∃ x : Idx, c0 ∘ π ∘ word x.1.1 = x.2 ∘ c0 := by
  obtain ⟨w, hw, hs⟩ := h
  rw [play_eq] at hs
  let τ : Fin 4 → Fin 4 := fun a => (c0 ∘ π ∘ word w) (rep a)
  have hτ : c0 ∘ π ∘ word w = τ ∘ c0 := funext fun p => hs _ _ (same_rep p)
  have hsurj : Function.Surjective τ := by
    intro a
    refine ⟨c0 ((π * word w).symm (rep a)), ?_⟩
    have := congrFun hτ ((π * word w).symm (rep a))
    rw [Function.comp_apply (f := τ)] at this
    rw [← this]
    change c0 ((π * word w) ((π * word w).symm (rep a))) = a
    rw [Equiv.apply_symm_apply, c0_rep]
  refine ⟨⟨⟨w ++ List.replicate (13 - w.length) (0, 0), by simp; omega⟩,
    Equiv.ofBijective τ (Finite.injective_iff_bijective.mp (Finite.injective_iff_surjective.mpr hsurj))⟩, ?_⟩
  change c0 ∘ π ∘ word (w ++ List.replicate (13 - w.length) (0, 0)) = τ ∘ c0
  rw [word_pad, hτ]

theorem fibre (x : Idx) :
    Fintype.card {π : Equiv.Perm Cell // c0 ∘ π ∘ word x.1.1 = x.2 ∘ c0} ≤ (Nat.factorial 9) ^ 4 := by
  have hst : Fintype.card {g : Equiv.Perm Cell // c0 ∘ g = c0} = (Nat.factorial 9) ^ 4 := by
    rw [DomMulAct.stabilizer_card]
    have : ∀ a, Fintype.card {p // c0 p = a} = 9 := fun a => by
      rw [Fintype.card_subtype, c0_card]
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hst]
  by_cases hne : Nonempty {π : Equiv.Perm Cell // c0 ∘ π ∘ word x.1.1 = x.2 ∘ c0}
  · obtain ⟨π0, h0⟩ := hne
    refine Fintype.card_le_of_injective (fun π => ⟨π.1 * π0⁻¹, ?_⟩) ?_
    · have h := π.2.trans h0.symm
      funext p
      have := congrFun h ((word x.1.1)⁻¹ (π0⁻¹ p))
      simpa using this
    · intro a b hab
      exact Subtype.ext (mul_right_cancel (Subtype.ext_iff.mp hab))
  · rw [not_nonempty_iff] at hne
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

end W4a185090

open W4a185090 OMA.S_mo_185090_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_185090_c2.main := by
  classical
  by_contra hcon
  push Not at hcon
  have hall : ∀ π : Equiv.Perm Cell, ∃ x : Idx, c0 ∘ π ∘ word x.1.1 = x.2 ∘ c0 := by
    intro π
    refine exists_idx π (hcon (c0 ∘ π) fun a => ?_)
    rw [← c0_card a]
    refine Finset.card_bij (fun p _ => π p) ?_ ?_ ?_
    · intro p hp; simpa using hp
    · intro p _ q _ h; exact π.injective h
    · intro p hp; exact ⟨π.symm p, by simpa using hp, by simp⟩
  choose f hf using hall
  have hle := Finset.card_le_mul_card_image (f := f) (Finset.univ : Finset (Equiv.Perm Cell))
    ((Nat.factorial 9) ^ 4) (by
      intro x _
      refine le_trans ?_ (fibre x)
      rw [Fintype.card_subtype]
      refine Finset.card_le_card fun π hπ => ?_
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, hπ.2 ▸ hf π⟩)
  have h2 : (Finset.univ.image f).card ≤ 24 ^ 13 * 24 := by
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, card_vector, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl
  have h3 : Nat.factorial 36 ≤ (Nat.factorial 9) ^ 4 * (24 ^ 13 * 24) := by
    have h36 : (Finset.univ : Finset (Equiv.Perm Cell)).card = Nat.factorial 36 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]
    rw [← h36]
    exact hle.trans (Nat.mul_le_mul_left _ h2)
  norm_num [Nat.factorial] at h3

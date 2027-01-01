import OMAStatements.S_arxiv_2005_09719_c2
import Mathlib

namespace WD04Twin

open OMA.S_arxiv_2005_09719_c2

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

theorem swap_mono (x y : P) (hlo : ∀ z, z < x ↔ z < y) (hup : ∀ z, x < z ↔ y < z)
    (f : P ≃ Fin (Fintype.card P)) (hf : ∀ a b : P, a < b → f a < f b) :
    ∀ a b : P, a < b → ((Equiv.swap x y).trans f) a < ((Equiv.swap x y).trans f) b := by
  intro a b hab
  simp only [Equiv.trans_apply]
  apply hf
  have hxy : ¬ x < y := fun h => lt_irrefl y ((hup y).1 h)
  have hyx : ¬ y < x := fun h => lt_irrefl x ((hup x).2 h)
  rcases eq_or_ne a x with rfl | hax
  · rcases eq_or_ne b y with rfl | hby
    · exact absurd hab hxy
    · have hbx : b ≠ a := (ne_of_lt hab).symm
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby]
      exact (hup b).1 hab
  · rcases eq_or_ne a y with rfl | hay
    · rcases eq_or_ne b x with rfl | hbx
      · exact absurd hab hyx
      · have hby : b ≠ a := (ne_of_lt hab).symm
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby]
        exact (hup b).2 hab
    · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
      rcases eq_or_ne b x with rfl | hbx
      · rw [Equiv.swap_apply_left]; exact (hlo a).1 hab
      · rcases eq_or_ne b y with rfl | hby
        · rw [Equiv.swap_apply_right]; exact (hlo a).2 hab
        · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]; exact hab

theorem mem_linExt (f : P ≃ Fin (Fintype.card P)) :
    f ∈ linExt P ↔ ∀ a b : P, a < b → f a < f b := by
  classical
  unfold linExt
  simp

theorem mem_before (x y : P) (f : P ≃ Fin (Fintype.card P)) :
    f ∈ before x y ↔ (∀ a b : P, a < b → f a < f b) ∧ f x < f y := by
  classical
  unfold before
  rw [Finset.mem_filter, mem_linExt]

theorem card_eq (x y : P) (hlo : ∀ z, z < x ↔ z < y) (hup : ∀ z, x < z ↔ y < z) :
    (before x y).card = (before y x).card := by
  classical
  refine Finset.card_bij' (fun f _ => (Equiv.swap x y).trans f)
    (fun f _ => (Equiv.swap x y).trans f) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_before] at hf ⊢
    refine ⟨swap_mono x y hlo hup f hf.1, ?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hf.2
  · intro f hf
    rw [mem_before] at hf ⊢
    refine ⟨swap_mono x y hlo hup f hf.1, ?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hf.2
  · intro f _
    ext a
    simp
  · intro f _
    ext a
    simp

theorem card_add (x y : P) (hne : x ≠ y) :
    (before x y).card + (before y x).card = (linExt P).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext f
    rw [Finset.mem_union, mem_before, mem_before, mem_linExt]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      have hfne : f x ≠ f y := fun e => hne (f.injective e)
      rcases lt_or_gt_of_ne hfne with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [Finset.disjoint_left]
    intro f h1 h2
    rw [mem_before] at h1 h2
    exact lt_asymm h1.2 h2.2

end WD04Twin

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09719_c2.main := by
  intro P _ _ _ x y hne hlo hup
  have h1 := WD04Twin.card_eq x y hlo hup
  have h2 := WD04Twin.card_add x y hne
  refine ⟨h1, ?_, ?_, ?_⟩ <;> omega

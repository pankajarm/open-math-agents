import OMAStatements.S_mo_339034_c2
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

open OMA.S_mo_339034_c2 Finset

private theorem cell_iff (p : Box) (l : Nat) (t : List Box) :
    p ∈ cells l t ↔ ∃ b ∈ t, p ∈ slab l b := by
  induction t with
  | nil => simp [cells]
  | cons b t ih => simp [cells, ih]

private theorem split_slab (b : Box) (l : Nat) (t : List Box) (h : nested (b::t)) :
    cells l (b::t) = slab l b ∪ cells (max l b.1) t := by
  ext p
  rw [cells, mem_union, mem_union, cell_iff, cell_iff]
  constructor
  · rintro (hp | ⟨c,hc,hp⟩)
    · exact Or.inl hp
    obtain ⟨hy,hz,hw⟩ := h.1 c hc
    by_cases he : p.1 < b.1
    · left
      simp only [slab,product_eq_sprod,mem_product,mem_Ico,mem_range] at hp ⊢
      omega
    · right
      refine ⟨c,hc,?_⟩
      simp only [slab,product_eq_sprod,mem_product,mem_Ico,mem_range] at hp ⊢
      omega
  · rintro (hp | ⟨c,hc,hp⟩)
    · exact Or.inl hp
    right
    refine ⟨c,hc,?_⟩
    simp only [slab,product_eq_sprod,mem_product,mem_Ico,mem_range] at hp ⊢
    omega

private theorem apart (b : Box) (l : Nat) (t : List Box) :
    Disjoint (slab l b) (cells (max l b.1) t) := by
  rw [disjoint_left]
  intro p hp ht
  obtain ⟨c,_,hc⟩ := (cell_iff _ _ _).mp ht
  simp only [slab,product_eq_sprod,mem_product,mem_Ico] at hp hc
  omega

theorem OMA.solution : type_of% @OMA.S_mo_339034_c2.main := by
  intro bs h
  suffices ∀ l, sweep l bs = (cells l bs).card from this 0
  induction bs with
  | nil => simp [sweep,cells]
  | cons b t ih =>
    intro l
    rw [sweep,split_slab b l t h,card_union_of_disjoint (apart _ _ _),ih h.2]
    simp [slab,card_product]

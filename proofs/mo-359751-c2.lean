import OMAStatements.S_mo_359751_c2
import Mathlib.Algebra.Order.Ring.Basic

open Finset Function OMA.S_mo_359751_c2

theorem OMA.solution : type_of% @OMA.S_mo_359751_c2.main := by
  intro C _ apart L φ K N a pos bound cap inj one dist small
  let o := fun i : ℕ => φ^[i] a
  have grow (i : ℕ) : L (o i) ≤ K^i * L a := by
    induction i with
    | zero => simp [o]
    | succ i ih =>
      have next : o (i+1) = φ (o i) := iterate_succ_apply' φ i a
      rw [next, pow_succ', mul_assoc]
      exact (dist _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans one))
  have short (i : ℕ) (hi : i ≤ N) : L (o i) < 1 :=
    (grow i).trans_lt ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one hi) (pos a).le).trans_lt small)
  have disj (S : Finset C) (h : ∀ x ∈ S, L x < 1) : compatible apart S := by
    intro x hx y hy ne
    by_contra bad
    exact (bound x y ne bad).not_gt
      ((mul_lt_mul_of_pos_right (h x hx) (pos y)).trans_le
        ((one_mul _).le.trans (h y hy).le))
  have cc : ((range (N+1)).image o).card < (range (N+1)).card := by
    rw [card_range]
    apply Nat.lt_succ_of_le
    apply cap
    apply disj
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact short i (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt cc
  have ret (u v : ℕ) (lt : u < v) (hv : v ∈ range (N+1)) (e : o u = o v) :
      ∃ p, 0 < p ∧ p ≤ N ∧ φ^[p] a = a := by
    rw [mem_range] at hv
    refine ⟨v-u, by omega, by omega, (inj.iterate u) ?_⟩
    rw [← iterate_add_apply, Nat.add_sub_of_le lt.le]
    exact e.symm
  have orbit : ∃ p, 0 < p ∧ p ≤ N ∧ φ^[p] a = a := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ret i j h hj eq
    · exact ret j i h hi eq.symm
  obtain ⟨p,hp,pN,ha⟩ := orbit
  let S := (range p).image o
  have init : a ∈ S := mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩
  have all : ∀ x ∈ S, L x < 1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact short i ((mem_range.mp hi).le.trans pN)
  refine ⟨p,hp,pN,ha,S,init,disj S all,?_,all⟩
  apply eq_of_subset_of_card_le _ (card_image_of_injective S inj).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [show φ (o i) = o (i+1) from (iterate_succ_apply' φ i a).symm]
  rw [mem_range] at hi
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with r|r
  · rw [show i + 1 = p from r, show o p = a from ha]
    exact init
  · exact mem_image.mpr ⟨_,mem_range.mpr r,rfl⟩

import OMAStatements.S_mo_366526_c2
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open OMA.S_mo_366526_c2

namespace CubePaths

variable {I : Type} [DecidableEq I] (K : Type) [Field K]

private lemma expose (i : I) (n : ℕ) (w : List I) :
    n ≤ w.count i ↔ ∃ v, w.Perm (List.replicate n i ++ v) := by
  constructor
  · induction n generalizing w with
    | zero => exact fun _ => ⟨w,by simp⟩
    | succ n ih =>
      intro h
      have hi : i ∈ w := List.count_pos_iff.mp (by omega)
      have hp := List.perm_cons_erase hi
      have he := hp.count_eq i
      simp at he
      obtain ⟨v,hv⟩ := ih (w.erase i) (by simp; omega)
      exact ⟨v,by rw [List.replicate_succ,List.cons_append]; exact hp.trans (hv.cons i)⟩
  · rintro ⟨v,hv⟩
    rw [hv.count_eq i,List.count_append]
    simp

private lemma deadFalse (n : ℕ) : walk K false (n+2) = 0 := by
  rw [walk,walk,← Matrix.mul_assoc,Matrix.single_mul_single_of_ne _ _ _ _ (by decide),zero_mul]

private lemma deadTrue (n : ℕ) : walk K true (n+3) = 0 := by
  rw [walk,deadFalse,mul_zero]

private lemma dead (b : Bool) (n : ℕ) (h : limit b ≤ n) : walk K b n = 0 := by
  cases b
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,Nat.add_comm]
    exact deadFalse K k
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,Nat.add_comm]
    exact deadTrue K k

private def row (b : Bool) : Fin 3 := if b then 1 else 0
private def col : Bool → ℕ → Fin 3
  | false, 0 => 0
  | false, _+1 => 2
  | true, 0 => 1
  | true, 1 => 0
  | true, _+2 => 2

set_option maxHeartbeats 500000 in
private lemma probe (b d : Bool) (n k : ℕ) (hk : k < limit d) :
    walk K b n (row d) (col d k) = if b = d ∧ n = k then 1 else 0 := by
  by_cases h : limit b ≤ n
  · have he : ¬(b = d ∧ n = k) := by
      rintro ⟨rfl,rfl⟩
      omega
    rw [dead K b n h,if_neg he]; rfl
  have hn : n = 0 ∨ n = 1 ∨ n = 2 := by cases b <;> simp [limit] at h <;> omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by cases d <;> simp [limit] at hk <;> omega
  rcases hn with rfl|rfl|rfl <;> rcases hk' with rfl|rfl|rfl <;>
    cases b <;> cases d <;>
    simp [limit,walk,row,col,Matrix.single_apply,Matrix.mul_apply] at *

variable [Fintype I]
private def key (x : I → Bool) (w : List I) : (I → Bool) × (I → ℕ) :=
  (x,fun i => w.count i)

omit [Fintype I] in
private lemma same (x y : I → Bool) (w u : List I) :
    key x w = key y u ↔ x = y ∧ w.Perm u := by
  rw [List.perm_iff_count]
  simp only [key,Prod.mk.injEq,funext_iff]

private lemma observe (x y : I → Bool) (w u : List I) (hy : live y u) :
    entry K x w (fun i => row (y i)) (fun i => col (y i) (u.count i)) =
      if x = y ∧ w.Perm u then 1 else 0 := by
  classical
  rw [entry]
  by_cases he : x = y ∧ w.Perm u
  · rw [if_pos he]
    apply Finset.prod_eq_one
    intro i _
    exact (probe K _ _ _ _ (hy i)).trans
      (if_pos ⟨congrFun he.1 i,he.2.count_eq i⟩)
  · rw [if_neg he]
    have h : ∃ i, ¬(x i = y i ∧ w.count i = u.count i) := by
      by_contra! h
      exact he ⟨funext fun i => (h i).1,List.perm_iff_count.mpr fun i => (h i).2⟩
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      ((probe K _ _ _ _ (hy i)).trans (if_neg hi))

end CubePaths
open CubePaths

theorem OMA.solution : type_of% @OMA.S_mo_366526_c2.main := by
  classical
  intro K I J _ _ _ _ x w c
  constructor
  · intro y u
    unfold live
    push Not
    simp_rw [expose]
  constructor
  · intro h y u hy
    have e := h (fun i => row (y i)) (fun i => col (y i) (u.count i))
    simpa only [observe K _ y _ u hy,mul_ite,mul_one,mul_zero] using e
  intro h a b
  let f (j : J) := key (x j) (w j)
  have hf : ∀ j ∈ Finset.univ, f j ∈ Finset.univ.image f :=
    fun j hj => Finset.mem_image_of_mem f hj
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  have val : (∑ k ∈ Finset.univ with f k = f j, c k * entry K (x k) (w k) a b) =
      (∑ k ∈ Finset.univ with f k = f j, c k) * entry K (x j) (w j) a b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hx,hw⟩ := (same _ _ _ _).mp (Finset.mem_filter.mp hk).2
    rw [hx,entry,entry]
    simp_rw [hw.count_eq]
  rw [val]
  by_cases hl : live (x j) (w j)
  · have e := h (x j) (w j) hl
    rw [Finset.sum_filter]
    simp_rw [f,same,e,zero_mul]
  · unfold live at hl
    push Not at hl
    obtain ⟨i,hi⟩ := hl
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [dead K _ _ hi]
    rfl

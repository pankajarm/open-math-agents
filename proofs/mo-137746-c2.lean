import OMAStatements.S_mo_137746_c2
import Mathlib.Data.List.Basic

open OMA.S_mo_137746_c2 OMA.S_mo_137746_c2.Disk

namespace PolygonGlue

variable {A : Type}

private def fan (x : A) : List A → Disk A
  | [] => edge x
  | y :: ys => tri (edge x) (fan y ys)

private lemma joinFan (x y : A) (xs ys : List A) :
    Flips (tri (fan x xs) (fan y ys)) (fan x (xs ++ y :: ys)) := by
  induction xs generalizing x with
  | nil => exact .refl _
  | cons a l ih =>
    exact .chain (.rotate _ _ _) (.attach (.refl _) (ih a))

private lemma straighten (t : Disk A) :
    ∃ x xs, boundary t = x :: xs ∧ Flips t (fan x xs) := by
  induction t with
  | edge x => exact ⟨x, [], rfl, .refl _⟩
  | tri s t hs ht =>
    obtain ⟨x,xs,bx,fx⟩ := hs
    obtain ⟨y,ys,by',fy⟩ := ht
    exact ⟨x,xs ++ y :: ys, by simp [boundary,bx,by'],
      .chain (.attach fx fy) (joinFan x y xs ys)⟩

private lemma connected (s t : Disk A) : Flips s t ↔ boundary s = boundary t := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | rev _ ih => exact ih.symm
    | chain _ _ ih jk => exact ih.trans jk
    | attach _ _ ih jk => simp only [boundary, ih, jk]
    | rotate => simp only [boundary, List.append_assoc]
  · intro h
    obtain ⟨x,xs,bx,fx⟩ := straighten s
    obtain ⟨y,ys,by',fy⟩ := straighten t
    rw [bx, by'] at h
    cases h
    exact .chain fx (.rev fy)

private lemma respects (m : A → A → A) (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (s t : Disk A) (h : Flips s t) : value m id s = value m id t := by
  induction h with
  | refl => rfl
  | rev _ ih => exact ih.symm
  | chain _ _ ih jk => exact ih.trans jk
  | attach _ _ ih jk => simp only [value, ih, jk]
  | rotate => exact assoc _ _ _

end PolygonGlue

open PolygonGlue

theorem OMA.solution : type_of% @OMA.S_mo_137746_c2.main := by
  intro A B C f g v m
  refine ⟨?_, connected, ?_, ?_⟩
  · intro t
    induction t with
    | edge => exact ⟨rfl,rfl,rfl⟩
    | tri s t hs ht =>
      simp only [glue, value, hs.1, hs.2.1, hs.2.2, ht.1, ht.2.1, ht.2.2, and_self]
  · intro h s t e
    exact respects m h s t ((connected s t).mpr e)
  · intro h x y z
    exact h (tri (tri (edge x) (edge y)) (edge z)) (tri (edge x) (tri (edge y) (edge z))) rfl

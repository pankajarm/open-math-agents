import OMAStatements.S_mo_297066
import Mathlib

namespace OMA.W265B
open Set OMA.S_mo_297066

theorem two (a : Set Unit) : a = ∅ ∨ a = univ := by
  rcases Set.eq_empty_or_nonempty a with h | ⟨w, hw⟩
  · exact Or.inl h
  · right; ext v; simp only [mem_univ, iff_true]; exact (Subsingleton.elim v w) ▸ hw

theorem ne : (∅ : Set Unit) ≠ univ := by
  intro h; have : () ∈ (∅ : Set Unit) := h ▸ mem_univ (); exact this

theorem f01_empty : faceZeroOne (∅ : P₂) = ∅ := by simp [faceZeroOne]
theorem f01_u : faceZeroOne ({univ} : P₂) = univ := by simp [faceZeroOne]
theorem f11_empty : faceOneOne (∅ : P₂) = ∅ := by simp [faceOneOne]
theorem f11_ne (e : P₂) (h : e.Nonempty) : faceOneOne e = univ := by
  rcases two (faceOneOne e) with h' | h'
  · obtain ⟨w, hw⟩ := h
    have : () ∈ faceOneOne e := ⟨w, hw, rfl⟩
    rw [h'] at this; exact absurd this (fun h => h)
  · exact h'

def X : P₃ := {∅, {univ}}
def Y : P₃ := {{∅}, {univ}}
def Z : P₃ := {{∅, univ}}

theorem res : ∃ x y z : P₃,
  faceZeroTwo y = faceOneTwo x ∧
  faceZeroTwo z = faceTwoTwo x ∧
  faceTwoTwo z = faceTwoTwo y ∧
  ¬ ∃ t : P₄, faceZeroThree t = x ∧ faceTwoThree t = y ∧ faceThreeThree t = z := by
  refine ⟨X, Y, Z, ?_, ?_, ?_, ?_⟩
  · simp only [faceZeroTwo, faceOneTwo, X, Y, image_insert_eq, image_singleton, f01_empty, f01_u,
      sUnion_insert, sUnion_singleton]
    ext a; simp [or_comm]
  · have : faceOneOne ({univ} : P₂) = univ := f11_ne _ (singleton_nonempty _)
    simp only [faceZeroTwo, faceTwoTwo, X, Z, image_insert_eq, image_singleton, f11_empty, this,
      sUnion_singleton]
  · have h1 : faceOneOne ({univ} : P₂) = univ := f11_ne _ (singleton_nonempty _)
    have h2 : faceOneOne ({∅} : P₂) = univ := f11_ne _ (singleton_nonempty _)
    have h3 : faceOneOne ({∅, univ} : P₂) = univ := f11_ne _ (insert_nonempty _ _)
    simp only [faceTwoTwo, Y, Z, image_insert_eq, image_singleton, h1, h2, h3, insert_eq_of_mem,
      mem_singleton_iff]
  · rintro ⟨t, hx, hy, hz⟩
    have h0 : (∅ : P₂) ∈ faceZeroThree t := by rw [hx]; simp [X]
    obtain ⟨s, hs, h0s⟩ := h0
    have hsub : s ⊆ X := by rw [← hx]; exact subset_sUnion_of_mem hs
    have hzs : faceTwoTwo s ∈ Z := by rw [← hz]; exact ⟨s, hs, rfl⟩
    have hys : faceOneTwo s ∈ Y := by rw [← hy]; exact ⟨s, hs, rfl⟩
    have hz' : faceTwoTwo s = {∅, univ} := hzs
    have hu : (univ : P₁) ∈ faceTwoTwo s := by rw [hz']; simp
    obtain ⟨e, he, heu⟩ := hu
    have heX := hsub he
    have hne : e ≠ ∅ := by
      rintro rfl; rw [f11_empty] at heu; exact ne heu
    have he' : e = {univ} := by
      simp only [X, mem_insert_iff, mem_singleton_iff] at heX
      exact heX.resolve_left hne
    subst he'
    have m1 : (∅ : P₁) ∈ faceOneTwo s := ⟨∅, h0s, f01_empty⟩
    have m2 : (univ : P₁) ∈ faceOneTwo s := ⟨{univ}, he, f01_u⟩
    simp only [Y, mem_insert_iff, mem_singleton_iff] at hys
    rcases hys with h | h
    · rw [h] at m2; exact ne (mem_singleton_iff.mp m2).symm
    · rw [h] at m1; exact ne (mem_singleton_iff.mp m1)

end OMA.W265B

theorem OMA.solution : type_of% @OMA.S_mo_297066.main := OMA.W265B.res

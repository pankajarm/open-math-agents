import OMAStatements.S_mo_264967
import Mathlib

namespace OMA_H_O
open OMA.S_mo_264967

lemma unit_vec {m : ℕ} (f : Fin m → ℤ) (h1 : ∑ i, f i = 1) (h2 : ∑ i, f i * f i = 1) :
    ∃ i, f = fun j => if j = i then 1 else 0 := by
  have : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at h1
  obtain ⟨i, hi⟩ := this
  have hs := Finset.add_sum_erase Finset.univ (fun j => f j * f j) (Finset.mem_univ i)
  have hs1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have hp : 0 < f i * f i := mul_self_pos.mpr hi
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, f j * f j :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have h0 : ∑ j ∈ Finset.univ.erase i, f j * f j = 0 := by linarith
  have hz : ∀ j, j ≠ i → f j = 0 := fun j hj =>
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (f j))).mp h0 j (by simp [hj]))
  have hz1 : ∑ j ∈ Finset.univ.erase i, f j = 0 :=
    Finset.sum_eq_zero fun j hj => hz j (Finset.ne_of_mem_erase hj)
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl]
    linarith
  · rw [if_neg hj, hz j hj]

variable {V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}

lemma don (B : LinearMap.BilinForm ℤ V) (x y : Lattice V m) :
    donaldson B x y = B x.1 y.1 := by
  simp [donaldson, intersection]

lemma can_exc (i : Fin m) : canonical (exceptional V i) = -1 := by
  simp [canonical, exceptional]

lemma int_exc (B : LinearMap.BilinForm ℤ V) (i : Fin m) (y : Lattice V m) :
    intersection B (exceptional V i) y = - y.2 i := by
  simp [intersection, exceptional]

lemma root_iff (B : LinearMap.BilinForm ℤ V) (hB : ∀ v, (∀ w, B v w = 0) → v = 0)
    (x : Lattice V m) : root B x ↔ ∃ i, x = exceptional V i := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x.1 = 0 := hB _ fun w => by
      have := h3 (w, 0)
      rwa [don] at this
    obtain ⟨i, hi⟩ := unit_vec x.2 (by simp only [canonical] at h1; linarith)
      (by simp only [intersection, hx, map_zero, LinearMap.zero_apply] at h2; linarith)
    exact ⟨i, Prod.ext hx hi⟩
  · rintro ⟨i, rfl⟩
    refine ⟨can_exc i, ?_, fun y => ?_⟩
    · rw [int_exc]; simp [exceptional]
    · rw [don]; simp [exceptional]

lemma exc_inj : Function.Injective (exceptional V : Fin m → Lattice V m) := by
  intro i j h
  have := congrFun (congrArg Prod.snd h) i
  by_contra hij
  simp [exceptional, hij] at this

lemma gw_one (x : Lattice V m) : localGW 1 x ≠ 0 ↔ ∃ i, x = exceptional V i := by
  simp [localGW]

end OMA_H_O

open OMA.S_mo_264967 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_264967.main := by
  classical
  intro V _ _ B hB m
  refine ⟨fun d _ β _ => ?_, Finset.univ.image (exceptional V), fun x => ?_, fun x y => ?_⟩
  · have : (∃ i : Fin m, β = d • exceptional V i) ↔ ∃ x : Lattice V m, root B x ∧ β = d • x := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨_, (root_iff B hB _).mpr ⟨i, rfl⟩, hi⟩
      · rintro ⟨x, hx, h⟩
        obtain ⟨i, rfl⟩ := (root_iff B hB _).mp hx
        exact ⟨i, h⟩
    unfold localGW
    simp only [this]
  · rw [gw_one]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨can_exc i, i, rfl⟩
    · rintro ⟨_, i, rfl⟩
      exact ⟨i, rfl⟩
  · rw [Finset.sum_image fun a _ b _ h => exc_inj h]
    simp [int_exc, donaldson]

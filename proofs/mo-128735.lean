import OMAStatements.S_mo_128735
import Mathlib

universe u

namespace OMA.W256
open OMA.S_mo_128735

theorem id_x (k : Type u) [CommRing k] (a b c : k) :
    x k * g k a b c - g k a b c * x k =
      (-b ^ 2 * c) • (r2 k a b c * z k * z k)
      + (a * b * c) • (z k * r2 k a b c * z k)
      + (c ^ 3 - b ^ 3) • (x k * y k * r2 k a b c)
      + (-a ^ 2 * b) • (r3 k a b c * x k * z k)
      + (-a * c ^ 2) • (r1 k a b c * y k * z k)
      + (-c ^ 3) • (y k * r2 k a b c * x k)
      + (a ^ 2 * b) • (y k * x k * r2 k a b c)
      + (b ^ 3) • (x k * r3 k a b c * z k)
      + (a * c ^ 2) • (y k * z k * r1 k a b c)
      + (-a * b * c) • (y k * r3 k a b c * y k)
      + (b ^ 2 * c) • (y k * y k * r3 k a b c) := by
  simp only [r1, r2, r3, g, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, mul_assoc]
  module

theorem id_y (k : Type u) [CommRing k] (a b c : k) :
    y k * g k a b c - g k a b c * y k =
      (-c ^ 3 + a ^ 3) • (y k * x k * r1 k a b c)
      + (b * c ^ 2) • (r2 k a b c * x k * z k)
      + (-a * b ^ 2) • (x k * y k * r1 k a b c)
      + (a * b ^ 2) • (r3 k a b c * y k * z k)
      + (a * b * c) • (x k * r3 k a b c * x k)
      + (-b * c ^ 2) • (x k * z k * r2 k a b c)
      + (-a ^ 2 * c) • (x k * x k * r3 k a b c)
      + (a ^ 2 * c) • (r1 k a b c * z k * z k)
      + (-a ^ 3) • (y k * r3 k a b c * z k)
      + (-a * b * c) • (z k * r1 k a b c * z k)
      + (c ^ 3) • (x k * r1 k a b c * y k) := by
  simp only [r1, r2, r3, g, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, mul_assoc]
  module

theorem id_z (k : Type u) [CommRing k] (a b c : k) :
    z k * g k a b c - g k a b c * z k =
      (-c ^ 3) • (z k * x k * r1 k a b c)
      + (-a ^ 3 + c ^ 3) • (r1 k a b c * x k * z k)
      + (a * b * c) • (y k * r1 k a b c * y k)
      + (c ^ 3) • (z k * r2 k a b c * y k)
      + (-b ^ 2 * c) • (r1 k a b c * y k * y k)
      + (-a * c ^ 2) • (r3 k a b c * x k * y k)
      + (a * c ^ 2) • (x k * y k * r3 k a b c)
      + (a ^ 3 - c ^ 3) • (y k * r2 k a b c * z k)
      + (a ^ 2 * c) • (r2 k a b c * x k * x k)
      + (-a * b * c) • (x k * r2 k a b c * x k)
      + (-b ^ 3) • (x k * r1 k a b c * z k)
      + (b ^ 2 * c) • (x k * x k * r2 k a b c)
      + (-a ^ 2 * c) • (y k * y k * r1 k a b c)
      + (b ^ 3) • (r2 k a b c * y k * z k) := by
  simp only [r1, r2, r3, g, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, mul_assoc]
  module

theorem comm_gen (k : Type u) [CommRing k] (a b c : k) (i : Fin 3) :
    RingQuot.mkAlgHom k (Rel k a b c) (FreeAlgebra.ι k i) * RingQuot.mkAlgHom k (Rel k a b c) (g k a b c)
      = RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) * RingQuot.mkAlgHom k (Rel k a b c) (FreeAlgebra.ι k i) := by
  have h1 : RingQuot.mkAlgHom k (Rel k a b c) (r1 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel1, map_zero]
  have h2 : RingQuot.mkAlgHom k (Rel k a b c) (r2 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel2, map_zero]
  have h3 : RingQuot.mkAlgHom k (Rel k a b c) (r3 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k Rel.rel3, map_zero]
  rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
  fin_cases i
  · have := id_x k a b c
    simp only [x] at this
    simp only [Fin.zero_eta, Fin.isValue]
    rw [this]
    simp [map_add, map_smul, map_mul, h1, h2, h3]
  · have := id_y k a b c
    simp only [y] at this
    simp only [Fin.mk_one, Fin.isValue]
    rw [this]
    simp [map_add, map_smul, map_mul, h1, h2, h3]
  · have := id_z k a b c
    simp only [z] at this
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [this]
    simp [map_add, map_smul, map_mul, h1, h2, h3]

theorem aux : ∀ (k : Type u) [CommRing k] (a b c : k),
    RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) ∈ Subalgebra.center k (SklyaninAlgebra k a b c) := by
  intro k _ a b c
  rw [Subalgebra.mem_center_iff]
  intro w
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) w
  induction w using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _)
  | grade1 i => exact comm_gen k a b c i
  | mul p q hp hq => rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_128735.main := OMA.W256.aux

import OMAStatements.S_mo_146931_c2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_146931_c2 Matrix

private lemma expandQ {R : Type} [CommRing R] (x q : ℕ → R) (i n : ℕ) :
    (tri x q i (n+2)).det =
      x i * (tri x q (i+1) (n+1)).det + q i * (tri x q (i+2) n).det := by
  let M := tri x q i (n+2)
  let B := M.submatrix Fin.succ (Fin.succ (0 : Fin (n+1))).succAbove
  have tail (m j : ℕ) : (tri x q j (m+1)).submatrix Fin.succ Fin.succ =
      tri x q (j+1) m := by
    ext a b
    simp [tri, Nat.add_assoc, Nat.add_comm 1]
  have z (a : Fin n) : B a.succ 0 = 0 := by
    simp [B, M, tri]
  have z' (b : Fin n) : M 0 b.succ.succ = 0 := by simp [M, tri]
  have tailB : B.submatrix Fin.succ Fin.succ = tri x q (i+2) n := by
    ext a b
    simp [B, M, tri, Nat.add_assoc, Nat.add_comm 2]
  have dB : B.det = -(tri x q (i+2) n).det := by
    have b00 : B 0 0 = -1 := by simp [B, M, tri]
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp [z, b00, tailB]
  have m00 : M 0 0 = x i := by simp [M, tri]
  have m01 : M 0 (Fin.succ (0 : Fin (n+1))) = q i := by simp [M, tri]
  change M.det = _
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have t0 : M.submatrix Fin.succ Fin.succ = _ := tail (n+1) i
  simp only [Fin.val_zero, Fin.val_succ, Fin.succAbove_zero, m00, m01, z', t0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, pow_zero, one_mul, Nat.zero_add, pow_one]
  change _ + -1 * q i * B.det = _
  rw [dB]
  ring

private lemma tileApply (b : Bool) (t : List Bool) : consTile b t = b :: t := rfl

theorem OMA.solution : type_of% @OMA.S_mo_146931_c2.main := by
  constructor
  · intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      rintro (_ | ⟨b,t⟩)
      · simp [tiles, width]
      cases b <;> simp [tiles, width]
    | one =>
      rintro (_ | ⟨b,t⟩)
      · simp [tiles, width]
      cases b <;> cases t with
      | nil => simp [tiles, width]
      | cons a t => cases a <;> simp [tiles, width]
    | more n ih jh =>
      rintro (_ | ⟨b,t⟩)
      · simp [tiles, tileApply, width]
      cases b <;> simp [tiles, tileApply, width, ih, jh]
  · intro R _ x q
    constructor
    · intro n
      induction n using Nat.twoStepInduction with
      | zero => intro i; simp [tiles, weight]
      | one => intro i; simp [tiles, weight, tri]
      | more n ih jh =>
        intro i
        have hd : Disjoint ((tiles (n+1)).map (consTile false)) ((tiles n).map (consTile true)) := by
          apply Finset.disjoint_left.mpr
          intro t ht ht'
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht
          obtain ⟨b, _, h⟩ := Finset.mem_map.mp ht'
          simp [tileApply] at h
        rw [expandQ, ih, jh, tiles, Finset.sum_union hd, Finset.sum_map, Finset.sum_map]
        simp only [tileApply, weight, Finset.mul_sum]
    · intro y₁ y₂
      rw [expandQ]
      simp [tri]
      ring

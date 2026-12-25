import OMAStatements.S_mo_235759
import Mathlib

namespace OMA_H_S
open OMA.S_mo_235759

lemma bur_cons (g : Gen3) (w : BraidWord3) : burauMat (g :: w) = genBurau g * burauMat w := by
  simp [burauMat]

lemma wr_cons (g : Gen3) (w : BraidWord3) : writhe (g :: w) = genWrithe g + writhe w := by
  simp [writhe]

lemma det1 (w : BraidWord3) : Matrix.det (burauMat w) = 1 := by
  induction w with
  | nil => simp [burauMat]
  | cons g w ih =>
    rw [bur_cons, Matrix.det_mul, ih]
    cases g <;> simp [genBurau, Matrix.det_fin_two]

lemma mm (w : BraidWord3) : mirror (mirror w) = w := by
  have : genMirror ∘ genMirror = id := by
    funext g; cases g <;> rfl
  simp [mirror, List.map_map, this]

lemma rr (w : BraidWord3) : rot180 (rot180 w) = w := by
  have : genSwap ∘ genSwap = id := by
    funext g; cases g <;> rfl
  simp [rot180, List.map_reverse, List.map_map, this]

lemma wm (w : BraidWord3) : writhe (mirror w) = -writhe w := by
  induction w with
  | nil => simp [writhe, mirror]
  | cons g w ih =>
    have : mirror (g :: w) = genMirror g :: mirror w := rfl
    rw [this, wr_cons, wr_cons, ih]
    cases g <;> simp [genMirror, genWrithe] <;> ring

lemma wrot (w : BraidWord3) : writhe (rot180 w) = writhe w := by
  have : genWrithe ∘ genSwap = genWrithe := by
    funext g; cases g <;> rfl
  simp [writhe, rot180, List.map_reverse, List.sum_reverse, List.map_map, this]

lemma parity (w : BraidWord3) : (writhe w - w.length) % 2 = 0 := by
  induction w with
  | nil => simp [writhe]
  | cons g w ih =>
    rw [wr_cons, List.length_cons]
    push_cast
    cases g <;> simp only [genWrithe] <;> omega

lemma alt_succ (k : ℕ) : altBraid (k+1) = .s1 :: .s2Inv :: altBraid k := rfl

lemma alt_snoc (k : ℕ) : altBraid (k+1) = altBraid k ++ [.s1, .s2Inv] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [alt_succ, ih]
    rfl

lemma alt_len (k : ℕ) : (altBraid k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [alt_succ]; simp [ih]; omega

lemma alt_wr (k : ℕ) : writhe (altBraid k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [alt_succ, wr_cons, wr_cons, ih]; rfl

lemma alt_mr (k : ℕ) : mirror (altBraid k) = rot180 (altBraid k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : mirror (altBraid (k+1)) = .s1Inv :: .s2 :: mirror (altBraid k) := rfl
    have h2 : rot180 (altBraid (k+1)) = .s1Inv :: .s2 :: rot180 (altBraid k) := by
      rw [alt_snoc]
      simp [rot180, genSwap]
    rw [h1, h2, ih]

lemma alt_bur (k : ℕ) : burauMat (altBraid (k+1)) =
    !![(Nat.fib (2*k+3) : ℤ), (Nat.fib (2*k+2) : ℤ); (Nat.fib (2*k+2) : ℤ), (Nat.fib (2*k+1) : ℤ)] := by
  induction k with
  | zero =>
    simp [altBraid, burauMat, genBurau, Nat.fib_add_two, Matrix.mul_fin_two]
  | succ k ih =>
    rw [alt_succ, bur_cons, bur_cons, ih]
    have a : Nat.fib (2*(k+1)+1) = Nat.fib (2*k+3) := by congr 1
    have b : Nat.fib (2*(k+1)+2) = Nat.fib (2*k+2) + Nat.fib (2*k+3) := by
      rw [show 2*(k+1)+2 = (2*k+2)+2 by ring, Nat.fib_add_two]
    have c : Nat.fib (2*(k+1)+3) = Nat.fib (2*k+3) + (Nat.fib (2*k+2) + Nat.fib (2*k+3)) := by
      rw [show 2*(k+1)+3 = (2*k+3)+2 by ring, Nat.fib_add_two,
        show 2*k+3+1 = (2*k+2)+2 by ring, Nat.fib_add_two (n := 2*k+2)]
    have d : Nat.fib (2*k+3) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := by
      rw [show 2*k+3 = (2*k+1)+2 by ring, Nat.fib_add_two]
    rw [a, b, c]
    simp only [genBurau, ← Matrix.mul_assoc, Matrix.mul_fin_two]
    rw [d]
    push_cast
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

lemma alt_both (k : ℕ) (hk : 1 ≤ k) :
    burauMat (altBraid k) =
          !![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k) : ℤ);
             (Nat.fib (2 * k) : ℤ), (Nat.fib (2 * k - 1) : ℤ)] ∧
        closureDet (altBraid k) =
          ((Nat.fib (2 * k + 1) : ℤ) + (Nat.fib (2 * k - 1) : ℤ) - 2).natAbs := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : burauMat (altBraid (m+1)) =
          !![(Nat.fib (2 * (m+1) + 1) : ℤ), (Nat.fib (2 * (m+1)) : ℤ);
             (Nat.fib (2 * (m+1)) : ℤ), (Nat.fib (2 * (m+1) - 1) : ℤ)] := by
    rw [alt_bur, show 2*(m+1)-1 = 2*m+1 by omega]
    rfl
  refine ⟨h, ?_⟩
  have hd := det1 (altBraid (m+1))
  rw [h, Matrix.det_fin_two_of] at hd
  unfold closureDet
  rw [h, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, sub_zero]
  rw [← Int.natAbs_neg]
  congr 1
  linear_combination -hd

lemma act_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℝ) :
    actR3 (A * B) v = actR3 A (actR3 B v) := by
  unfold actR3
  rw [Matrix.mulVec_mulVec]
  have := Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at this
  rw [this]

lemma act_one (v : Fin 3 → ℝ) : actR3 1 v = v := by
  unfold actR3
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec]

lemma img_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (T : Set (Fin 3 → ℝ)) :
    actR3 (A * B) '' T = actR3 A '' (actR3 B '' T) := by
  rw [Set.image_image]
  exact Set.image_congr' (fun v => act_mul A B v)

lemma img_one (T : Set (Fin 3 → ℝ)) : actR3 1 '' T = T := by
  rw [Set.image_congr' act_one, Set.image_id']

end OMA_H_S

open OMA.S_mo_235759 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_235759.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact fun w => ⟨det1 w, mm w, rr w, wm w, wrot w⟩
  · intro w h
    rw [wm, wrot] at h
    have h0 : writhe w = 0 := by omega
    refine ⟨h0, ?_⟩
    have := parity w
    rw [h0] at this
    rw [Nat.even_iff]
    omega
  · exact fun k => ⟨alt_len k, alt_wr k, alt_mr k⟩
  · exact alt_both
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro k hk
    rw [(alt_both k (by omega)).2]
    have h1 : 5 ≤ Nat.fib (2*k+1) := Nat.fib_mono (show 5 ≤ 2*k+1 by omega)
    have h2 : 2 ≤ Nat.fib (2*k-1) := Nat.fib_mono (show 3 ≤ 2*k-1 by omega)
    omega
  · refine ⟨by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_⟩
    · simp [mirrorZ, Matrix.det_fin_three]
    · simp [rotXY, Matrix.det_fin_three]
    · simp [rotoreflS4, Matrix.det_fin_three]
    · rintro v ⟨i, s, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨i, if i = 2 then !s else s, ?_⟩
        funext j
        fin_cases i <;> fin_cases j <;> cases s <;>
          simp [actR3, axisEnd, mirrorZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine ⟨(![1, 0, 2] : Fin 3 → Fin 3) i, if i = 2 then !s else s, ?_⟩
        funext j
        fin_cases i <;> fin_cases j <;> cases s <;>
          simp [actR3, axisEnd, rotXY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine ⟨(![1, 0, 2] : Fin 3 → Fin 3) i, if i = 0 then s else !s, ?_⟩
        funext j
        fin_cases i <;> fin_cases j <;> cases s <;>
          simp [actR3, axisEnd, rotoreflS4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro R Q hR hdR hQ hdQ
    have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q, hQ', Matrix.one_mul, hR]
    · rw [Matrix.det_mul, Matrix.det_transpose, hdQ, hdR, one_mul]
    · intro T
      rw [img_mul]
      constructor
      · intro h
        rw [← h, ← img_mul, hQ, img_one]
      · intro h
        conv_lhs => rw [← h]
        rw [← img_mul, hQ', img_one]
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;>
    · funext j
      fin_cases j <;> simp [actR3, rotoreflS4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

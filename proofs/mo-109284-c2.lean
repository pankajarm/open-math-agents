import OMAStatements.S_mo_109284_c2
open OMA.S_mo_109284_c2 LaurentPolynomial
namespace QuandleMarkov

private lemma cyclic {A : Type} [Fintype A] [DecidableEq A] (w : ℤ) (f g : Op A) :
    close w (seqOp f g) = close w (seqOp g f) := by
  have key (u v : Op A) : close w (seqOp u v) =
      ∑ x, ∑ y, if (u x).1 = y ∧ (v y).1 = x
        then weight w ((u x).2.1 ^^ (v y).2.1) ((u x).2.2 + (v y).2.2)
        else 0 := by
    simp [close, seqOp, ite_and]
    rfl
  rw [key, key, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  simp only [and_comm, Bool.xor_comm, add_comm]

private lemma stabilize {A : Type} [Fintype A] [DecidableEq A]
    (w : ℤ) (f : Op (A × Color)) (g : Op (Color × Color)) (e : ℤ)
    (h : ∀ u x y : Color, (g (u,y)).1 = (x,y) ↔ u = x ∧ y = x)
    (hd : ∀ x, g (x,x) = ((x,x),false,e)) :
    close (w + e) (stab f g) = close w f := by
  unfold close
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  rintro ⟨a,x⟩ -
  have test (y : Color) :
      (stab f g ((a,x),y)).1 = ((a,x),y) ↔ (f (a,x)).1 = (a,x) ∧ y = x := by
    have H := h (f (a,x)).1.2 x y
    rw [Prod.ext_iff] at H
    simp only [stab, seqOp, left, lastTwo, Prod.mk.injEq]
    rw [and_assoc, H, Prod.ext_iff (x := (f (a,x)).1), and_assoc]
  rw [Fintype.sum_eq_single x]
  · simp only [test, and_true]
    split
    next hfix =>
      simp [stab, seqOp, left, lastTwo, hfix, hd, weight, add_sub_add_right_eq_sub]
    next => rfl
  · intro y hxy
    exact if_neg fun hy => hxy ((test y).mp hy).2

private lemma unk : close 0 (straight : Op Color) = 4 := by
  simp [close, straight, weight, Color]

private lemma tre : close 3 trefoil = 4 + 12 * T 1 := by
  have ht : ∀ x y : Color, trefoil (x,y) = ((x,y), decide (x ≠ y), 3) := by decide
  unfold close
  rw [Fintype.sum_prod_type]
  simp only [ht, if_true, weight]
  simp [Color, Fintype.sum_prod_type]
  ring

private lemma hopf : close 0 (seqOp posX posX) = 4 * T 2 := by
  have hc : ∀ x y : Color, (seqOp posX posX (x,y)).1 = (x,y) ↔ x = y := by decide
  have hd : ∀ x : Color, seqOp posX posX (x,x) = ((x,x),false,2) := by decide
  unfold close
  rw [Fintype.sum_prod_type]
  simp only [hc, Fintype.sum_ite_eq, hd]
  simp [weight, Color]

private lemma curl : close 0 posX = 4 * T 1 := by
  have hc : ∀ x y : Color, (posX (x,y)).1 = (x,y) ↔ x = y := by decide
  have hd : ∀ x : Color, posX (x,x) = ((x,x),false,1) := by decide
  unfold close
  rw [Fintype.sum_prod_type]
  simp only [hc, Fintype.sum_ite_eq, hd]
  simp [weight, Color]

end QuandleMarkov
open QuandleMarkov

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_109284_c2.main := by
  have hInv : seqOp posX negX = straight := by apply funext; decide
  have hB :
      let u : Op ((Color × Color) × Color) := left posX
      let v : Op ((Color × Color) × Color) := lastTwo posX
      seqOp (seqOp u v) u = seqOp (seqOp v u) v := by
    dsimp only
    apply funext
    decide
  refine ⟨hInv,?_,hB,?_,?_,?_,unk,tre,?_,hopf,curl,?_,?_,?_,?_,tre,hopf⟩
  · apply funext
    decide
  · intro A B f g
    funext x
    simp only [seqOp, left, right, Bool.xor_comm (f x.1).2.1 (g x.2).2.1,
      add_comm (f x.1).2.2 (g x.2).2.2]
  · intro A _ _ w f g
    exact cyclic w f g
  · intro A _ _ w f
    constructor
    · exact stabilize w f posX 1 (by decide) (by decide)
    · rw [sub_eq_add_neg]
      exact stabilize w f negX (-1) (by decide) (by decide)
  · rw [tre, unk]
    intro h
    have h' : (12 : LaurentPolynomial ℤ) * T 1 = 0 := add_left_cancel (h.trans (add_zero _).symm)
    exact (by decide : (12:ℤ) ≠ 0) (by
      have he := (isUnit_T (R := ℤ) 1).mul_left_inj.mp (h'.trans (zero_mul _).symm)
      simpa using congrArg (fun p : LaurentPolynomial ℤ => p.coeff 0) he)
  · intro i j
    apply Prod.ext
    · exact hInv
    · by_cases e : i = j
      · subst i
        simp [sew,crossing]
      · simp [sew,crossing,e,Ne.symm e]
  · intro i j k
    apply Prod.ext
    · exact hB
    · simp only [sew,front,back]
      omega
  · intro A _ _ d e
    simp only [poly,sew]
    rw [add_comm d.2 e.2]
    exact cyclic _ _ _
  · intro A _ _ d i s
    cases s
    · simp only [poly, kink, crossing, if_true, Bool.false_eq_true, if_false]
      exact stabilize d.2 d.1 negX (-1) (by decide) (by decide)
    · simp only [poly, kink, crossing, if_true]
      exact stabilize d.2 d.1 posX 1 (by decide) (by decide)

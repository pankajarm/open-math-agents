import OMAStatements.S_arxiv_2511_02111_c2

open OMA.S_arxiv_2511_02111_c2

private theorem outer {R : Type} [Ring R] (C : Cochains R) (x b z u v w : R)
    (h : compatible C x b z u v w) :
    C.d (x*b-u) = 0 ∧ C.sign (x*b-u) = -(x*b-u) := by
  obtain ⟨sx, sb, su, db, du, _, _⟩ := h
  constructor
  · rw [map_sub, C.rule, db, du, mul_zero, add_zero, sub_self]
  · rw [map_sub, C.mult, sx, sb, su, mul_neg, neg_sub, neg_sub_neg]

private theorem closedTriple {R : Type} [Ring R] (C : Cochains R) (x b z u v w : R)
    (h : compatible C x b z u v w) : C.d (triple x b z u v w) = 0 := by
  obtain ⟨dl, sl⟩ := outer C x b z u v w h
  obtain ⟨sx, _, _, _, _, dv, dw⟩ := h
  rw [triple, map_sub, map_add, C.rule, C.rule x, dl, sl, sx, dv, dw,
    zero_mul, zero_add, neg_mul, sub_mul, neg_sub, ← mul_assoc x b,
    add_comm (C.d x * v), ← add_assoc, sub_add_cancel, sub_self]

private theorem changeFormula {R : Type} [Ring R] (x b z u v w i j : R) :
    triple (x+i) b (z+j) u v w - triple x b z u v w =
      i * (b * (z+j) + v) + (x*b-u) * j := by
  apply sub_eq_iff_eq_add.mpr
  rw [triple, triple, add_mul, add_sub_right_comm (x*b) (i*b) u, add_mul, add_mul, mul_add (x*b-u),
    mul_add i, ← mul_assoc i b]
  have reorder (P Q U V W : R) :
      P + Q + U + (V + W) - w = U + W + Q + (P + V - w) := by
    simp only [sub_eq_add_neg]
    ac_rfl
  exact reorder _ _ _ _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02111_c2.main := by
  intro R _ C x b z u v w h
  have delta : ∀ e f : R, ∃ a : R,
      triple (x+C.d e) b (z+C.d f) u v w - triple x b z u v w = C.d a := by
    intro e f
    obtain ⟨dl, sl⟩ := outer C x b z u v w h
    obtain ⟨_, sb, _, db, _, dv, _⟩ := h
    refine ⟨e * (b * (z + C.d f) + v) - (x*b-u) * f, ?_⟩
    have dr : C.d (b * (z+C.d f) + v) = 0 := by
      rw [map_add, C.rule, map_add, C.square, db, sb, dv, zero_mul, zero_add, add_zero,
        neg_mul, neg_add_cancel]
    rw [changeFormula, map_sub, C.rule, dr, mul_zero, add_zero, C.rule (x*b-u),
      dl, sl, zero_mul, zero_add, neg_mul, sub_neg_eq_add]
  refine ⟨closedTriple C x b z u v w h, delta, ?_⟩
  intro S _ B j T _ L hj exactZero stokes hn fill
  obtain ⟨X,Y,Z,U,V,W, hc, hy,hu,hv,hw,e,f,hx,hz⟩ := fill
  have ht := stokes _ (closedTriple B X Y Z U V W hc)
  have natural : j (triple X Y Z U V W) =
      triple (x+C.d e) b (z+C.d f) u v w := by
    simp only [triple, map_sub, map_add, hj, hx, hy, hz, hu, hv, hw]
  rw [natural] at ht
  obtain ⟨a, ha⟩ := delta e f
  have hd := congrArg L ha
  rw [map_sub, ht, exactZero, zero_sub, neg_eq_zero] at hd
  exact hn hd

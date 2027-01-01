import OMAStatements.S_oeis_a305314_c2

open OMA.S_oeis_a305314_c2

private theorem productBound {x y z : Int} (h : markoff x y z) (hz : 2 ≤ z) :
    2*x*y ≤ z := by
  obtain ⟨hx,xy,yz,eq⟩ := h
  have yzprod : z ≤ y*z := by
    nlinarith [mul_nonneg (show 0 ≤ y-1 by omega) (show 0 ≤ z by omega)]
  have comp : 3*y*z ≤ y^2 + z^2 + 1 := by
    have e := mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ 3*y*z-x-1 by linarith)
    linarith
  have half : 2*y ≤ z := by
    by_cases small : y = 1
    · omega
    apply le_of_not_gt
    intro lt
    have pos := mul_nonneg (show 0 ≤ z-y by omega) (show 0 ≤ 2*y-z by omega)
    have sy := mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ y+2 by omega)
    linarith
  have sq1 := mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  have sq2 := mul_nonneg (show 0 ≤ z-2*y by omega) (show 0 ≤ z+2*y by omega)
  apply le_of_not_gt
  intro lt
  linarith [mul_pos (show 0 < 2*x*y-z by omega) (show 0 < z by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a305314_c2.main := by
  intro x y u v z h k xu
  obtain ⟨hx,xy,yz,eq⟩ := h
  obtain ⟨hu,uv,vz,eq'⟩ := k
  have zx : z ≤ z*x := by
    linarith [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ x-1 by omega)]
  have pos : 0 < 3*z*x-y-v := by linarith
  have balance : (u-x)*(3*z*v-x-u) = (y-v)*(3*z*x-y-v) := by linarith
  rcases xu.eq_or_lt with e|lt
  · left
    refine ⟨e, ?_⟩
    rw [e, sub_self, zero_mul, eq_comm, mul_eq_zero] at balance
    exact sub_eq_zero.mp (balance.resolve_right (by rw [← e]; exact ne_of_gt pos))
  right
  have zz : 2 ≤ z := by omega
  have order : 3*z*x-y-v < 3*z*v-x-u := by
    linarith [mul_pos (show 0 < z by omega) (show 0 < v-x by omega)]
  have gap : u-x < y-v := by
    have cmp := mul_lt_mul_of_pos_left order (show 0 < u-x by omega)
    rw [balance] at cmp
    exact lt_of_mul_lt_mul_right cmp pos.le
  have prod : u*v < x*y := by
    have big := mul_lt_mul_of_pos_right gap (show 0 < x+u by omega)
    have bigger := mul_le_mul_of_nonneg_left (show x+u ≤ y+v by omega)
      (show 0 ≤ y-v by omega)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ z by omega)
    linarith
  refine ⟨lt, ?_, prod⟩
  have integrality := mul_le_mul_of_nonneg_left (show u*v+1 ≤ x*y by omega)
    (show 0 ≤ z by omega)
  have xs := mul_pos (show 0 < u-x by omega) (show 0 < u+x by omega)
  have cap := productBound (x := x) (y := y) ⟨hx,xy,yz,eq⟩ zz
  apply lt_of_not_ge
  intro bad
  have cmp := mul_le_mul_of_nonneg_right bad (show 0 ≤ y+v by omega)
  have cmp' := mul_le_mul_of_nonneg_left (show y+v ≤ 2*y by omega) (show 0 ≤ 3*x by omega)
  linarith

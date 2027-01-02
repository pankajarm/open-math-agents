import OMAStatements.S_mo_64363_c2
open OMA.S_mo_64363_c2

theorem OMA.solution : type_of% @OMA.S_mo_64363_c2.main := by
  intro K _ _
  have dich (T : Subring K) (h : DegreeData T) (x : K) (hx : x ∈ T) :
      (∃ z : ℤ, x = z) ∨ ∃ n : ℤ, 0 < n ∧ ∃ y : K, y^2 = -(n : K) := by
    obtain ⟨t,d,he,hpos⟩ := h x hx
    have disc : 0 ≤ 4*d - t^2 := by nlinarith [hpos 2 (-t)]
    have square : (2*x - (t : K))^2 = -((4*d-t^2 : ℤ) : K) := by
      push_cast
      linear_combination 4 * he
    rcases eq_or_lt_of_le disc with hz | hp
    · left
      have ht : Even (t^2) := ⟨2*d, by linarith⟩
      obtain ⟨m,hm⟩ := (Int.even_pow.mp ht).1
      rw [← hz, Int.cast_zero, neg_zero] at square
      have lin := sq_eq_zero_iff.mp square
      rw [hm, Int.cast_add] at lin
      refine ⟨m, ?_⟩
      apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
      rw [two_mul (m : K)]
      exact sub_eq_zero.mp lin
    · exact Or.inr ⟨_,hp,_,square⟩
  refine ⟨?_,dich,?_⟩
  · rintro ⟨σ⟩ x n hn h
    have e := congrArg σ h
    rw [map_pow, map_neg, map_intCast] at e
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [sq_nonneg (σ x)]
  · intro field S T irred data bound E hE
    apply bound E hE
    intro x hx
    rcases dich (T E) (data E hE) x hx with h | ⟨n,hn,y,hy⟩
    · exact h
    · exact (field y n hn hy).elim

import OMAStatements.S_mo_471361
import Mathlib
-- Credit: @pankajarm

namespace OMA.X177w5A

theorem fwd {K : Type*} [Field K] [CharZero K] (a b c d e : K) :
    OMA.S_mo_471361.SquareForm a b c d e → OMA.S_mo_471361.Test a b c d e := by
  rintro ⟨x, y, z, ha, hb, hc, hd, he⟩
  subst ha hb hc hd he
  by_cases hx : x = 0
  · subst hx
    right
    refine ⟨by ring, by ring, by ring⟩
  · left
    refine ⟨pow_ne_zero 2 hx, by ring, by ring⟩

theorem bwd {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (a b c d e : K) :
    OMA.S_mo_471361.Test a b c d e → OMA.S_mo_471361.SquareForm a b c d e := by
  rintro (⟨ha, hd, he⟩ | ⟨ha, hb, hde⟩)
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by norm_num)
    have hx0 : x ≠ 0 := by
      rintro rfl; apply ha; rw [← hx]; ring
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    refine ⟨x, b / (2 * x), (4*a*c - b^2) / (8 * x^3), hx.symm, ?_, ?_, ?_, ?_⟩
    · field_simp
    · subst hx; field_simp; ring
    · subst hx
      field_simp
      linear_combination hd
    · subst hx
      field_simp
      linear_combination he
  · subst ha hb
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq e (n := 2) (by norm_num)
    have hsq : (2*y*w - d) * (2*y*w + d) = 0 := by
      linear_combination (4 : K) * w^2 * hy + 4 * c * hw - hde
    rcases mul_eq_zero.mp hsq with h | h
    · exact ⟨0, y, w, by ring, by ring, by rw [← hy]; ring,
        by linear_combination -h, hw.symm⟩
    · exact ⟨0, y, -w, by ring, by ring, by rw [← hy]; ring,
        by linear_combination h, by rw [← hw]; ring⟩

end OMA.X177w5A

theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  exact ⟨OMA.X177w5A.fwd a b c d e, OMA.X177w5A.bwd a b c d e⟩

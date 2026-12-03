import OMAStatements.S_mo_356819
import Mathlib

theorem OMA.W281.aux356819 (p k : ℕ) (a b c : ZMod p) :
    (OMA.S_mo_356819.upper p a b c ^ k) 0 0 = a ^ k ∧
    (OMA.S_mo_356819.upper p a b c ^ k) 1 0 = 0 ∧
    (OMA.S_mo_356819.upper p a b c ^ k) 1 1 = b ^ k ∧
    (a-b) * (OMA.S_mo_356819.upper p a b c ^ k) 0 1 = c * (a ^ k-b ^ k) := by
  have u00 : OMA.S_mo_356819.upper p a b c 0 0 = a := rfl
  have u01 : OMA.S_mo_356819.upper p a b c 0 1 = c := rfl
  have u10 : OMA.S_mo_356819.upper p a b c 1 0 = 0 := rfl
  have u11 : OMA.S_mo_356819.upper p a b c 1 1 = b := rfl
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h00, h10, h11, h01⟩ := ih
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u00, u01, u10, u11, h00, h10, h11]
    refine ⟨by ring, by ring, by ring, ?_⟩
    linear_combination b * h01

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := fun p k a b c =>
  ⟨(OMA.W281.aux356819 p k a b c).1, (OMA.W281.aux356819 p k a b c).2.2.2⟩

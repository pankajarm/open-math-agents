import OMAStatements.S_mo_72236_c2
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

open OMA.S_mo_72236_c2

theorem OMA.solution : type_of% @OMA.S_mo_72236_c2.main := by
  intro A S R _ _ _ _ _ f g n hf hg
  have fs : Nat.card S = Nat.card f.range * Nat.card f.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  have gs : Nat.card R = Nat.card g.range * Nat.card g.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]
  have : Finite g.range := Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have le : f.range ≤ g.range := by
    intro x hx
    rw [hg, pow_succ', mul_nsmul', (hf x).mp hx, nsmul_zero]
  have criterion : Nat.card R * Nat.card f.ker = Nat.card S * Nat.card g.ker ↔
      primary A = (f.range : Set A) := by
    rw [gs, fs, mul_assoc, mul_assoc, mul_comm (Nat.card g.ker)]
    constructor
    · intro e
      have eq : Nat.card g.range = Nat.card f.range :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Nat.card_pos Nat.card_pos) e
      have same := AddSubgroup.eq_of_le_of_card_ge le eq.le
      ext x
      constructor
      · rintro ⟨k,hk⟩
        change x ∈ f.range
        induction k generalizing x with
        | zero =>
          have hz : x = 0 := by simpa [one_nsmul] using hk
          rw [hz]
          exact f.range.zero_mem
        | succ k ih =>
          rw [pow_succ, mul_nsmul'] at hk
          rw [same, hg, pow_succ, mul_nsmul']
          exact (hf _).mp (ih _ hk)
      · exact fun h => ⟨n, (hf _).mp h⟩
    · intro all
      have same : f.range = g.range := le_antisymm le (by
        intro x hx
        change x ∈ (f.range : Set A)
        rw [← all]
        exact ⟨n+1, (hg _).mp hx⟩)
      rw [same]
  refine ⟨criterion, fun eq => ?_⟩
  rw [criterion.mp eq]
  exact ⟨Set.toFinite _, fs.symm⟩

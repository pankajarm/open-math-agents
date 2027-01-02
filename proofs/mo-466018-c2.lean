import OMAStatements.S_mo_466018_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_466018_c2

theorem OMA.solution : type_of% @OMA.S_mo_466018_c2.main := by
  intro n hn
  have classify {k : Type} [Field k] (y : ℕ → k) (hy : ∃ i, i ≤ n ∧ y i ≠ 0) :
      minors n y ↔ charts n y := by
    constructor
    · intro h
      by_cases h0 : y 0 = 0
      · have zero (i : ℕ) (hi : i < n) : y i = 0 := by
          induction i with
          | zero => exact h0
          | succ i ih =>
            have e := h i (i+1) (by omega) hi
            rw [ih (by omega), zero_mul] at e
            exact (mul_eq_zero.mp e.symm).elim id id
        obtain ⟨i,hi,hne⟩ := hy
        have eq : i = n := by
          by_contra hne'
          exact hne (zero i (by omega))
        exact Or.inr ⟨eq ▸ hne,zero⟩
      left
      refine ⟨h0,y 1 / y 0,?_⟩
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have e := h 0 i hn (by omega)
        have ex : y (i+1) = y 1 * y i / y 0 := by
          exact (eq_div_iff h0).mpr ((mul_comm _ _).trans e)
        rw [ex, ih (by omega), pow_succ]
        ring
    · rintro (⟨_,s,hs⟩|⟨_,hz⟩) i j hi hj
      · rw [hs i (by omega),hs (j+1) (by omega),hs (i+1) (by omega),hs j (by omega)]
        rw [pow_succ,pow_succ]
        ring
      · rw [hz i hi,hz j hj,zero_mul,mul_zero]
  refine ⟨classify,?_⟩
  intro R K k _ _ _ inc red hinc u v t a ha hred
  have h : minors n (red ∘ a) := by
    intro i j hi hj
    simp only [Function.comp_apply, ← map_mul]
    apply congrArg red
    apply hinc
    rw [map_mul,map_mul,ha i (by omega),ha (j+1) (by omega),ha (i+1) (by omega),ha j (by omega)]
    rw [show n-i = n-(i+1)+1 by omega, show n-j = n-(j+1)+1 by omega]
    rw [pow_succ u, pow_succ u, pow_succ v, pow_succ v]
    ring
  exact ⟨h,(classify (red ∘ a) hred).mp h⟩

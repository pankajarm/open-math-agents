import OMAStatements.S_mo_156742
import Mathlib

namespace OMA.P156742

open Polynomial

noncomputable abbrev AA : Subalgebra (ZMod 3) (Polynomial (ZMod 3)) :=
  Algebra.adjoin (ZMod 3) ({X ^ 3, X ^ 4} : Set (Polynomial (ZMod 3)))

def Gap (q : Polynomial (ZMod 3)) : Prop := q.coeff 1 = 0 ∧ q.coeff 2 = 0 ∧ q.coeff 5 = 0

lemma gap_mul {a b : Polynomial (ZMod 3)} (ha : Gap a) (hb : Gap b) : Gap (a * b) := by
  obtain ⟨a1, a2, a5⟩ := ha
  obtain ⟨b1, b2, b5⟩ := hb
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, a1, a2, a5, b1, b2, b5]

lemma gap_of_mem {q : Polynomial (ZMod 3)} (hq : q ∈ AA) : Gap q := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X_pow]
  | algebraMap r =>
    refine ⟨?_, ?_, ?_⟩ <;> simp
  | add x y _ _ hx hy =>
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  | mul x y _ _ hx hy => exact gap_mul hx hy

end OMA.P156742

open OMA.P156742 in
theorem OMA.solution : type_of% @OMA.S_mo_156742.main := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨3, Nat.prime_three, AA, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← Subalgebra.fg_iff_finiteType]
    have := Subalgebra.fg_adjoin_finset (R := ZMod 3)
      ({Polynomial.X ^ 3, Polynomial.X ^ 4} : Finset (Polynomial (ZMod 3)))
    simpa using this
  · set x : AA := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩ with hx
    set y : AA := ⟨Polynomial.X ^ 4, Algebra.subset_adjoin (by simp)⟩ with hy
    refine ⟨x ^ 5, ?_, ?_⟩
    · have hrel : x ^ 5 = x * y ^ 3 := by
        apply Subtype.ext
        simp only [hx, hy, SubmonoidClass.coe_pow, Subalgebra.coe_mul]
        ring
      have hrel2 : y ^ 3 = x ^ 4 := by
        apply Subtype.ext
        simp only [hx, hy, SubmonoidClass.coe_pow]
        ring
      set D := KaehlerDifferential.D (ZMod 3) AA
      have h3 : ∀ z : Ω[AA⁄ZMod 3], (3 : ℕ) • z = 0 := by
        intro z
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
        rw [ZMod.natCast_self, zero_smul]
      have e1 : D (x ^ 5) = (5 : ℕ) • (x ^ 4 • D x) := by
        rw [Derivation.leibniz_pow]
      have e2 : D (x * y ^ 3) = (3 : ℕ) • (x • y ^ 2 • D y) + x ^ 4 • D x := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, hrel2, smul_comm x ((3 : ℕ)) ]
      rw [h3, zero_add, ← hrel, e1] at e2
      set m := x ^ 4 • D x
      have hm : m = 0 := by
        have : (5 : ℕ) • m = (3 : ℕ) • m + (2 : ℕ) • m := by rw [← add_smul]
        rw [this, h3, zero_add, two_smul] at e2
        simpa using e2
      rw [e1, hm, smul_zero]
    · intro g hg
      have hg' : (g : Polynomial (ZMod 3)) ^ 3 = Polynomial.X ^ 15 := by
        have := congrArg Subtype.val hg
        simpa [hx, ← pow_mul] using this
      have hexp : Polynomial.expand (ZMod 3) 3 (g : Polynomial (ZMod 3)) =
          Polynomial.expand (ZMod 3) 3 (Polynomial.X ^ 5) := by
        rw [ZMod.expand_card, hg', ZMod.expand_card, ← pow_mul]
      have hg5 := Polynomial.expand_injective (by norm_num) hexp
      have := (gap_of_mem g.2).2.2
      rw [hg5] at this
      simp at this


import OMAStatements.S_arxiv_2202_13259
import Mathlib

namespace OMA.W248

open OMA.S_arxiv_2202_13259

theorem aux (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] (k : ℕ)
    (h1 : ∃ U, UnbiasedFamily V k U) (h2 : ∃ U, UnbiasedFamily W k U) :
    ∃ U, UnbiasedFamily (V × W) k U := by
  obtain ⟨A, hAu, hA⟩ := h1
  obtain ⟨B, hBu, hB⟩ := h2
  refine ⟨fun i => Matrix.kroneckerMap (· * ·) (A i) (B i), ?_, ?_⟩
  · intro i
    rw [Matrix.mem_unitaryGroup_iff]
    have ha := Matrix.mem_unitaryGroup_iff.mp (hAu i)
    have hb := Matrix.mem_unitaryGroup_iff.mp (hBu i)
    rw [Matrix.star_eq_conjTranspose] at ha hb ⊢
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ha, hb,
      Matrix.one_kronecker_one]
  · intro i j hij a b
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    rw [Matrix.kronecker_apply, norm_mul, hA i j hij, hB i j hij, Fintype.card_prod]
    push_cast
    rw [Real.sqrt_mul (by positivity)]
    field_simp

end OMA.W248

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := @OMA.W248.aux

import OMAStatements.S_arxiv_1901_07252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_07252.main := by
  intro Q hQ _ h0 ω ω'
  open OMA.S_arxiv_1901_07252 in
  have h1 : contract Q (leftPol ω) (rightPol ω') = 0 := by
    ext i j
    simp only [contract, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    obtain ⟨a1 | a1, a2 | a2⟩ := a <;> obtain ⟨b1 | b1, b2 | b2⟩ := b <;>
      cases i <;> cases j <;> simp [leftPol, rightPol, wedgePair, h0]
  have h0' : ∀ i j, Q (.inr j) (.inl i) = 0 := fun i j => by
    rw [hQ.apply]; exact h0 i j
  open OMA.S_arxiv_1901_07252 in
  have h2 : contract Q (rightPol ω') (leftPol ω) = 0 := by
    ext i j
    simp only [contract, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    obtain ⟨a1 | a1, a2 | a2⟩ := a <;> obtain ⟨b1 | b1, b2 | b2⟩ := b <;>
      cases i <;> cases j <;> simp [leftPol, rightPol, wedgePair, h0']
  have hs : ∀ A B : OMA.S_arxiv_1901_07252.Polarization,
      OMA.S_arxiv_1901_07252.contract Q (A - B) (A - B) =
      OMA.S_arxiv_1901_07252.contract Q A A - OMA.S_arxiv_1901_07252.contract Q A B
       - OMA.S_arxiv_1901_07252.contract Q B A + OMA.S_arxiv_1901_07252.contract Q B B := by
    intro A B
    ext i j
    simp only [OMA.S_arxiv_1901_07252.contract, Matrix.add_apply, Matrix.sub_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [OMA.S_arxiv_1901_07252.theta, hs, h1, h2, sub_zero, Matrix.add_mul, smul_add]

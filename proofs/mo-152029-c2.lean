import OMAStatements.S_mo_152029_c2
import Mathlib

namespace W152029

open WittVector

/-- In characteristic `p`, the Witt vector `p * x` has coefficient `1` equal to `x₀ ^ p`. -/
theorem coeff_one_p_mul (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p]
    (x : WittVector p R) : ((p : WittVector p R) * x).coeff 1 = x.coeff 0 ^ p := by
  rw [mul_comm, ← verschiebung_frobenius, verschiebung_coeff_succ, coeff_frobenius_charP]

/-- The kernel of `x ↦ x₀` is contained in `p · W(R)` iff Frobenius of `R` is surjective. -/
theorem key (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p] :
    (∀ y : WittVector p R, y.coeff 0 = 0 → ∃ x : WittVector p R, y = (p : WittVector p R) * x) ↔
      Function.Surjective (frobenius R p) := by
  constructor
  · intro h a
    -- `V(a, 0, 0, ...)` has coefficient `1` equal to `a`
    set z : WittVector p R := WittVector.mk p (fun n => if n = 0 then a else 0)
    obtain ⟨x, hx⟩ := h (verschiebung z) (verschiebung_coeff_zero z)
    refine ⟨x.coeff 0, ?_⟩
    have h1 : (verschiebung z).coeff 1 = ((p : WittVector p R) * x).coeff 1 := by rw [hx]
    rw [coeff_one_p_mul, verschiebung_coeff_succ] at h1
    rw [frobenius_def, ← h1]
    simp [z, WittVector.coeff_mk]
  · intro hs y hy
    choose g hg using hs
    -- write `y = V z` with `zₙ = yₙ₊₁`, then `z = F w` coefficientwise
    let w : WittVector p R := WittVector.mk p (fun n => g (y.coeff (n + 1)))
    refine ⟨w, ?_⟩
    rw [mul_comm, ← verschiebung_frobenius]
    ext n
    cases n with
    | zero => rw [verschiebung_coeff_zero, hy]
    | succ n =>
      rw [verschiebung_coeff_succ, coeff_frobenius_charP]
      have := hg (y.coeff (n + 1))
      rw [frobenius_def] at this
      simp only [w, WittVector.coeff_mk]
      exact this.symm

/-- `X` is not a `p`-th power in `𝔽_p[X]`. -/
theorem X_not_pow (p : ℕ) [hp : Fact (Nat.Prime p)] (f : Polynomial (ZMod p)) :
    f ^ p ≠ Polynomial.X := by
  intro h
  have h2 := hp.out.two_le
  by_cases hf : f = 0
  · rw [hf, zero_pow (by omega)] at h
    exact Polynomial.X_ne_zero h.symm
  · have hd := Polynomial.natDegree_pow' (n := p) (p := f)
      (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 hf))
    rw [h, Polynomial.natDegree_X] at hd
    have : p ∣ 1 := ⟨f.natDegree, hd⟩
    have := Nat.le_of_dvd one_pos this
    omega

end W152029

open WittVector in
theorem OMA.solution : type_of% @OMA.S_mo_152029_c2.main := by
  refine ⟨fun p _ R _ _ => W152029.key p R, fun p _ => ?_⟩
  set z : WittVector p (Polynomial (ZMod p)) :=
    WittVector.mk p (fun n => if n = 0 then Polynomial.X else 0)
  refine ⟨verschiebung z, verschiebung_coeff_zero z, ?_, fun x hx => ?_⟩
  · rw [verschiebung_coeff_succ]
    simp [z, WittVector.coeff_mk]
  · have h1 : (verschiebung z).coeff 1 =
        ((p : WittVector p (Polynomial (ZMod p))) * x).coeff 1 := by rw [hx]
    rw [W152029.coeff_one_p_mul, verschiebung_coeff_succ] at h1
    simp only [z, WittVector.coeff_mk, if_true] at h1
    exact W152029.X_not_pow p (x.coeff 0) h1.symm

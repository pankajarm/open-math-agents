import OMAStatements.S_mo_446855
import Mathlib
-- Credit: @pankajarm

namespace OMA.X446855

open OMA.S_mo_446855

def blk (k : ℕ) : Fin k ⊕ Fin k → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def red (k N : ℕ) (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N) :=
  A.map (Int.castRingHom (ZMod N))

theorem iff_bt (k N : ℕ) (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) :
    (∀ i j : Fin k, (N : ℤ) ∣ A (Sum.inr i) (Sum.inl j)) ↔
      (red k N A).BlockTriangular (blk k) := by
  constructor
  · intro h i j hij
    rcases i with i | i <;> rcases j with j | j <;> simp [blk] at hij
    simp only [red, Matrix.map_apply, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)
  · intro h i j
    have := h (i := Sum.inr i) (j := Sum.inl j) (by simp [blk])
    simp only [red, Matrix.map_apply, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

theorem red_mul (k N : ℕ) (A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) :
    red k N (A * B) = red k N A * red k N B := by
  unfold red
  exact Matrix.map_mul

theorem red_one (k N : ℕ) : red k N (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) = 1 := by
  simp [red]

end OMA.X446855

theorem OMA.solution : type_of% @OMA.S_mo_446855.main := by
  intro k N
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_446855.IsBlockCongruence
    rw [OMA.X446855.iff_bt]
    simp only [Matrix.GeneralLinearGroup.coe_one, OMA.X446855.red_one]
    exact Matrix.blockTriangular_one
  · intro M₁ M₂ h1 h2
    unfold OMA.S_mo_446855.IsBlockCongruence at *
    rw [OMA.X446855.iff_bt] at *
    rw [Matrix.GeneralLinearGroup.coe_mul, OMA.X446855.red_mul]
    exact h1.mul h2
  · intro M h
    unfold OMA.S_mo_446855.IsBlockCongruence at *
    rw [OMA.X446855.iff_bt] at *
    have hr : OMA.X446855.red k N M.val * OMA.X446855.red k N (M⁻¹).val = 1 := by
      rw [← OMA.X446855.red_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        OMA.X446855.red_one]
    let _ : Invertible (OMA.X446855.red k N M.val) := invertibleOfRightInverse _ _ hr
    have := Matrix.blockTriangular_inv_of_blockTriangular h
    rwa [Matrix.inv_eq_right_inv hr] at this

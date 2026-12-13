import OMAStatements.S_mo_218485
import Mathlib
-- Credit: @pankajarm

open Matrix in
theorem x212b_dual_apply (n : ℕ) (z y : Fin n → ℤ) :
    (Pi.basisFun ℤ (Fin n)).toDualEquiv z y = z ⬝ᵥ y := by
  have h : (Pi.basisFun ℤ (Fin n)).toDualEquiv z = dotProductEquiv ℤ (Fin n) z := by
    refine (Pi.basisFun ℤ (Fin n)).ext fun j => ?_
    rw [Module.Basis.toDualEquiv_apply, Module.Basis.toDual_apply_left]
    simp [dotProductEquiv]
  rw [h]; rfl

open Matrix in
theorem x212b_part1 (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ) (phi : (Fin n → ℤ) → Module.Dual ℤ (Fin n → ℤ))
    (hphi : ∀ x y, phi x y = x ⬝ᵥ E *ᵥ y) :
    Function.Bijective phi ↔ E.det = 1 ∨ E.det = -1 := by
  have key : phi = (Pi.basisFun ℤ (Fin n)).toDualEquiv ∘ E.vecMul := by
    funext x; apply LinearMap.ext; intro y
    rw [hphi, Function.comp_apply, x212b_dual_apply, dotProduct_mulVec]
  rw [key, EquivLike.comp_bijective, ← Int.isUnit_iff, ← isUnit_iff_isUnit_det]
  constructor
  · intro h; exact vecMul_surjective_iff_isUnit.mp h.2
  · intro h; exact ⟨vecMul_injective_of_isUnit h, vecMul_surjective_iff_isUnit.mpr h⟩

open Matrix in
theorem x212b_part2 (g : ℕ) :
    let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 0 1 (-1) 0
    J.transpose = -J ∧
      (∀ x : Fin g ⊕ Fin g → ℤ, dotProduct x (J.mulVec x) = 0) ∧
      J * J = -1 ∧
      J.det = 1 ∧
      Nonempty ((Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (Fin g ⊕ Fin g → ℤ)) := by
  intro J
  have hT : J.transpose = -J := by
    simp only [J, fromBlocks_transpose, fromBlocks_neg, transpose_zero, transpose_one,
      transpose_neg, neg_zero, neg_neg]
  refine ⟨hT, ?_, ?_, ?_, ⟨(Pi.basisFun ℤ _).toDualEquiv⟩⟩
  · intro x
    have h1 : x ⬝ᵥ J *ᵥ x = -(x ⬝ᵥ J *ᵥ x) := by
      calc x ⬝ᵥ J *ᵥ x = (x ᵥ* J) ⬝ᵥ x := dotProduct_mulVec _ _ _
        _ = (J.transpose *ᵥ x) ⬝ᵥ x := by rw [mulVec_transpose]
        _ = -(x ⬝ᵥ J *ᵥ x) := by rw [hT, neg_mulVec, neg_dotProduct, dotProduct_comm]
    omega
  · simp only [J, fromBlocks_multiply]
    simp [fromBlocks_neg, ← fromBlocks_one]
  · have h2 : J * fromBlocks 1 0 1 1 = fromBlocks 1 1 (-1) 0 := by
      simp only [J, fromBlocks_multiply]; simp
    have h3 := congrArg det h2
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_one₁₁] at h3
    simpa using h3

theorem OMA.solution : type_of% @OMA.S_mo_218485.main := by
  refine ⟨fun n E => ?_, fun g => x212b_part2 g⟩
  exact x212b_part1 n E _ (fun x y => rfl)

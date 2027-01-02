import OMAStatements.S_mo_483677_c2
import Mathlib

namespace P483677
open Polynomial Matrix

theorem alg (m d : ℕ) (lam : Fin m → ℚ) (hd : 1 ≤ d) :
    ((∀ (i : Fin m) (j : Fin d), ∃ z : ℤ, lam i + ((d : ℚ) - 1) / 2 - (j : ℕ) = z) ↔
        ∀ i : Fin m, ∃ z : ℤ, lam i + ((d : ℚ) - 1) / 2 = z) := by
  constructor
  · intro h i
    obtain ⟨z, hz⟩ := h i ⟨0, hd⟩
    exact ⟨z, by simpa using hz⟩
  · intro h i j
    obtain ⟨z, hz⟩ := h i
    exact ⟨z - (j : ℕ), by rw [hz]; push_cast; ring⟩

theorem charpoly_scale {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (c : K) (hc : c ≠ 0) (α : Fin m → K)
    (h : A.charpoly = ∏ i, (X - C (α i))) : (c • A).charpoly = ∏ i, (X - C (α i * c)) := by
  have h1 : (c • A).charmatrix = (C c) • (A.charmatrix.map (Polynomial.compRingHom (C c⁻¹ * X))) := by
    ext1 i j
    by_cases hij : i = j
    · subst hij
      simp only [charmatrix_apply_eq, Matrix.smul_apply, Matrix.map_apply, coe_compRingHom_apply, sub_comp, X_comp, C_comp,
        smul_eq_mul]
      rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    · simp [charmatrix_apply_ne _ _ _ hij]
  have h2 : (A.charmatrix.map (Polynomial.compRingHom (C c⁻¹ * X))).det = A.charpoly.comp (C c⁻¹ * X) := by
    have := RingHom.map_det (Polynomial.compRingHom (C c⁻¹ * X : K[X])) A.charmatrix
    exact this.symm
  rw [Matrix.charpoly, h1, det_smul, h2, h, Polynomial.prod_comp, Fintype.card_fin]
  have : (C c : K[X]) ^ m = ∏ _i : Fin m, C c := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, mul_comm c]

theorem charpoly_block {K : Type} [Field K] {m d : ℕ} (M : Fin d → Matrix (Fin m) (Fin m) K) :
    (blockDiagonal M).charpoly = ∏ j, (M j).charpoly := by
  have : (blockDiagonal M).charmatrix = blockDiagonal fun j => (M j).charmatrix := by
    ext1 ⟨i, j⟩ ⟨i', j'⟩
    by_cases hj : j = j'
    · subst hj
      by_cases hi : i = i'
      · subst hi; simp [charmatrix_apply_eq, blockDiagonal_apply]
      · rw [charmatrix_apply_ne _ _ _ (by simpa using hi)]
        simp [blockDiagonal_apply, charmatrix_apply_ne _ _ _ hi]
    · rw [charmatrix_apply_ne _ _ _ (by simp [hj])]
      simp [blockDiagonal_apply, hj]
  rw [Matrix.charpoly, this, det_blockDiagonal]; rfl

noncomputable def bd {Γ K : Type} [Group Γ] [Field K] (m d : ℕ) (r : Γ →* GL (Fin m) K) (χ : Γ →* Kˣ) :
    Γ →* Matrix (Fin m × Fin d) (Fin m × Fin d) K where
  toFun g := blockDiagonal fun j : Fin d => ((χ g : K) ^ (j : ℕ)) • (r g).1
  map_one' := by
    have : (fun j : Fin d => (((χ 1 : Kˣ) : K) ^ (j : ℕ)) • (r 1).1) = 1 := by ext1 j; simp
    rw [this, blockDiagonal_one]
  map_mul' g h := by
    rw [← blockDiagonal_mul]
    congr 1; ext1 j
    simp [mul_pow, smul_smul, mul_comm]

theorem exists_rep (Γ K : Type) [Group Γ] [Field K] (m d : ℕ) (r : Γ →* GL (Fin m) K) (χ : Γ →* Kˣ) :
      ∃ ρ : Γ →* GL (Fin m × Fin d) K, ∀ (g : Γ) (α : Fin m → K),
        (r g).1.charpoly = ∏ i, (X - C (α i)) →
          (ρ g).1.charpoly = ∏ i, ∏ j : Fin d, (X - C (α i * (χ g : K) ^ (j : ℕ))) := by
  refine ⟨(bd m d r χ).toHomUnits, fun g α h => ?_⟩
  show (blockDiagonal fun j : Fin d => ((χ g : K) ^ (j : ℕ)) • (r g).1).charpoly = _
  rw [charpoly_block, Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => charpoly_scale _ _ (pow_ne_zero _ (χ g).ne_zero) α h

noncomputable def un (K : Type) [Field K] : Multiplicative K →* Matrix (Fin 2) (Fin 2) K where
  toFun x := !![1, x.toAdd; 0, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, add_comm]

theorem nonsplit (K : Type) [Field K] : ∃ (Γ : Type) (_ : Group Γ) (ρ ρ' : Γ →* GL (Fin 2) K),
      (∀ g, (ρ g).1.charpoly = (ρ' g).1.charpoly) ∧ ¬ ∃ h, ∀ g, h * ρ g * h⁻¹ = ρ' g := by
  refine ⟨Multiplicative K, inferInstance, (un K).toHomUnits, 1, fun g => ?_, ?_⟩
  · show (!![1, g.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) K).charpoly = (1 : Matrix (Fin 2) (Fin 2) K).charpoly
    rw [charpoly_fin_two, charpoly_fin_two]
    simp [trace_fin_two, det_fin_two]
    try rw [one_add_one_eq_two, map_ofNat]
  · rintro ⟨h, hh⟩
    have h1 := hh (Multiplicative.ofAdd 1)
    have h2 : (un K).toHomUnits (Multiplicative.ofAdd 1) = 1 := by
      have : h * (un K).toHomUnits (Multiplicative.ofAdd 1) * h⁻¹ = 1 := h1
      rw [mul_inv_eq_one] at this
      exact mul_eq_left.1 this
    have h3 : ((un K).toHomUnits (Multiplicative.ofAdd 1)).1 0 1 = (1 : Matrix (Fin 2) (Fin 2) K) 0 1 := by rw [h2]; rfl
    have h4 : (!![1, (1 : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 1 = (1 : Matrix (Fin 2) (Fin 2) K) 0 1 := h3
    simp at h4

end P483677

theorem OMA.solution : type_of% @OMA.S_mo_483677_c2.main := ⟨P483677.alg, P483677.exists_rep, P483677.nonsplit⟩

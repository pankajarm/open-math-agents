import OMAStatements.S_mo_312483
import Mathlib

open Matrix in
theorem OMA.S_mo_312483.dual_iff_aux {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℤ) :
    OMA.S_mo_312483.dualLattice A y ↔ ∀ k, 0 ≤ (y ᵥ* A) k := by
  have key : ∀ x : Fin d → ℝ, (fun i => (y i : ℝ)) ⬝ᵥ (OMA.S_mo_312483.realMatrix A *ᵥ x)
      = ∑ k, ((y ᵥ* A) k : ℝ) * x k := by
    intro x
    rw [dotProduct_mulVec]
    simp only [dotProduct, vecMul, OMA.S_mo_312483.realMatrix, Matrix.map_apply,
      Int.coe_castRingHom]
    push_cast
    rfl
  constructor
  · intro h k
    have hk := h (Pi.single k 1) (fun i => by
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi])
    rw [key] at hk
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hk
    exact_mod_cast hk
  · intro h x hx
    rw [key]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast h k) (hx k)

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  have hrow : ∀ j, B j ᵥ* A = Pi.single j 1 := by
    intro j
    ext k
    have := congrFun (congrFun hBA j) k
    rw [mul_apply] at this
    rw [← one_eq_pi_single, ← this]
    simp [vecMul, dotProduct]
  refine ⟨fun j => B j, A *ᵥ (fun _ => 1), fun j => ⟨?_, ?_⟩, fun y => ?_⟩
  · rw [OMA.S_mo_312483.dual_iff_aux, hrow]
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  · rw [dotProduct_comm, dotProduct_mulVec, hrow, single_dotProduct, one_mul]
  · rw [OMA.S_mo_312483.dual_iff_aux]
    constructor
    · intro h
      refine ⟨fun k => ((y ᵥ* A) k).toNat, ?_⟩
      have hc : (fun k => ((((y ᵥ* A) k).toNat : ℕ) : ℤ)) = y ᵥ* A := by
        funext k; exact Int.toNat_of_nonneg (h k)
      have : (∑ j, ((((y ᵥ* A) j).toNat : ℕ) : ℤ) • B j) = (y ᵥ* A) ᵥ* B := by
        rw [vecMul_eq_sum (y ᵥ* A) B]
        exact Finset.sum_congr rfl fun j _ => by rw [Int.toNat_of_nonneg (h j)]
      rw [this, vecMul_vecMul, hAB, vecMul_one]
    · rintro ⟨c, rfl⟩
      intro k
      rw [← vecMul_eq_sum (fun j => (c j : ℤ)) B, vecMul_vecMul, hBA, vecMul_one]
      exact Int.natCast_nonneg _

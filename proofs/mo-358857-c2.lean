import OMAStatements.S_mo_358857_c2
import Mathlib

namespace P_mo_358857


theorem T : ∀ (Λ A : Type) [CommRing Λ] [Ring A] [Algebra Λ A] (u : Module.Basis ℤ Λ A) (c : ℤ → ℤ → Λˣ),
    (∀ m n, u m * u n = (c m n : Λ) • u (m + n)) →
    ∃ (φ : AddMonoidAlgebra Λ ℤ ≃ₐ[Λ] A) (w : ℤ → Λˣ), ∀ n, φ (AddMonoidAlgebra.single n 1) = (w n : Λ) • u n := by
  intro Λ A _ _ _ u c h
  -- unit
  have e1 : (((c 0 0)⁻¹ : Λˣ) : Λ) • u 0 = 1 := by
    set e : A := (((c 0 0)⁻¹ : Λˣ) : Λ) • u 0 with he
    have h0 : ∀ n, u 0 * u n = (c 0 0 : Λ) • u n := by
      intro n
      have a1 : u 0 * (u 0 * u n) = (c 0 0 : Λ) • (u 0 * u n) := by
        rw [← mul_assoc, h 0 0, smul_mul_assoc, add_zero]
      have a2 : u 0 * u n = (c 0 n : Λ) • u n := by rw [h, zero_add]
      rw [a2, mul_smul_comm, a2, smul_smul, smul_smul] at a1
      have a3 := congrArg (fun t => u.repr t n) a1
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at a3
      have : (c 0 n : Λ) = c 0 0 := (c 0 n).isUnit.mul_right_cancel a3
      rw [a2, this]
    have hl : LinearMap.mulLeft Λ e = LinearMap.id := by
      refine u.ext fun n => ?_
      rw [LinearMap.mulLeft_apply, he, smul_mul_assoc, h0, smul_smul, Units.inv_mul, one_smul, LinearMap.id_apply]
    have := LinearMap.congr_fun hl 1
    simpa using this
  have hu0 : u 0 = (c 0 0 : Λ) • (1 : A) := by rw [← e1, smul_smul, Units.mul_inv, one_smul]
  have scal : ∀ (r : Λˣ), IsUnit ((r : Λ) • (1 : A)) := fun r => by
    rw [← Algebra.algebraMap_eq_smul_one]; exact r.isUnit.map _
  have r1 : IsUnit (u 1 * u (-1)) := by rw [h, add_neg_cancel, hu0, smul_smul, ← Units.val_mul]; exact scal _
  have r2 : IsUnit (u (-1) * u 1) := by rw [h, neg_add_cancel, hu0, smul_smul, ← Units.val_mul]; exact scal _
  have hU : IsUnit (u 1) := by
    obtain ⟨x, hx⟩ := r1.exists_right_inv
    obtain ⟨y, hy⟩ := r2.exists_left_inv
    exact isUnit_iff_exists_and_exists.2 ⟨⟨_, by rw [← mul_assoc]; exact hx⟩, ⟨_, by rw [mul_assoc]; exact hy⟩⟩
  obtain ⟨U, hU⟩ := hU
  have pw : ∀ n : ℤ, ∃ w : Λˣ, ((U ^ n : Aˣ) : A) = (w : Λ) • u n := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨(c 0 0)⁻¹, by rw [e1]; simp⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w * c n 1, by rw [zpow_add_one, Units.val_mul, hw, hU, smul_mul_assoc, h, smul_smul, Units.val_mul]⟩
    | pred n ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w * (c (-n - 1) 1)⁻¹, ?_⟩
      have : ((U ^ (-(n:ℤ) - 1) : Aˣ) : A) * U = (((w * (c (-n - 1) 1)⁻¹ : Λˣ) : Λ) • u (-n - 1)) * U := by
        rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, hw, hU, smul_mul_assoc, h, smul_smul, ← Units.val_mul,
          inv_mul_cancel_right, sub_add_cancel]
      exact U.isUnit.mul_right_cancel this
  choose w hw using pw
  let φ : AddMonoidAlgebra Λ ℤ →ₐ[Λ] A := AddMonoidAlgebra.lift Λ A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ U))
  have hφ : ∀ n, φ (AddMonoidAlgebra.single n 1) = (w n : Λ) • u n := by
    intro n
    rw [← hw]
    refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
    rw [one_smul]
    simp [zpowersHom_apply]
  let v := u.unitsSMul w
  have hv : ∀ n, v n = (w n : Λ) • u n := fun n => by simp [v, Module.Basis.unitsSMul_apply, Units.smul_def]
  have bij : Function.Bijective φ := by
    let s : Module.Basis ℤ Λ (AddMonoidAlgebra Λ ℤ) := AddMonoidAlgebra.basis ℤ Λ
    have hs : φ.toLinearMap = (s.equiv v (Equiv.refl ℤ)).toLinearMap := by
      refine s.ext fun n => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hv, ← hφ]
      simp [s]
    have : (φ : AddMonoidAlgebra Λ ℤ → A) = s.equiv v (Equiv.refl ℤ) := funext fun x => LinearMap.congr_fun hs x
    rw [this]; exact LinearEquiv.bijective _
  exact ⟨AlgEquiv.ofBijective φ bij, w, hφ⟩

end P_mo_358857

theorem OMA.solution : type_of% @OMA.S_mo_358857_c2.main := P_mo_358857.T

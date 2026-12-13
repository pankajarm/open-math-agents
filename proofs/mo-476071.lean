import OMAStatements.S_mo_476071
import Mathlib
-- Credit: @pankajarm

namespace X198w6D

noncomputable abbrev L2 := lp (fun _ : ℤ => ℂ) 2

theorem two_pos : 0 < ((2 : ENNReal)).toReal := by norm_num

theorem memW (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (x : L2) :
    Memℓp (fun i => c i * (x : ℤ → ℂ) (σ i)) 2 := by
  rw [memℓp_gen_iff two_pos]
  have hx := (memℓp_gen_iff two_pos).1 x.2
  have : (fun i => ‖c i * (x : ℤ → ℂ) (σ i)‖ ^ ((2 : ENNReal)).toReal) =
      (fun j => ‖(x : ℤ → ℂ) j‖ ^ ((2 : ENNReal)).toReal) ∘ σ := by
    funext i; simp [hc i]
  rw [this]
  exact (σ.summable_iff).2 hx

noncomputable def W (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨fun i => c i * (x : ℤ → ℂ) (σ i), memW σ c hc x⟩
  map_add' x y := by
    apply lp.ext; funext i
    simp only [lp.coeFn_add, Pi.add_apply]
    show c i * ((x : ℤ → ℂ) (σ i) + (y : ℤ → ℂ) (σ i)) = c i * (x : ℤ → ℂ) (σ i) + c i * (y : ℤ → ℂ) (σ i)
    ring
  map_smul' a x := by
    apply lp.ext; funext i
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    show c i * (a * (x : ℤ → ℂ) (σ i)) = a * (c i * (x : ℤ → ℂ) (σ i))
    ring

theorem W_apply (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (x : L2) (i : ℤ) :
    (W σ c hc x : ℤ → ℂ) i = c i * (x : ℤ → ℂ) (σ i) := rfl

theorem W_norm (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (x : L2) :
    ‖W σ c hc x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos]
  congr 1
  simp only [W_apply, norm_mul, hc, one_mul]
  exact σ.tsum_eq (fun j => ‖(x : ℤ → ℂ) j‖ ^ ((2 : ENNReal)).toReal)

theorem inv_norm (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (i : ℤ) :
    ‖(c (σ.symm i))⁻¹‖ = 1 := by
  rw [norm_inv, hc]; norm_num

theorem W_surj (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    Function.Surjective (W σ c hc) := by
  intro y
  refine ⟨W σ.symm (fun i => (c (σ.symm i))⁻¹) (inv_norm σ c hc) y, ?_⟩
  apply lp.ext; funext i
  rw [W_apply, W_apply]
  simp only [Equiv.symm_apply_apply]
  have : c i ≠ 0 := by
    intro h; have := hc i; rw [h, norm_zero] at this; exact zero_ne_one this
  field_simp

noncomputable def U (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) : L2 ≃ₗᵢ[ℂ] L2 :=
  LinearIsometryEquiv.ofSurjective ⟨W σ c hc, W_norm σ c hc⟩ (W_surj σ c hc)

theorem U_apply (σ : ℤ ≃ ℤ) (c : ℤ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (x : L2) (i : ℤ) :
    (U σ c hc x : ℤ → ℂ) i = c i * (x : ℤ → ℂ) (σ i) := rfl

theorem one_norm : ∀ _ : ℤ, ‖(1 : ℂ)‖ = 1 := fun _ => norm_one

theorem phase_norm (θ : ℝ) (i : ℤ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * θ) * i)‖ = 1 := by
  rw [Complex.norm_exp]
  have : (-(2 * Real.pi * Complex.I * θ) * (i : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero]

end X198w6D

open X198w6D in
theorem OMA.solution : type_of% @OMA.S_mo_476071.main := by
  intro θ
  refine ⟨U (Equiv.subRight 1) (fun _ => 1) one_norm,
    U (Equiv.refl ℤ) (fun i => Complex.exp (-(2 * Real.pi * Complex.I * θ) * i)) (phase_norm θ),
    fun x => ?_⟩
  apply lp.ext; funext i
  rw [lp.coeFn_smul, Pi.smul_apply, U_apply, U_apply, U_apply, U_apply]
  simp only [Equiv.subRight_apply, Equiv.refl_apply, one_mul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

import OMAStatements.S_mo_194849
import Mathlib

namespace OMA.S_mo_194849.Sol

open OMA.S_mo_194849

noncomputable def L : V →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi (fun i : Fin 2 => LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (i.succ))

theorem L_apply (v : V) (i : Fin 2) : L v i = v i.succ := rfl

theorem L_surj : Function.Surjective L := by
  intro w
  refine ⟨![0, w 0, w 1], ?_⟩
  funext i
  fin_cases i <;> rfl

theorem inv_eq : invariants rho = LinearMap.ker L := by
  ext v
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h
    have h1 := congrFun (h (Multiplicative.ofAdd ((1:ℝ), (0:ℝ)))) 0
    have h2 := congrFun (h (Multiplicative.ofAdd ((0:ℝ), (1:ℝ)))) 0
    simp [rho, rhoFun] at h1 h2
    funext i
    fin_cases i
    · simpa [L_apply] using h1
    · simpa [L_apply] using h2
  · intro h g
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp only [L_apply] at h1 h2
    funext i
    fin_cases i
    · simp [rho, rhoFun]
      simp at h1 h2
      rw [h1, h2]; ring
    · rfl
    · rfl

theorem e0_eq (g : Multiplicative (ℝ × ℝ)) (v : V) :
    rho g v = v + ((Multiplicative.toAdd g).1 * v 1 + (Multiplicative.toAdd g).2 * v 2) •
      Pi.single (M := fun _ : Fin 3 => ℝ) 0 1 := by
  funext i
  fin_cases i <;> simp [rho, rhoFun]
  ring

theorem dinv_eq : dualInvariants rho =
    LinearMap.ker (Module.Dual.eval ℝ V (Pi.single (M := fun _ : Fin 3 => ℝ) 0 1)) := by
  ext φ
  simp only [dualInvariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, Module.Dual.eval_apply]
  constructor
  · intro h
    have h1 := LinearMap.congr_fun (h (Multiplicative.ofAdd ((1:ℝ), (0:ℝ)))⁻¹)
      (![0, 1, 0] : V)
    simp only [dualMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, inv_inv,
      e0_eq, map_add, map_smul] at h1
    simpa using h1
  · intro h g
    apply LinearMap.ext
    intro v
    simp only [dualMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, e0_eq,
      map_add, map_smul, h, smul_zero, add_zero]

end OMA.S_mo_194849.Sol

theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  refine ⟨fun g h => ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    funext i
    fin_cases i <;> simp [OMA.S_mo_194849.rho, OMA.S_mo_194849.rhoFun] <;> ring
  · apply LinearMap.ext
    intro v
    funext i
    fin_cases i <;> simp [OMA.S_mo_194849.rho, OMA.S_mo_194849.rhoFun]
  · rw [OMA.S_mo_194849.Sol.inv_eq, OMA.S_mo_194849.Sol.dinv_eq]
    have h1 := LinearMap.finrank_range_add_finrank_ker OMA.S_mo_194849.Sol.L
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (Module.Dual.eval ℝ OMA.S_mo_194849.V (Pi.single (M := fun _ : Fin 3 => ℝ) 0 1))
    rw [LinearMap.range_eq_top.mpr OMA.S_mo_194849.Sol.L_surj, finrank_top] at h1
    have hs : Function.Surjective
        (Module.Dual.eval ℝ OMA.S_mo_194849.V (Pi.single (M := fun _ : Fin 3 => ℝ) 0 1)) := by
      intro c
      refine ⟨c • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0, ?_⟩
      simp
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Subspace.dual_finrank_eq] at h2
    simp at h1 h2
    omega

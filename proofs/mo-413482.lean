import OMAStatements.S_mo_413482
import Mathlib

open OMA.S_mo_413482 in
noncomputable def OMA.D413482.psi : Sp4 →* (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ˣ :=
  (Units.map (((Int.castRingHom ℚ).mapMatrix.toMonoidHom).comp
    (Matrix.symplecticGroup (Fin 2) ℤ).subtype)).comp (toUnits : Sp4 ≃* Sp4ˣ).toMonoidHom

open OMA.S_mo_413482 in
theorem OMA.D413482.psi_val (B : Sp4) : ((OMA.D413482.psi B : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ˣ) : Matrix _ _ ℚ) = toQ (B : Matrix _ _ ℤ) := rfl

noncomputable def OMA.D413482.d : Fin 2 ⊕ Fin 2 → ℚ := fun i => Sum.elim (fun _ => 2) (fun _ => 1) i

noncomputable def OMA.D413482.g : GL (Fin 2 ⊕ Fin 2) ℚ where
  val := Matrix.diagonal OMA.D413482.d
  inv := Matrix.diagonal (fun i => (OMA.D413482.d i)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; funext i
    rcases i with i | i <;> simp [OMA.D413482.d]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; funext i
    rcases i with i | i <;> simp [OMA.D413482.d]

open OMA.S_mo_413482 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413482.main) := by
  intro h
  let psi := OMA.D413482.psi
  let g := OMA.D413482.g
  let G₂ : Subgroup Sp4 := Subgroup.comap psi (Subgroup.map ((MulAut.conj g).toMonoidHom.comp psi) ⊤)
  have hG : ∀ B : Sp4, B ∈ G₂ ↔ ∃ A ∈ (⊤ : Subgroup Sp4), toQ (B : Matrix _ _ ℤ) =
      (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix _ _ ℚ) := by
    intro B
    simp only [G₂, Subgroup.mem_comap, Subgroup.mem_map, Subgroup.mem_top, true_and]
    constructor
    · rintro ⟨A, hA⟩
      refine ⟨A, ?_⟩
      have := congrArg (fun u : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ˣ => u.val) hA
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Units.val_mul] at this
      exact this.symm
    · rintro ⟨A, hA⟩
      refine ⟨A, ?_⟩
      apply Units.ext
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Units.val_mul]
      exact hA.symm
  have hidx := h ⊤ G₂ g hG
  rw [Subgroup.index_top] at hidx
  have htop : G₂ = ⊤ := Subgroup.index_eq_one.mp hidx.symm
  have hJ : (⟨Matrix.J (Fin 2) ℤ, SymplecticGroup.J_mem _ _⟩ : Sp4) ∈ G₂ := htop ▸ Subgroup.mem_top _
  obtain ⟨A, -, hA⟩ := (hG _).mp hJ
  have h2 : toQ (Matrix.J (Fin 2) ℤ) * (g : Matrix _ _ ℚ) = (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) := by
    rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Units.val_mul g⁻¹ g, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have h3 := congrFun (congrFun h2 (Sum.inl 0)) (Sum.inr 0)
  simp [g, OMA.D413482.g, OMA.D413482.d, toQ, Matrix.J, Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
  have h4 : ((-1 : ℤ) : ℚ) = ((2 * A.1 (Sum.inl 0) (Sum.inr 0) : ℤ) : ℚ) := by push_cast; linarith
  have h5 := Int.cast_injective h4
  omega

import OMAStatements.S_mo_233145
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

abbrev OMA.V233145 := Fin 2 → ZMod 2
abbrev OMA.G233145 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)

noncomputable def OMA.rho233145 : OMA.G233145 →* (OMA.V233145 →ₗ[ZMod 2] OMA.V233145) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) (ZMod 2) ≃ₐ[ZMod 2] Module.End (ZMod 2) OMA.V233145).toRingEquiv.toMonoidHom.comp
    (Units.coeHom _)

theorem OMA.rho_apply_233145 (g : OMA.G233145) (v : OMA.V233145) :
    OMA.rho233145 g v = (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v := rfl

noncomputable def OMA.bb233145 : Module.Basis (Fin 2 × Fin 2) (ZMod 2) (OMA.V233145 ⊗[ZMod 2] OMA.V233145) :=
  (Pi.basisFun (ZMod 2) (Fin 2)).tensorProduct (Pi.basisFun (ZMod 2) (Fin 2))

theorem OMA.repr_tmul_233145 (u v : OMA.V233145) (i j : Fin 2) :
    OMA.bb233145.repr (u ⊗ₜ v) (i, j) = u i * v j := by
  simp [OMA.bb233145, mul_comm]

theorem OMA.ext_233145 (x y : OMA.V233145 ⊗[ZMod 2] OMA.V233145)
    (h : ∀ i j, OMA.bb233145.repr x (i, j) = OMA.bb233145.repr y (i, j)) : x = y := by
  apply OMA.bb233145.repr.injective
  ext ⟨i, j⟩
  exact h i j

def OMA.e0_233145 : OMA.V233145 := ![1, 0]
def OMA.e1_233145 : OMA.V233145 := ![0, 1]

noncomputable def OMA.w233145 : OMA.V233145 ⊗[ZMod 2] OMA.V233145 :=
  OMA.e0_233145 ⊗ₜ OMA.e1_233145 + OMA.e1_233145 ⊗ₜ OMA.e0_233145

theorem OMA.arith_233145 : ∀ a b c d : ZMod 2,
    (a * c + c * a = (a * d + b * c) * 0) ∧
    (a * d + c * b = (a * d + b * c) * 1) ∧
    (b * c + d * a = (a * d + b * c) * 1) ∧
    (b * d + d * b = (a * d + b * c) * 0) := by decide

theorem OMA.sym_233145 (u v : OMA.V233145) :
    u ⊗ₜ v + v ⊗ₜ u = (u 0 * v 1 + u 1 * v 0) • OMA.w233145 := by
  apply OMA.ext_233145
  intro i j
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, OMA.repr_tmul_233145,
    OMA.w233145, smul_eq_mul]
  have h := OMA.arith_233145 (u 0) (u 1) (v 0) (v 1)
  fin_cases i <;> fin_cases j <;> simp [OMA.e0_233145, OMA.e1_233145] <;> simp_all

theorem OMA.tensorRep_apply_233145 (g : OMA.G233145) (u v : OMA.V233145) :
    OMA.S_mo_233145.tensorRep (ZMod 2) OMA.G233145 OMA.V233145 OMA.V233145 OMA.rho233145
      OMA.rho233145 g (u ⊗ₜ v) = (OMA.rho233145 g u) ⊗ₜ (OMA.rho233145 g v) := rfl

theorem OMA.inv_233145 :
    OMA.S_mo_233145.IsInvariant (ZMod 2) OMA.G233145 (OMA.V233145 ⊗[ZMod 2] OMA.V233145)
      (OMA.S_mo_233145.tensorRep (ZMod 2) OMA.G233145 OMA.V233145 OMA.V233145 OMA.rho233145
        OMA.rho233145) (Submodule.span (ZMod 2) {OMA.w233145}) := by
  intro g x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have h1 : OMA.S_mo_233145.tensorRep (ZMod 2) OMA.G233145 OMA.V233145 OMA.V233145 OMA.rho233145
      OMA.rho233145 g OMA.w233145 = (OMA.rho233145 g OMA.e0_233145 0 * OMA.rho233145 g OMA.e1_233145 1 +
        OMA.rho233145 g OMA.e0_233145 1 * OMA.rho233145 g OMA.e1_233145 0) • OMA.w233145 := by
    unfold OMA.w233145
    rw [map_add, OMA.tensorRep_apply_233145, OMA.tensorRep_apply_233145]
    exact OMA.sym_233145 _ _
  rw [LinearMap.map_smul, h1]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

def OMA.Sm233145 : OMA.G233145 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩
def OMA.Am233145 : OMA.G233145 := ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩
def OMA.Bm233145 : OMA.G233145 := ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩

theorem OMA.reach_233145 (v : OMA.V233145) (hv : v ≠ 0) :
    ∃ g h : OMA.G233145, OMA.rho233145 g v = OMA.e0_233145 ∧ OMA.rho233145 h v = OMA.e1_233145 := by
  have hv' : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  generalize v 0 = a at hv'
  generalize v 1 = b at hv'
  subst hv'
  simp only [OMA.rho_apply_233145]
  fin_cases a <;> fin_cases b
  · exact absurd (by decide) hv
  · exact ⟨OMA.Sm233145, 1, by decide, by decide⟩
  · exact ⟨1, OMA.Sm233145, by decide, by decide⟩
  · exact ⟨OMA.Bm233145, OMA.Am233145, by decide, by decide⟩

theorem OMA.simple_233145 :
    OMA.S_mo_233145.IsSimpleRep (ZMod 2) OMA.G233145 OMA.V233145 OMA.rho233145 := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨g, h, hg, hh⟩ := OMA.reach_233145 v hv0
  have h0 : OMA.e0_233145 ∈ W := hg ▸ hW g v hvW
  have h1 : OMA.e1_233145 ∈ W := hh ▸ hW h v hvW
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • OMA.e0_233145 + x 1 • OMA.e1_233145 := by
    funext i; fin_cases i <;> simp [OMA.e0_233145, OMA.e1_233145]
  rw [hx]
  exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)

theorem OMA.w_ne_zero_233145 : OMA.w233145 ≠ 0 := by
  intro h
  have := congrArg (fun x => OMA.bb233145.repr x (0, 1)) h
  simp [OMA.w233145, OMA.repr_tmul_233145, OMA.e0_233145, OMA.e1_233145] at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  intro hmain
  have hss := hmain (ZMod 2) OMA.G233145 OMA.V233145 OMA.rho233145 OMA.simple_233145
  obtain ⟨U, hU, hc⟩ := hss _ OMA.inv_233145
  set T := OMA.S_mo_233145.tensorRep (ZMod 2) OMA.G233145 OMA.V233145 OMA.V233145 OMA.rho233145
      OMA.rho233145 OMA.Sm233145 with hT
  have hS0 : OMA.rho233145 OMA.Sm233145 OMA.e0_233145 = OMA.e1_233145 := by
    rw [OMA.rho_apply_233145]; decide
  have hS1 : OMA.rho233145 OMA.Sm233145 OMA.e1_233145 = OMA.e0_233145 := by
    rw [OMA.rho_apply_233145]; decide
  have hT01 : T (OMA.e0_233145 ⊗ₜ OMA.e1_233145) = OMA.e1_233145 ⊗ₜ OMA.e0_233145 := by
    rw [hT, OMA.tensorRep_apply_233145, hS0, hS1]
  have hTw : T OMA.w233145 = OMA.w233145 := by
    rw [hT, OMA.w233145, map_add, OMA.tensorRep_apply_233145, OMA.tensorRep_apply_233145, hS0, hS1,
      add_comm]
  have hmem : OMA.e0_233145 ⊗ₜ OMA.e1_233145 ∈ Submodule.span (ZMod 2) {OMA.w233145} ⊔ U := by
    rw [hc.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hw : OMA.w233145 = (c + c) • OMA.w233145 + (z + T z) := by
    have e1 : OMA.w233145 = OMA.e0_233145 ⊗ₜ OMA.e1_233145 + T (OMA.e0_233145 ⊗ₜ OMA.e1_233145) := by
      rw [hT01]; rfl
    conv_lhs => rw [e1, ← hyz, map_add, map_smul, hTw]
    rw [add_smul]
    abel
  have hcc : c + c = 0 := by fin_cases c <;> decide
  rw [hcc, zero_smul, zero_add] at hw
  have hwU : OMA.w233145 ∈ U := by
    rw [hw]; exact U.add_mem hz (hU OMA.Sm233145 z hz)
  have hwW : OMA.w233145 ∈ Submodule.span (ZMod 2) {OMA.w233145} := Submodule.mem_span_singleton_self _
  have : OMA.w233145 ∈ Submodule.span (ZMod 2) {OMA.w233145} ⊓ U := ⟨hwW, hwU⟩
  rw [hc.inf_eq_bot, Submodule.mem_bot] at this
  exact OMA.w_ne_zero_233145 this

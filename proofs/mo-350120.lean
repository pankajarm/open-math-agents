import OMAStatements.S_mo_350120

namespace OMA.S_mo_350120.Sol5

open DualNumber TrivSqZeroExt

variable {K : Type*} [Field K]

theorem hD (D : Derivation K (DualNumber K) (DualNumber K)) (x : DualNumber K) :
    D x = x.snd • D ε := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x, inr_eq_smul_eps, ← algebraMap_eq_inl]
  rw [map_add, Derivation.map_algebraMap, D.map_smul, zero_add]

theorem dext {D1 D2 : Derivation K (DualNumber K) (DualNumber K)} (h : D1 ε = D2 ε) :
    D1 = D2 := by
  refine Derivation.ext fun x => ?_
  rw [hD D1, hD D2, h]

theorem hfst (D : Derivation K (DualNumber K) (DualNumber K)) : (2 : K) * (D ε).fst = 0 := by
  have h := D.leibniz ε ε
  rw [eps_mul_eps, map_zero] at h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp only [snd_zero, snd_add, smul_eq_mul, DualNumber.snd_mul, fst_eps, snd_eps] at h2
  linear_combination -h2

def mkD (v : DualNumber K) (hv : (2 : K) * v.fst = 0) :
    Derivation K (DualNumber K) (DualNumber K) :=
  Derivation.mk' ((TrivSqZeroExt.sndHom K K).smulRight v) (by
    intro a b
    simp only [LinearMap.smulRight_apply, TrivSqZeroExt.sndHom_apply, smul_eq_mul]
    ext
    · simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
        DualNumber.snd_mul, smul_eq_mul]
      ring
    · simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_add,
        DualNumber.snd_mul, smul_eq_mul]
      linear_combination -(a.snd * b.snd) * hv)

theorem mkD_eps (v : DualNumber K) (hv : (2 : K) * v.fst = 0) : mkD v hv ε = v := by
  simp [mkD]

end OMA.S_mo_350120.Sol5

open OMA.S_mo_350120.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_350120.main := by
  intro K _
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · let e : Derivation K (DualNumber K) (DualNumber K) ≃ₗ[K] K :=
      { toFun := fun D => (D DualNumber.eps).snd
        map_add' := fun D1 D2 => by simp
        map_smul' := fun c D => by simp
        invFun := fun b => mkD (TrivSqZeroExt.inr b) (by simp)
        left_inv := fun D => by
          apply dext
          rw [mkD_eps]
          ext
          · have := hfst D
            simp only [TrivSqZeroExt.fst_inr]
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h h2
            · exact h.symm
          · simp
        right_inv := fun b => by
          simp only [mkD_eps, TrivSqZeroExt.snd_inr] }
    rw [e.finrank_eq, Module.finrank_self]
  · let e : Derivation K (DualNumber K) (DualNumber K) ≃ₗ[K] K × K :=
      { toFun := fun D => ((D DualNumber.eps).fst, (D DualNumber.eps).snd)
        map_add' := fun D1 D2 => by simp
        map_smul' := fun c D => by simp
        invFun := fun p => mkD (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2) (by rw [h2]; simp)
        left_inv := fun D => by
          apply dext
          rw [mkD_eps]
          exact TrivSqZeroExt.inl_fst_add_inr_snd_eq _
        right_inv := fun p => by
          simp only [mkD_eps]
          simp }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

import OMAStatements.S_mo_176867
import Mathlib

namespace OMA.P176867

open TensorProduct

abbrev R4 := ZMod 4
abbrev Cx := Subalgebra.centralizer (ZMod 4) ({OMA.S_mo_176867.x₀} : Set (Module.End (ZMod 4) (Fin 2 → ZMod 4)))

def e1 : Fin 2 → ZMod 4 := Pi.single 1 1

lemma x0_apply (v : Fin 2 → ZMod 4) : OMA.S_mo_176867.x₀ v = ![0, 2 * v 1] := by
  ext i
  fin_cases i <;> simp [OMA.S_mo_176867.x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma two_entry (M : Cx) : 2 * ((M : Module.End (ZMod 4) (Fin 2 → ZMod 4)) e1 0) = 0 := by
  have h := (Subalgebra.mem_centralizer_iff (ZMod 4)).1 M.2 OMA.S_mo_176867.x₀ rfl
  have h2 := congrArg (fun F : Module.End (ZMod 4) (Fin 2 → ZMod 4) => F e1 0) h
  simp only [Module.End.mul_apply] at h2
  rw [x0_apply, x0_apply] at h2
  have he : (2 : ZMod 4) • e1 = ![0, 2 * e1 1] := by
    ext i; fin_cases i <;> simp [e1]
  have : ![0, 2 * e1 1] = (2 : ZMod 4) • e1 := he.symm
  rw [this, map_smul] at h2
  simpa using h2.symm

def hh (a : ZMod 4) : ZMod 4 := ((a.val / 2 : ℕ) : ZMod 4)

lemma key_add (a a' b : ZMod 4) (ha : 2 * a = 0) (ha' : 2 * a' = 0) :
    2 * hh (a + a') * hh b = 2 * hh a * hh b + 2 * hh a' * hh b := by
  revert a a' b; decide

lemma key_smul (r a b : ZMod 4) (ha : 2 * a = 0) :
    2 * hh (r * a) * hh b = r * (2 * hh a * hh b) := by
  revert r a b; decide

lemma key_add2 (a b b' : ZMod 4) (hb : 2 * b = 0) (hb' : 2 * b' = 0) :
    2 * hh a * hh (b + b') = 2 * hh a * hh b + 2 * hh a * hh b' := by
  revert a b b'; decide

lemma key_smul2 (r a b : ZMod 4) (hb : 2 * b = 0) :
    2 * hh a * hh (r * b) = r * (2 * hh a * hh b) := by
  revert r a b; decide

noncomputable def ent (M : Cx) : ZMod 4 := (M : Module.End (ZMod 4) (Fin 2 → ZMod 4)) e1 0

noncomputable def Bil : Cx →ₗ[ZMod 4] Cx →ₗ[ZMod 4] ZMod 4 :=
  LinearMap.mk₂ (ZMod 4) (fun M N => 2 * hh (ent M) * hh (ent N))
    (fun m1 m2 n => by
      have : ent (m1 + m2) = ent m1 + ent m2 := by simp [ent]
      rw [this]; exact key_add _ _ _ (two_entry m1) (two_entry m2))
    (fun r m n => by
      have : ent (r • m) = r * ent m := by simp [ent]
      rw [this, smul_eq_mul]; exact key_smul _ _ _ (two_entry m))
    (fun m n1 n2 => by
      have : ent (n1 + n2) = ent n1 + ent n2 := by simp [ent]
      rw [this]; exact key_add2 _ _ _ (two_entry n1) (two_entry n2))
    (fun r m n => by
      have : ent (r • n) = r * ent n := by simp [ent]
      rw [this, smul_eq_mul]; exact key_smul2 _ _ _ (two_entry n))

noncomputable def E0 : Module.End (ZMod 4) (Fin 2 → ZMod 4) := Matrix.toLin' !![0, 2; 0, 0]

lemma E0_mem : E0 ∈ Cx := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  rw [OMA.S_mo_176867.x₀, E0, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> decide

noncomputable def E : Cx := ⟨E0, E0_mem⟩

lemma E_apply (v : Fin 2 → ZMod 4) : E0 v = (2 : ZMod 4) • ![v 1, 0] := by
  ext i
  fin_cases i <;> simp [E0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma ent_E : ent E = 2 := by
  simp [ent, E, E_apply, e1]

lemma tE_ne : (E ⊗ₜ[ZMod 4] E : Cx ⊗[ZMod 4] Cx) ≠ 0 := by
  intro h
  have h2 := congrArg (TensorProduct.lift Bil) h
  rw [TensorProduct.lift.tmul, map_zero] at h2
  simp only [Bil, LinearMap.mk₂_apply, ent_E] at h2
  revert h2; decide

lemma canon_tmul (a b : Cx) :
    OMA.S_mo_176867.canon {OMA.S_mo_176867.x₀} {OMA.S_mo_176867.x₀} (a ⊗ₜ b) =
      TensorProduct.map (a : Module.End (ZMod 4) (Fin 2 → ZMod 4)) b := by
  simp [OMA.S_mo_176867.canon, TensorProduct.homTensorHomMap_apply]

lemma canon_E : OMA.S_mo_176867.canon {OMA.S_mo_176867.x₀} {OMA.S_mo_176867.x₀}
    (E ⊗ₜ E) = 0 := by
  rw [canon_tmul]
  apply TensorProduct.ext'
  intro v w
  simp only [TensorProduct.map_tmul, LinearMap.zero_apply]
  change E0 v ⊗ₜ E0 w = 0
  rw [E_apply, E_apply, TensorProduct.smul_tmul_smul]
  have : (2 : ZMod 4) * 2 = 0 := by decide
  rw [this, zero_smul]

lemma canon_mem (t : Cx ⊗[ZMod 4] Cx) :
    OMA.S_mo_176867.canon {OMA.S_mo_176867.x₀} {OMA.S_mo_176867.x₀} t ∈
      Subalgebra.centralizer (ZMod 4) (OMA.S_mo_176867.box {OMA.S_mo_176867.x₀} {OMA.S_mo_176867.x₀}) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | tmul a b =>
    rw [canon_tmul, Subalgebra.mem_centralizer_iff]
    intro g hg
    have ha := (Subalgebra.mem_centralizer_iff (ZMod 4)).1 a.2 OMA.S_mo_176867.x₀ rfl
    have hb := (Subalgebra.mem_centralizer_iff (ZMod 4)).1 b.2 OMA.S_mo_176867.x₀ rfl
    rcases hg with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      simp only [Module.End.mul_eq_comp, LinearMap.rTensor_comp_map, LinearMap.map_comp_rTensor]
      rw [← Module.End.mul_eq_comp, ha, Module.End.mul_eq_comp]
    · rw [Set.mem_singleton_iff] at hy; subst hy
      simp only [Module.End.mul_eq_comp, LinearMap.lTensor_comp_map, LinearMap.map_comp_lTensor]
      rw [← Module.End.mul_eq_comp, hb, Module.End.mul_eq_comp]

end OMA.P176867

theorem OMA.solution : type_of% @OMA.S_mo_176867.main := by
  refine ⟨inferInstance, OMA.P176867.canon_mem, fun hinj => OMA.P176867.tE_ne ?_⟩
  apply hinj
  rw [OMA.P176867.canon_E, map_zero]

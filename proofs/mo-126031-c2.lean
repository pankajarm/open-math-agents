import OMAStatements.S_mo_126031_c2
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_126031_c2


open TensorProduct Finset
noncomputable section
variable {k K V W : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private def back (φ : K →ₗ[k] k) (V : Type) [AddCommGroup V] [Module k V] :
    K ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap.comp (φ.rTensor V)

private theorem pureBack (φ : K →ₗ[k] k) (a : K) (x : V) :
    back φ V (a ⊗ₜ[k] x) = φ a • x := by simp [back]

private theorem naturalBack (φ : K →ₗ[k] k) (f : V →ₗ[k] W) (x : K ⊗[k] V) :
    back φ W (f.lTensor K x) = f (back φ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [LinearMap.lTensor_tmul,pureBack,pureBack,map_smul]
  | add x y ix iy => simp only [map_add,ix,iy]

private def proj (d : ℕ) (χ : k) (a : Module.End k V) : Module.End k V :=
  (d : k)⁻¹ • ∑ i ∈ range d, (χ⁻¹ • a)^i

private theorem projFixed [CharZero k] {d : ℕ} (hd : 0 < d) {χ : k} (ne : χ ≠ 0)
    (a : Module.End k V) (x : V) (hx : a x = χ • x) :
    proj d χ a x = x := by
  have pow (i : ℕ) : ((χ⁻¹ • a)^i) x = x := by
    induction i with
    | zero => rw [pow_zero,Module.End.one_apply]
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,LinearMap.smul_apply,hx,inv_smul_smul₀ ne]
  rw [proj,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [pow,sum_const,card_range]
  rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]

private theorem projEigen {d : ℕ} {χ : k} (hχ : χ^d = 1) (ne : χ ≠ 0)
    (a : Module.End k V) (ha : a^d = 1) (x : V) :
    a (proj d χ a x) = χ • proj d χ a x := by
  let b := χ⁻¹ • a
  have hb : b^d = 1 := by
    dsimp [b]
    rw [smul_pow,inv_pow,hχ,inv_one,one_smul,ha]
  have tors : (∑ i ∈ range d, b^(i+1)) = ∑ i ∈ range d, b^i := by
    have h := (sum_range_succ' (fun i => b^i) d).symm.trans (sum_range_succ _ d)
    rw [pow_zero,hb] at h
    exact add_right_cancel h
  have eq : b (proj d χ a x) = proj d χ a x := by
    change b ((d : k)⁻¹ • (∑ i ∈ range d, b^i) x) = _
    rw [map_smul,← Module.End.mul_apply,Finset.mul_sum]
    simp_rw [← pow_succ']
    rw [tors]
    rfl
  exact (smul_inv_smul₀ ne _).symm.trans (congrArg (fun v => χ • v) eq)

private theorem naturalProj (d : ℕ) (χ : k) (a : Module.End k V)
    (b : Module.End k W) (f : V →ₗ[k] W) (hf : ∀ x, f (a x) = b (f x)) (x : V) :
    f (proj d χ a x) = proj d χ b (f x) := by
  have commute (i : ℕ) : f (((χ⁻¹ • a)^i) x) = ((χ⁻¹ • b)^i) (f x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        LinearMap.smul_apply,LinearMap.smul_apply,map_smul,hf,ih]
  simp only [proj,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,commute]

end

theorem OMA.solution : type_of% @OMA.S_mo_126031_c2.main := by
  intro k K _ _ _ _ d χ C _ _ v h σ hd hχ trunc _ _ _ order equivV equivH ext n p x cycle eig
  have ne : χ ≠ 0 := fun e => by simp [e,zero_pow hd.ne'] at hχ
  have inj : (Algebra.linearMap k K).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    change algebraMap k K a = 0 at ha
    change a = 0
    by_contra h
    have eq := congrArg (algebraMap k K) (inv_mul_cancel₀ h)
    rw [map_mul,ha,mul_zero,map_one] at eq
    exact zero_ne_one eq
  obtain ⟨φ,hs⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K) inj
  have φ1 : φ 1 = 1 := by
    simpa using DFunLike.congr_fun hs (1 : k)
  have pureCycle : (v n p).lTensor K ((1 : K) ⊗ₜ[k] x) = 0 := by
    rw [LinearMap.lTensor_tmul,cycle,TensorProduct.tmul_zero]
  obtain ⟨z,z0,hz⟩ := ext n p _ pureCycle
  let y : ∀ i : ℕ, C n (p+i) := fun i => back φ _ (z i)
  have y0 : y 0 = x := by
    dsimp [y]
    rw [z0,pureBack,φ1,one_smul]
  have closed (i : ℕ) : h n (p+i) (y i) + v n (p+i+1) (y (i+1)) = 0 := by
    have e := congrArg (back φ (C (n+1) (p+i+1))) (hz i)
    rw [map_add,naturalBack,naturalBack,map_zero] at e
    exact e
  refine ⟨fun i => proj d χ (σ n (p+i)) (y i), ?_, ?_, ?_, ?_⟩
  · change proj d χ (σ n p) (y 0) = x
    rw [y0]
    exact projFixed hd ne _ _ eig
  · intro i
    dsimp only [Nat.add_succ]
    rw [naturalProj _ _ _ _ _ (equivH n (p+i)),naturalProj _ _ _ _ _ (equivV n (p+i+1)),
      ← map_add,closed,map_zero]
  · exact fun i => projEigen hχ ne _ (order n (p+i)) _
  · exact fun i hi => trunc _ _ hi _


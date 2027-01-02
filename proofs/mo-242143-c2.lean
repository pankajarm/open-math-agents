import OMAStatements.S_mo_242143_c2
import Mathlib

namespace P242143
open OMA.S_mo_242143_c2
open scoped TensorProduct

variable (k : Type) [Field k] (n : ℕ)

/-- algebra maps out of the crossed product -/
noncomputable def mkHom {B : Type} [Semiring B] [Algebra k B] (X : Fin n → B) (E : Fin n → Fin n → B)
    (h1 : ∀ i j, E i j * X i = ∑ l, X l * E l j) (h2 : ∀ i j m, i ≠ m → E i j * X m = 0) : A k n →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim X fun p => E p.1 p.2), by
    intro a b hab
    cases hab with
    | same i j => simpa using h1 i j
    | diff i j m h => simpa using h2 i j m h⟩

lemma mkHom_x {B : Type} [Semiring B] [Algebra k B] (X : Fin n → B) (E : Fin n → Fin n → B) (h1) (h2) (i : Fin n) :
    mkHom k n X E h1 h2 (x k n i) = X i := by
  simp [mkHom, x]

lemma mkHom_e {B : Type} [Semiring B] [Algebra k B] (X : Fin n → B) (E : Fin n → Fin n → B) (h1) (h2) (i j : Fin n) :
    mkHom k n X E h1 h2 (e k n i j) = E i j := by
  simp [mkHom, e]

lemma hom_ext' {B : Type} [Semiring B] [Algebra k B] (f g : A k n →ₐ[k] B) (hx : ∀ i, f (x k n i) = g (x k n i))
    (he : ∀ i j, f (e k n i j) = g (e k n i j)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with i | ⟨i, j⟩
  · exact hx i
  · exact he i j

lemma rel_same (i j : Fin n) : e k n i j * x k n i = ∑ l, x k n l * e k n l j := by
  have := RingQuot.mkAlgHom_rel k (Rel.same (k := k) i j)
  simpa [e, x] using this

lemma neg (hn : 2 ≤ n) (Δ : A k n →ₗ[k] A k n ⊗[k] A k n) (h1 : Δ 1 = 1 ⊗ₜ[k] 1) (hv : HasValues k n Δ) :
    ¬ ∀ a, TensorProduct.assoc k _ _ _ (Δ.rTensor (A k n) (Δ a)) = Δ.lTensor (A k n) (Δ a) := by
  intro hco
  let o : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨1, by omega⟩
  have hot : o ≠ t := by simp [o, t]
  let χ (P Q : Fin n) : A k n →ₐ[k] k := mkHom k n (fun _ => 0) (fun i j => if i = P ∧ j = Q then 1 else 0) (by simp) (by simp)
  let α : A k n →ₐ[k] k := mkHom k n (fun i => if i = o then 1 else 0) (fun _ _ => 0) (by simp) (by simp)
  have hχx : ∀ P Q i, χ P Q (x k n i) = 0 := fun P Q i => mkHom_x ..
  have hχe : ∀ P Q i j, χ P Q (e k n i j) = if i = P ∧ j = Q then 1 else 0 := fun P Q i j => mkHom_e ..
  have hαx : ∀ i, α (x k n i) = if i = o then 1 else 0 := fun i => mkHom_x ..
  have hαe : ∀ i j, α (e k n i j) = 0 := fun i j => mkHom_e ..
  let L : A k n ⊗[k] (A k n ⊗[k] A k n) →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (χ o t).toLinearMap
      (LinearMap.mul' k k ∘ₗ TensorProduct.map (χ t o).toLinearMap α.toLinearMap)
  have hL : ∀ a b c, L (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = χ o t a * (χ t o b * α c) := fun a b c => by simp [L]
  have h := congrArg L (hco (x k n o))
  rw [hv.1 o] at h
  simp only [map_add, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h1, hv.1, hv.2, TensorProduct.add_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sum, TensorProduct.assoc_tmul, hL, hχx, hχe, hαx, hαe,
    map_one] at h
  simp [hot, hot.symm, ite_and] at h

lemma pos (hn : n ≤ 1) : ∃ (Δ : A k n →ₐ[k] A k n ⊗[k] A k n) (ε : A k n →ₐ[k] k), HasValues k n Δ ∧
      (∀ a, TensorProduct.assoc k _ _ _ (Δ.toLinearMap.rTensor (A k n) (Δ a)) = Δ.toLinearMap.lTensor (A k n) (Δ a)) ∧
      (∀ a, ε.toLinearMap.rTensor (A k n) (Δ a) = 1 ⊗ₜ[k] a) ∧
      (∀ a, ε.toLinearMap.lTensor (A k n) (Δ a) = a ⊗ₜ[k] 1) := by
  have hs : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  have hsum : ∀ {B : Type} [AddCommMonoid B] (i : Fin n) (f : Fin n → B), ∑ l, f l = f i := fun i f =>
    Fintype.sum_subsingleton f i
  have hcomm : ∀ i, e k n i i * x k n i = x k n i * e k n i i := fun i => by rw [rel_same, hsum i]
  let Δ : A k n →ₐ[k] A k n ⊗[k] A k n := mkHom k n (fun m => x k n m ⊗ₜ[k] 1 + ∑ j, e k n j m ⊗ₜ[k] x k n j)
    (fun i j => ∑ l, e k n i l ⊗ₜ[k] e k n l j)
    (fun i j => by
      obtain rfl := Subsingleton.elim i j
      simp only [hsum i, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, hcomm, mul_one, one_mul])
    (fun i j m h => absurd (Subsingleton.elim i m) h)
  let ε : A k n →ₐ[k] k := mkHom k n (fun _ => 0) (fun _ _ => 1) (by simp) (by simp)
  have hΔx : ∀ m, Δ (x k n m) = x k n m ⊗ₜ[k] 1 + e k n m m ⊗ₜ[k] x k n m := fun m => by
    rw [show Δ (x k n m) = _ from mkHom_x .., hsum m]
  have hΔe : ∀ i, Δ (e k n i i) = e k n i i ⊗ₜ[k] e k n i i := fun i => by
    rw [show Δ (e k n i i) = _ from mkHom_e .., hsum i]
  have hεx : ∀ m, ε (x k n m) = 0 := fun m => mkHom_x ..
  have hεe : ∀ i j, ε (e k n i j) = 1 := fun i j => mkHom_e ..
  refine ⟨Δ, ε, ⟨fun m => mkHom_x .., fun i j => mkHom_e ..⟩, ?_, ?_, ?_⟩
  · have key : ((Algebra.TensorProduct.assoc k k k (A k n) (A k n) (A k n)).toAlgHom.comp
        (Algebra.TensorProduct.map Δ (AlgHom.id k (A k n)))).comp Δ =
        (Algebra.TensorProduct.map (AlgHom.id k (A k n)) Δ).comp Δ := by
      apply hom_ext'
      · intro i
        simp [hΔx, hΔe, TensorProduct.add_tmul, TensorProduct.tmul_add, Algebra.TensorProduct.one_def, add_assoc]
      · intro i j
        obtain rfl := Subsingleton.elim i j
        simp [hΔe]
    exact fun a => DFunLike.congr_fun key a
  · have key : (Algebra.TensorProduct.map ε (AlgHom.id k (A k n))).comp Δ = Algebra.TensorProduct.includeRight := by
      apply hom_ext'
      · intro i; simp [hΔx, hεx, hεe]
      · intro i j
        obtain rfl := Subsingleton.elim i j
        simp [hΔe, hεe]
    exact fun a => DFunLike.congr_fun key a
  · have key : (Algebra.TensorProduct.map (AlgHom.id k (A k n)) ε).comp Δ = Algebra.TensorProduct.includeLeft := by
      apply hom_ext'
      · intro i; simp [hΔx, hεx]
      · intro i j
        obtain rfl := Subsingleton.elim i j
        simp [hΔe, hεe]
    exact fun a => DFunLike.congr_fun key a

end P242143

open P242143 in
theorem OMA.solution : type_of% @OMA.S_mo_242143_c2.main :=
  fun k _ n => ⟨pos k n, neg k n⟩

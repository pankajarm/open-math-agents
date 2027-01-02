import OMAStatements.S_mo_499756_c2
import Mathlib

namespace P499756
open TensorProduct OMA.S_mo_499756_c2

section
variable {R : Type} [CommRing R] {n : ℕ} (p : ℕ) (ψ : Matrix (Fin n) (Fin n) R)

lemma x_rel (i : Fin n) : x p ψ i ^ p = ∑ j, algebraMap R (A p ψ) (ψ i j) * x p ψ j := by
  have h : (Ideal.Quotient.mk (Ideal.span (Set.range (rel p ψ)))) (rel p ψ i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  rw [rel, map_sub, map_pow, map_sum, sub_eq_zero] at h
  simp only [map_mul] at h
  exact h

lemma lift_ex {S : Type} [CommRing S] [Algebra R S] (v : Fin n → S)
    (h : ∀ i, v i ^ p = ∑ j, algebraMap R S (ψ i j) * v j) : ∃ f : A p ψ →ₐ[R] S, ∀ i, f (x p ψ i) = v i := by
  refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) ?_, fun i => ?_⟩
  · intro a ha
    have : Ideal.span (Set.range (rel p ψ)) ≤ RingHom.ker (MvPolynomial.aeval (R := R) v) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, rel, h i]
    exact this ha
  · exact MvPolynomial.aeval_X v i

lemma hom_ext {S : Type} [CommRing S] [Algebra R S] {f g : A p ψ →ₐ[R] S} (h : ∀ i, f (x p ψ i) = g (x p ψ i)) :
    f = g := by
  refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i => h i)

lemma ind {P : A p ψ → Prop} (hC : ∀ r, P (algebraMap R _ r)) (ha : ∀ a b, P a → P b → P (a + b))
    (hx : ∀ i a, P (x p ψ i * a)) (a : A p ψ) : P a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using MvPolynomial.induction_on with
  | C r => exact hC r
  | add f g hf hg => rw [map_add]; exact ha _ _ hf hg
  | mul_X f i _ => rw [map_mul, mul_comm]; exact hx i _

lemma add_pow_p [hp : Fact p.Prime] [CharP R p] {S : Type} [CommRing S] [Algebra R S] (a b : S) :
    (a + b) ^ p = a ^ p + b ^ p := by
  have h0 : (p : S) = 0 := by
    rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]
  rw [add_pow_prime_eq hp.out, h0]; simp

lemma comul_ex [Fact p.Prime] [CharP R p] : ∃ f : A p ψ →ₐ[R] A p ψ ⊗[R] A p ψ,
    ∀ i, f (x p ψ i) = x p ψ i ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x p ψ i := by
  refine lift_ex p ψ _ fun i => ?_
  rw [add_pow_p (R := R), Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, x_rel,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Algebra.smul_def, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

lemma counit_ex [hp : Fact p.Prime] : ∃ f : A p ψ →ₐ[R] R, ∀ i, f (x p ψ i) = 0 :=
  lift_ex p ψ _ fun i => by simp [hp.out.ne_zero]

/-- The bialgebra structure of the additive group restricted to `ker (F - ψ)`. -/
lemma bi_ex [Fact p.Prime] [CharP R p] :
    ∃ (Δ : A p ψ →ₐ[R] A p ψ ⊗[R] A p ψ) (ε : A p ψ →ₐ[R] R) (_ : Coalgebra R (A p ψ)),
      Coalgebra.comul (R := R) (A := A p ψ) = Δ.toLinearMap ∧ Coalgebra.counit (R := R) (A := A p ψ) = ε.toLinearMap ∧
      (∀ i, Coalgebra.comul (R := R) (x p ψ i) = x p ψ i ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x p ψ i) ∧
      (∀ i, Coalgebra.counit (R := R) (x p ψ i) = 0) ∧
      Coalgebra.IsCocomm R (A p ψ) := by
  obtain ⟨Δ, hΔ⟩ := comul_ex p ψ
  obtain ⟨ε, hε⟩ := counit_ex p ψ
  have h1 : (Algebra.TensorProduct.assoc R R R (A p ψ) (A p ψ) (A p ψ)).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (AlgHom.id R (A p ψ))).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id R (A p ψ)) Δ).comp Δ := by
    apply hom_ext p ψ; intro i
    simp [hΔ, Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
  have h2 : (Algebra.TensorProduct.map ε (AlgHom.id R (A p ψ))).comp Δ =
      (Algebra.TensorProduct.lid R (A p ψ)).symm.toAlgHom := by
    apply hom_ext p ψ; intro i
    simp [hΔ, hε]
  have h3 : (Algebra.TensorProduct.map (AlgHom.id R (A p ψ)) ε).comp Δ =
      (Algebra.TensorProduct.rid R R (A p ψ)).symm.toAlgHom := by
    apply hom_ext p ψ; intro i
    simp [hΔ, hε]
  have h4 : (Algebra.TensorProduct.comm R (A p ψ) (A p ψ)).toAlgHom.comp Δ = Δ := by
    apply hom_ext p ψ; intro i
    simp [hΔ, add_comm]
  let C : Coalgebra R (A p ψ) :=
    { comul := Δ.toLinearMap
      counit := ε.toLinearMap
      coassoc := congrArg AlgHom.toLinearMap h1
      rTensor_counit_comp_comul := congrArg AlgHom.toLinearMap h2
      lTensor_counit_comp_comul := congrArg AlgHom.toLinearMap h3 }
  exact ⟨Δ, ε, C, rfl, rfl, hΔ, hε, ⟨congrArg AlgHom.toLinearMap h4⟩⟩
end

section
variable {R B S : Type} [CommRing R] [CommRing B] [Algebra R B] [Coalgebra R B] [Coalgebra.IsCocomm R B] [CommRing S] [Algebra R S]

/-- Multiplying the argument by `b`. -/
noncomputable def sh (b : B) (φ : WithConv (B →ₗ[R] S)) : WithConv (B →ₗ[R] S) :=
  WithConv.toConv (φ.ofConv ∘ₗ LinearMap.mulLeft R b)

lemma sh_apply (b : B) (φ : WithConv (B →ₗ[R] S)) (a : B) : sh b φ a = φ (b * a) := rfl

lemma sh_mul (Δ : B →ₐ[R] B ⊗[R] B) (hD : Coalgebra.comul (R := R) (A := B) = Δ.toLinearMap) (b : B) (hb : Coalgebra.comul (R := R) b = b ⊗ₜ[R] 1 + 1 ⊗ₜ[R] b) (φ χ : WithConv (B →ₗ[R] S)) :
    sh b (φ * χ) = sh b φ * χ + φ * sh b χ := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  change (φ * χ) (b * a) = (sh b φ * χ) a + (φ * sh b χ) a
  have hm : Coalgebra.comul (R := R) (b * a) = Coalgebra.comul (R := R) b * Coalgebra.comul (R := R) a := by
    rw [hD]; exact map_mul Δ b a
  simp only [LinearMap.convMul_apply, hm, hb]
  generalize Coalgebra.comul (R := R) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    rfl
  | add s t hs ht => simp only [mul_add, map_add, hs, ht]; abel

lemma sh_pow (Δ : B →ₐ[R] B ⊗[R] B) (hD : Coalgebra.comul (R := R) (A := B) = Δ.toLinearMap) (b : B) (hb : Coalgebra.comul (R := R) b = b ⊗ₜ[R] 1 + 1 ⊗ₜ[R] b) (φ : WithConv (B →ₗ[R] S)) (k : ℕ) :
    sh b (φ ^ (k + 1)) = (k + 1) • (φ ^ k * sh b φ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, sh_mul Δ hD b hb, ih, succ_nsmul (n := k + 1)]
    congr 1
    rw [smul_mul_assoc]; congr 1; ring

lemma pow_one' (Δ : B →ₐ[R] B ⊗[R] B) (hD : Coalgebra.comul (R := R) (A := B) = Δ.toLinearMap) 
    (h2 : Coalgebra.counit (R := R) (1 : B) = 1) (φ : WithConv (B →ₗ[R] S)) (k : ℕ) : (φ ^ k) 1 = φ 1 ^ k := by
  have h1 : Coalgebra.comul (R := R) (1 : B) = 1 ⊗ₜ[R] 1 := by rw [hD]; exact map_one Δ
  induction k with
  | zero => simp [LinearMap.convOne_apply, h2]
  | succ k ih =>
    rw [pow_succ, LinearMap.convMul_apply, h1,
      TensorProduct.map_tmul, LinearMap.mul'_apply, pow_succ, ← ih]

lemma kill (Δ : B →ₐ[R] B ⊗[R] B) (hD : Coalgebra.comul (R := R) (A := B) = Δ.toLinearMap) (p : ℕ) [hp : Fact p.Prime] [CharP R p] (b : B)
    (hb : Coalgebra.comul (R := R) b = b ⊗ₜ[R] 1 + 1 ⊗ₜ[R] b) (φ : WithConv (B →ₗ[R] S)) (a : B) :
    (φ ^ p) (b * a) = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  rw [← sh_apply, hk, sh_pow Δ hD b hb]
  have h : ∀ χ : WithConv (B →ₗ[R] S), ((k + 1) • χ) a = (k + 1) • χ a := fun χ => rfl
  rw [h, ← Nat.succ_eq_add_one, ← hk, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]
end

end P499756

open P499756 in
theorem OMA.solution : type_of% @OMA.S_mo_499756_c2.main := by
  intro p _ R _ _ n ψ
  refine ⟨fun S _ _ v => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := lift_ex p ψ v h
    exact ⟨f, hf, fun g hg => hom_ext p ψ fun i => (hg i).trans (hf i).symm⟩
  · rintro ⟨f, hf, -⟩ i
    have := congrArg f (x_rel p ψ i)
    simpa [hf] using this
  · obtain ⟨Δ, ε, C, hD, hE, hx, hx0, hco⟩ := bi_ex p ψ
    refine ⟨Δ, ε, C, hD, hE, hx, hx0, hco, fun S _ _ φ a => ?_⟩
    have hmul (u v) : Coalgebra.counit (R := R) (u * v : OMA.S_mo_499756_c2.A p ψ) =
        Coalgebra.counit (R := R) u * Coalgebra.counit (R := R) v := by rw [hE]; exact map_mul ε u v
    have hone : Coalgebra.counit (R := R) (1 : OMA.S_mo_499756_c2.A p ψ) = 1 := by rw [hE]; exact map_one ε
    induction a using ind p ψ with
    | hC r =>
      rw [Algebra.algebraMap_eq_smul_one]
      have h1 : (φ ^ p) (r • (1 : OMA.S_mo_499756_c2.A p ψ)) = r • (φ ^ p) 1 := (φ ^ p).ofConv.map_smul r 1
      rw [h1, pow_one' Δ hD hone, map_smul, hone, smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]
    | ha a b iha ihb =>
      have h1 : (φ ^ p) (a + b) = (φ ^ p) a + (φ ^ p) b := (φ ^ p).ofConv.map_add a b
      rw [h1, iha, ihb, map_add, map_add, mul_add]
    | hx i a =>
      rw [kill Δ hD p _ (hx i), hmul, hx0, zero_mul, map_zero, mul_zero]

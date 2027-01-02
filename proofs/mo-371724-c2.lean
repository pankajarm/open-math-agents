import OMAStatements.S_mo_371724_c2
import Mathlib

namespace W371724

open Polynomial OMA.S_mo_371724_c2

section
variable {K B : Type} [Field K] [Ring B] [Algebra K B]

lemma mul_fst (x y : B × Module.Dual K B) : (trivialExtMul x y).1 = x.1 * y.1 := rfl

lemma mul_snd (x y : B × Module.Dual K B) (b : B) :
    (trivialExtMul x y).2 b = y.2 (b * x.1) + x.2 (y.1 * b) := rfl

def tp (z : B × Module.Dual K B) : ℕ → B × Module.Dual K B
  | 0 => (1, 0)
  | k + 1 => trivialExtMul z (tp z k)

lemma e_tp {A : Type} [Ring A] [Algebra K A] (e : (B × Module.Dual K B) ≃ₗ[K] A)
    (he : IsTrivExtIso e) (z : B × Module.Dual K B) (k : ℕ) : e (tp z k) = (e z) ^ k := by
  induction k with
  | zero => simpa [tp] using he.1
  | succ k ih => rw [tp, he.2, ih, pow_succ']

lemma tp_fst (z : B × Module.Dual K B) (k : ℕ) : (tp z k).1 = z.1 ^ k := by
  induction k with
  | zero => simp [tp]
  | succ k ih => rw [tp, mul_fst, ih, pow_succ']

lemma tp_snd (hc : ∀ a a' : B, a * a' = a' * a) (z : B × Module.Dual K B) (k : ℕ) (y : B) :
    (tp z (k+1)).2 y = ((k:K) + 1) * z.2 (z.1 ^ k * y) := by
  induction k generalizing y with
  | zero => simp [tp, mul_snd]
  | succ k ih =>
    rw [tp, mul_snd, ih, tp_fst]
    have h : z.1 ^ k * (y * z.1) = z.1 ^ (k+1) * y := by
      rw [hc y, ← mul_assoc, ← pow_succ]
    rw [h]
    push_cast
    ring

end

lemma nonexist {K B : Type} [Field K] [Ring B] [Algebra K B] (n : ℕ) (hn : 1 ≤ n)
    (e : (B × Module.Dual K B) ≃ₗ[K] (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}))
    (he : IsTrivExtIso e) : n = 2 := by
  set A := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}
  have hc : ∀ a a' : B, a * a' = a' * a := by
    intro a a'
    have h1 := he.2 (a, 0) (a', 0)
    have h2 := he.2 (a', 0) (a, 0)
    rw [mul_comm] at h2
    have h3 := e.injective (h1.trans h2.symm)
    exact congrArg Prod.fst h3
  let pb := AdjoinRoot.powerBasis' (monic_X_pow (R := K) n)
  have : Module.Finite K A := pb.finite
  have hA : Module.finrank K A = n := by
    have h := pb.finrank
    simp only [pb, AdjoinRoot.powerBasis'_dim, natDegree_X_pow] at h
    exact h
  have : Module.Finite K (B × Module.Dual K B) := Module.Finite.equiv e.symm
  have : Module.Finite K B :=
    Module.Finite.of_surjective (LinearMap.fst K B (Module.Dual K B)) (fun b => ⟨(b, 0), rfl⟩)
  have hdim : n = 2 * Module.finrank K B := by
    rw [← hA, ← e.finrank_eq, Module.finrank_prod, Subspace.dual_finrank_eq]
    ring
  set b := Module.finrank K B
  set x : A := Ideal.Quotient.mk _ X
  have hxpow : ∀ m : ℕ, x ^ m = 0 ↔ n ≤ m := by
    intro m
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro h
      have := natDegree_le_of_dvd h (pow_ne_zero m X_ne_zero)
      simpa using this
    · intro h
      exact pow_dvd_pow X h
  set z := e.symm x
  have hz : e z = x := e.apply_symm_apply x
  have hzn : z.1 ^ n = 0 := by
    have h1 : e (tp z n) = 0 := by rw [e_tp e he, hz, (hxpow n).2 le_rfl]
    have h2 : tp z n = 0 := by
      rw [← map_zero e] at h1
      exact e.injective h1
    rw [← tp_fst, h2]
    rfl
  have hzb : z.1 ^ b = 0 := by
    let φ := LinearMap.mulLeft K z.1
    have hφ : IsNilpotent φ := ⟨n, by
      rw [LinearMap.pow_mulLeft, hzn, LinearMap.mulLeft_zero_eq_zero]⟩
    have hch := hφ.charpoly_eq_X_pow_finrank
    have hcay := LinearMap.aeval_self_charpoly φ
    rw [hch, map_pow, aeval_X] at hcay
    have h3 : (φ ^ b) 1 = 0 := by rw [hcay]; rfl
    rw [LinearMap.pow_mulLeft] at h3
    simpa using h3
  have htp : tp z (b + 1) = 0 := by
    ext y
    · rw [tp_fst, pow_succ, hzb, zero_mul]
      rfl
    · rw [tp_snd hc, hzb, zero_mul, map_zero, mul_zero]
      rfl
  have hx : x ^ (b + 1) = 0 := by
    rw [← hz, ← e_tp e he, htp, map_zero]
  have := (hxpow (b + 1)).1 hx
  omega

lemma exist2 (K : Type) [Field K] :
    ∃ (e : (K × Module.Dual K K) ≃ₗ[K]
        (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2})), IsTrivExtIso e := by
  set A := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}
  set x : A := Ideal.Quotient.mk _ X
  have hx2 : x ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let f : (K × Module.Dual K K) →ₗ[K] A :=
    LinearMap.coprod (Algebra.linearMap K A) (LinearMap.smulRight (Module.Dual.eval K K 1) x)
  have hf : ∀ p : K × Module.Dual K K, f p = algebraMap K A p.1 + algebraMap K A (p.2 1) * x := by
    intro p
    simp [f]
    exact Algebra.smul_def (R := K) (A := A) (p.2 1) x
  let pb := AdjoinRoot.powerBasis' (monic_X_pow (R := K) 2)
  have : Module.Finite K A := pb.finite
  have hA : Module.finrank K A = 2 := by
    have h := pb.finrank
    simp only [pb, AdjoinRoot.powerBasis'_dim, natDegree_X_pow] at h
    exact h
  have hT : Module.finrank K (K × Module.Dual K K) = 2 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hf] at hp
    have h1 : (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ 2})) (C p.1 + C (p.2 1) * X) = 0 := by
      rw [map_add, map_mul]
      exact hp
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    have h2 : C p.1 + C (p.2 1) * X = 0 := by
      apply eq_zero_of_dvd_of_natDegree_lt h1
      rw [natDegree_X_pow]
      have : (C p.1 + C (p.2 1) * X).natDegree ≤ 1 := by
        apply natDegree_add_le_of_degree_le
        · exact (natDegree_C _).le.trans zero_le_one
        · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    have h3 := congrArg (fun q => coeff q 0) h2
    have h4 := congrArg (fun q => coeff q 1) h2
    simp at h3 h4
    ext
    · exact h3
    · simpa using h4
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hT.trans hA.symm)).1 hinj
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective f hbij, ?_, ?_⟩
  · rw [LinearEquiv.ofBijective_apply, hf]
    simp
  · intro p p'
    rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
      hf, hf, hf]
    have e1 : (trivialExtMul p p').1 = p.1 * p'.1 := rfl
    have e2 : (trivialExtMul p p').2 1 = p.1 * p'.2 1 + p'.1 * p.2 1 := by
      rw [mul_snd, one_mul, mul_one]
      have h5 : p'.2 p.1 = p.1 * p'.2 1 := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      have h6 : p.2 p'.1 = p'.1 * p.2 1 := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      rw [h5, h6]
    rw [e1, e2, map_mul, map_add, map_mul, map_mul]
    linear_combination (-(algebraMap K A (p.2 1) * algebraMap K A (p'.2 1))) * hx2

theorem mainProof : ∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      ((∃ (B : Type) (_ : Ring B) (_ : Algebra K B)
          (e : (B × Module.Dual K B) ≃ₗ[K]
            (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n})),
          IsTrivExtIso e) ↔ n = 2) := by
  intro K _ n hn
  constructor
  · rintro ⟨B, _, _, e, he⟩
    exact nonexist n hn e he
  · rintro rfl
    obtain ⟨e, he⟩ := exist2 K
    exact ⟨K, inferInstance, inferInstance, e, he⟩

end W371724

theorem OMA.solution : type_of% @OMA.S_mo_371724_c2.main := W371724.mainProof

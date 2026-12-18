import OMAStatements.S_mo_345220
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

open OMA.S_mo_345220 Polynomial

namespace OMA_mo_345220

private lemma isInvariantLine_iff (k : Type) [Field k]
    (A : Type) [CommRing A] [Algebra (Polynomial k) A] (a c : A) :
    IsInvariantLine k A a c ↔
      a = -(algebraMap (Polynomial k) A Polynomial.X) * c ∧
      algebraMap (Polynomial k) A Polynomial.X * (c - c ^ 2) = 0 := by
  set t : A := algebraMap (Polynomial k) A Polynomial.X
  constructor
  · rintro ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩
    simp only [xOp, yOp, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hlam hmu
    rcases hlam with ⟨h1, h2, h3⟩
    rcases hmu with ⟨_, h5, h6⟩
    have hmu0 : mu = 0 := h5.symm
    have ha : a = -t * c := by
      rw [hmu0, zero_mul] at h6
      linear_combination h6
    refine ⟨ha, ?_⟩
    rw [← h2, ha] at h3
    linear_combination -h3
  · rintro ⟨ha, htc⟩
    refine ⟨⟨a + t, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [xOp, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
      refine ⟨?_, rfl, ?_⟩
      · rw [ha]; linear_combination t * htc
      · rw [ha]; linear_combination -htc
    · simp only [yOp, Prod.smul_mk, smul_eq_mul, zero_mul, Prod.mk.injEq]
      refine ⟨trivial, trivial, ?_⟩
      rw [ha]; ring

private lemma part1 (k : Type) [Field k] (v : Polynomial k × Polynomial k × Polynomial k) :
    xOp k (Polynomial k) (yOp k (Polynomial k) v) =
      yOp k (Polynomial k) (xOp k (Polynomial k) v) ∧
    xOp k (Polynomial k) (xOp k (Polynomial k) v) =
      (Polynomial.X : Polynomial k) • xOp k (Polynomial k) v ∧
    yOp k (Polynomial k) (yOp k (Polynomial k) v) =
      (Polynomial.X : Polynomial k) • yOp k (Polynomial k) v ∧
    xOp k (Polynomial k) (yOp k (Polynomial k) v) = (0, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [xOp, yOp, Algebra.algebraMap_self, RingHom.id_apply, Prod.smul_mk, smul_eq_mul,
      mul_zero, zero_add, add_zero] <;>
    rfl

private lemma part2 (k : Type) [Field k] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial k) B) (u : B × B),
      IsInvariantLine k B u.1 u.2 ∧
      (∀ (A : Type) [CommRing A] [Algebra (Polynomial k) A] (a c : A),
        IsInvariantLine k A a c →
          ∃! f : B →ₐ[Polynomial k] A, f u.1 = a ∧ f u.2 = c) ∧
      ¬ Module.Flat (Polynomial k) B := by
  let rel : Polynomial (Polynomial k) :=
    Polynomial.C (Polynomial.X : Polynomial k) * (Polynomial.X - Polynomial.X ^ 2)
  let I : Ideal (Polynomial (Polynomial k)) := Ideal.span {rel}
  let mkB : Polynomial (Polynomial k) →ₐ[Polynomial k] (Polynomial (Polynomial k) ⧸ I) :=
    Ideal.Quotient.mkₐ (Polynomial k) I
  let cB : Polynomial (Polynomial k) ⧸ I := mkB Polynomial.X
  let tB : Polynomial (Polynomial k) ⧸ I := mkB (Polynomial.C Polynomial.X)
  let aB : Polynomial (Polynomial k) ⧸ I := -tB * cB
  have htB : tB = algebraMap (Polynomial k) (Polynomial (Polynomial k) ⧸ I) Polynomial.X :=
    mkB.commutes Polynomial.X
  have hrelB : tB * (cB - cB ^ 2) = 0 := by
    have hmem : rel ∈ I := Ideal.subset_span (Set.mem_singleton rel)
    have h0 : mkB rel = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    simpa [rel, mkB, cB, tB, Ideal.Quotient.mkₐ_eq_mk] using h0
  have hinvB : IsInvariantLine k (Polynomial (Polynomial k) ⧸ I) aB cB :=
    (isInvariantLine_iff k (Polynomial (Polynomial k) ⧸ I) aB cB).mpr ⟨by rw [← htB], by rw [← htB]; exact hrelB⟩
  have huniv : ∀ (A : Type) [CommRing A] [Algebra (Polynomial k) A] (a c : A),
      IsInvariantLine k A a c →
        ∃! f : (Polynomial (Polynomial k) ⧸ I) →ₐ[Polynomial k] A, f aB = a ∧ f cB = c := by
    intro A _ _ a c hinv
    rcases (isInvariantLine_iff k A a c).mp hinv with ⟨ha, htc⟩
    let ev : Polynomial (Polynomial k) →ₐ[Polynomial k] A := Polynomial.aeval c
    have hker : ∀ p ∈ I, ev p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [ev, map_mul, rel, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [htc, zero_mul]
    let f : (Polynomial (Polynomial k) ⧸ I) →ₐ[Polynomial k] A := Ideal.Quotient.liftₐ I ev hker
    have hf_mk : ∀ p, f (mkB p) = ev p := fun _ => rfl
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · rw [show aB = -tB * cB from rfl, map_mul, map_neg, show tB = mkB (Polynomial.C Polynomial.X) from rfl,
        show cB = mkB Polynomial.X from rfl, hf_mk, hf_mk]
      simp only [ev, Polynomial.aeval_C, Polynomial.aeval_X]
      exact ha.symm
    · rw [show cB = mkB Polynomial.X from rfl, hf_mk]
      simp [ev]
    · intro g ⟨_, hgc⟩
      apply Ideal.Quotient.algHom_ext (Polynomial k)
      apply Polynomial.algHom_ext
      change g (mkB Polynomial.X) = f (mkB Polynomial.X)
      rw [hf_mk]
      simpa [ev, cB] using hgc
  have hnotflat : ¬ Module.Flat (Polynomial k) (Polynomial (Polynomial k) ⧸ I) := by
    intro hflat
    have : Module.IsTorsionFree (Polynomial k) (Polynomial (Polynomial k) ⧸ I) :=
      Module.Flat.isTorsionFree
    have hsmul : (Polynomial.X : Polynomial k) • (cB - cB ^ 2) = 0 := by
      have h1 : cB - cB ^ 2 = mkB (Polynomial.X - Polynomial.X ^ 2) := by
        simp [cB]
      rw [h1, ← map_smul]
      have h2 : (Polynomial.X : Polynomial k) • (Polynomial.X - Polynomial.X ^ 2 : Polynomial (Polynomial k)) = rel := by
        simp [rel, Polynomial.smul_eq_C_mul]
      rw [h2]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton rel))
    have hXne : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
    have hc0 : cB - cB ^ 2 = 0 :=
      (smul_eq_zero.mp hsmul).resolve_left hXne
    -- Evaluate at A = Polynomial k with t ↦ 0 and c = X to get X - X^2 = 0, contradiction!
    letI : Algebra (Polynomial k) (Polynomial k) :=
      (Polynomial.C.comp (Polynomial.evalRingHom (0 : k))).toAlgebra
    have hinv_test : IsInvariantLine k (Polynomial k) 0 (Polynomial.X : Polynomial k) := by
      rw [isInvariantLine_iff]
      have ht0 : algebraMap (Polynomial k) (Polynomial k) Polynomial.X = 0 := by
        change Polynomial.C (Polynomial.eval (0 : k) Polynomial.X) = 0
        simp
      simp [ht0]
    rcases (huniv (Polynomial k) 0 Polynomial.X hinv_test).exists with ⟨f, _, hfc⟩
    have h0 := congrArg f hc0
    rw [map_sub, map_pow, hfc, map_zero] at h0
    have hcoeff : ((Polynomial.X - Polynomial.X ^ 2 : Polynomial k).coeff 1) = 0 := by
      rw [h0, Polynomial.coeff_zero]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at hcoeff
  exact ⟨Polynomial (Polynomial k) ⧸ I, inferInstance, inferInstance, (aB, cB),
    hinvB, huniv, hnotflat⟩

private lemma part3 (k : Type) [Field k] (t : k) :
    letI : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
    (t = 0 → ∀ c : k, IsInvariantLine k k 0 c) ∧
    (t ≠ 0 → ∀ a c : k, IsInvariantLine k k a c ↔ (a = 0 ∧ c = 0) ∨ (a = -t ∧ c = 1)) := by
  letI : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
  have ht : algebraMap (Polynomial k) k Polynomial.X = t := by
    change Polynomial.aeval t Polynomial.X = t
    simp
  constructor
  · intro ht0 c
    rw [isInvariantLine_iff, ht, ht0]
    simp
  · intro htne a c
    rw [isInvariantLine_iff, ht]
    constructor
    · rintro ⟨ha, htc⟩
      have hcc : c * (1 - c) = 0 := by
        have h1 : c - c ^ 2 = 0 := (mul_eq_zero.mp htc).resolve_left htne
        linear_combination h1
      rcases mul_eq_zero.mp hcc with hc0 | hc1
      · left; exact ⟨by rw [ha, hc0, mul_zero], hc0⟩
      · right
        have hc : c = 1 := by linear_combination -hc1
        exact ⟨by rw [ha, hc, mul_one], hc⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · simp

end OMA_mo_345220

theorem OMA.solution : type_of% @OMA.S_mo_345220.main :=
  fun k _ => ⟨OMA_mo_345220.part1 k, OMA_mo_345220.part2 k, OMA_mo_345220.part3 k⟩

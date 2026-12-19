import OMAStatements.S_mo_414492
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

namespace OMA.X279w1C
open OMA.S_mo_414492

theorem map_pencil {I : Type} [Fintype I] {d : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (A : I → Sq d R) :
    MvPolynomial.map φ (pencil A) = pencil (fun i => (A i).map φ) := by
  unfold pencil
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [map_sum]

theorem map_products {I : Type} [Fintype I] {d k : ℕ} {F : Type} [Field F]
    (r : I → Fin (k+1)) (z : Params d r → F) (i : I) :
    (products r (X : Params d r → MvPolynomial (Params d r) F) i).map (eval z)
      = products r z i := by
  unfold products
  rw [Matrix.map_mul]
  congr 1 <;> ext a b <;> simp

theorem map_disc {I : Type} [Fintype I] {d k : ℕ} {F : Type} [Field F]
    (f : MvPolynomial I F) (r : I → Fin (k+1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (discrepancy f d r) = pencil (products r z) - f := by
  unfold discrepancy
  rw [map_sub, map_pencil, MvPolynomial.map_map]
  have h1 : (fun i => (products r (X : Params d r → MvPolynomial (Params d r) F) i).map (eval z))
      = products r z := by
    funext i; exact map_products r z i
  have h2 : (eval z).comp (C : F →+* MvPolynomial (Params d r) F) = RingHom.id F := by
    ext x; simp
  rw [h1, h2, MvPolynomial.map_id]

theorem test_le_iff {I : Type} [Fintype I] {d k : ℕ} {F : Type} [Field F]
    (f : MvPolynomial I F) (r : I → Fin (k+1)) (z : Params d r → F) :
    testIdeal f d r ≤ RingHom.ker (eval z) ↔ pencil (products r z) = f := by
  rw [← sub_eq_zero, ← map_disc]
  unfold testIdeal
  simp only
  rw [Ideal.span_le]
  constructor
  · intro h
    ext m
    rw [coeff_map, coeff_zero]
    by_cases hm : m ∈ (discrepancy f d r).support
    · have := h ⟨m, hm, rfl⟩
      simpa using this
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
  · intro h
    rintro _ ⟨m, _, rfl⟩
    have := congrArg (coeff m) h
    rw [coeff_map, coeff_zero] at this
    simpa using this

theorem factor {d : ℕ} {F : Type} [Field F] (A : Matrix (Fin d) (Fin d) F) :
    ∃ (B : Matrix (Fin d) (Fin A.rank) F) (C : Matrix (Fin A.rank) (Fin d) F), B * C = A := by
  set S := LinearMap.range A.mulVecLin
  have hS : Module.finrank F S = A.rank := rfl
  let bs := Module.finBasisOfFinrankEq F S hS
  let col : Fin d → S := fun c => ⟨A.mulVecLin (Pi.single c 1), LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun a j => (bs j : Fin d → F) a, Matrix.of fun j c => bs.repr (col c) j, ?_⟩
  ext a c
  rw [Matrix.mul_apply]
  have e := bs.sum_repr (col c)
  have e2 := congrArg (fun v : S => (v : Fin d → F) a) e
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at e2
  have e3 : ((col c : S) : Fin d → F) a = A a c := by
    simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [e3] at e2
  rw [← e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

theorem solution' {F I : Type} [Field F] [IsAlgClosed F] [Fintype I]
    (f : MvPolynomial I F) (d k : ℕ) :
    (∃ A : I → Sq d F, (∀ i, (A i).rank ≤ k) ∧ pencil A = f) ↔
    ∃ r : I → Fin (k+1), (1 : MvPolynomial (Params d r) F) ∉ testIdeal f d r := by
  constructor
  · rintro ⟨A, hA, hf⟩
    let r : I → Fin (k+1) := fun i => ⟨(A i).rank, by have := hA i; omega⟩
    choose B C hBC using fun i => factor (A i)
    let z : Params d r → F := fun p =>
      match p with
      | ⟨i, .inl (a, j)⟩ => B i a j
      | ⟨i, .inr (j, b)⟩ => C i j b
    refine ⟨r, fun h1 => ?_⟩
    have hp : products r z = A := by
      funext i
      rw [← hBC i]
      rfl
    have hle := (test_le_iff f r z).mpr (by rw [hp, hf])
    have := hle h1
    simp at this
  · rintro ⟨r, hr⟩
    have hne : (zeroLocus F (testIdeal f d r)).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      have := vanishingIdeal_zeroLocus_eq_radical (K := F) (testIdeal f d r)
      rw [hE, vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
      exact hr (this ▸ Submodule.mem_top)
    obtain ⟨z, hz⟩ := hne
    rw [mem_zeroLocus_iff] at hz
    have hle : testIdeal f d r ≤ RingHom.ker (eval z) := by
      intro p hp
      have := hz p hp
      simpa [RingHom.mem_ker] using this
    refine ⟨products r z, fun i => ?_, (test_le_iff f r z).mp hle⟩
    unfold products
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    refine (Matrix.rank_le_width _).trans ?_
    have := (r i).isLt
    omega

end OMA.X279w1C

theorem OMA.solution : type_of% @OMA.S_mo_414492.main :=
  fun f d k => OMA.X279w1C.solution' f d k

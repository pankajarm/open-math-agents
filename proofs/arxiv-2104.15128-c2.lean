import OMAStatements.S_arxiv_2104_15128_c2
import Mathlib

namespace W2Norm
open Polynomial Matrix OMA.S_arxiv_2104_15128_c2

variable {A B D ι κ : Type} [CommRing A] [CommRing B] [CommRing D] [Algebra A B] [Algebra B D] [Algebra A D]
    [IsScalarTower A B D] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Discriminants in a tower of free algebras. -/
theorem discr_tower (b : Module.Basis ι A B) (c : Module.Basis κ B D) :
    Algebra.discr A (b.smulTower c) =
      Algebra.discr A b ^ Fintype.card κ * Algebra.norm A (Algebra.discr B c) := by
  have e : Algebra.traceMatrix A (b.smulTower c) =
      blockDiagonal (fun _ : κ => Algebra.traceMatrix A b) *
        (Matrix.comp κ κ ι ι A ((Algebra.traceMatrix B c).map (Algebra.leftMulMatrix b))).submatrix
          (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      submatrix_apply, comp_apply, map_apply, Equiv.prodComm_apply, Prod.swap]
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Module.Basis.smulTower_apply, Module.Basis.smulTower_apply]
    simp only
    have h1 : b i • c k * b j • c l = (b i * b j) • (c k * c l) := by rw [smul_mul_smul_comm]
    have : Module.Free B D := Module.Free.of_basis c
    have : Module.Finite B D := Module.Finite.of_basis c
    have : Module.Free A B := Module.Free.of_basis b
    have : Module.Finite A B := Module.Finite.of_basis b
    rw [h1, ← Algebra.trace_trace (S := B), map_smul, smul_eq_mul]
    have h2 : b i * b j * Algebra.trace B D (c k * c l) =
        b i * ∑ m, b.repr (Algebra.trace B D (c k * c l) * b j) m • b m := by
      rw [b.sum_repr]; ring
    rw [h2, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rw [Algebra.discr_def, e, det_mul, det_blockDiagonal, det_submatrix_equiv_self]
  congr 1
  · simp [Algebra.discr_def]
  · rw [Algebra.norm_eq_matrix_det b, Algebra.discr_def]
    exact (Matrix.det_det (M := Algebra.traceMatrix B c) (Algebra.leftMulMatrix b).toRingHom).symm

theorem discr_quad (c : Module.Basis (Fin 2) B D) (T N : B)
    (h0 : c 0 = 1) (h1 : c 1 * c 1 = T • c 1 - N • 1) : Algebra.discr B c = T ^ 2 - 4 * N := by
  have h1' : c 1 * c 1 = T • c 1 - N • c 0 := by rw [h0, h1]
  have t0 : Algebra.trace B D 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace c, map_one]; simp
  have t1 : Algebra.trace B D (c 1) = T := by
    rw [Algebra.trace_eq_matrix_trace c, Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul, h1', h0, mul_one, ← h0]
    simp
  have t2 : Algebra.trace B D (c 1 * c 1) = T ^ 2 - 2 * N := by
    rw [h1, map_sub, map_smul, map_smul, t0, t1, smul_eq_mul, smul_eq_mul]; ring
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0, one_mul, mul_one, t0, t1, t2]
  ring

theorem norm_disc (b : Module.Basis ι A B) (T N : B) :
    Algebra.norm A T ^ 2 - 4 * normConst b T N = Algebra.norm A (T ^ 2 - 4 * N) := by
  have ev : ∀ r : A, (normPolynomial b T N).eval r = Algebra.norm A (r • N + T ^ 2) := by
    intro r
    rw [Algebra.norm_eq_matrix_det b, normPolynomial, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
  have h := congrArg (Polynomial.eval (-4 : A)) (divX_mul_X_add (normPolynomial b T N))
  rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, ev, ev, zero_smul, zero_add, map_pow] at h
  have e : (-4 : A) • N + T ^ 2 = T ^ 2 - 4 * N := by
    rw [Algebra.smul_def, map_neg, map_ofNat]; ring
  rw [← e, ← h, normConst]; ring

end W2Norm

open W2Norm OMA.S_arxiv_2104_15128_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128_c2.main := by
  intro A B D ι _ _ _ _ _ _ _ _ _ b c T N h0 h1
  have hd : Algebra.discr A (b.smulTower c) = Algebra.discr A b ^ 2 * Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [discr_tower, discr_quad c T N h0 h1, Fintype.card_fin]
  refine ⟨hd, ?_⟩
  have hn := norm_disc b T N
  rw [← hn] at hd
  generalize Algebra.discr A (b.smulTower c) = δ at hd ⊢
  unfold NormAlg
  generalize Algebra.discr A b = d at hd ⊢
  generalize Algebra.norm A T = t at hd ⊢
  generalize normConst b T N = n at hd ⊢
  let u : QuadraticAlgebra A (-n) t := d • ⟨-t, 2⟩
  have hu : u * u = δ • 1 + (0 : A) • u := by
    rw [hd]
    ext <;> simp [u, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
  let f : QuadraticAlgebra A δ 0 →ₐ[A] QuadraticAlgebra A (-n) t := QuadraticAlgebra.lift ⟨u, hu⟩
  have hf : ∀ z, f z = ⟨z.re - z.im * d * t, 2 * d * z.im⟩ := by
    intro z
    simp only [f, QuadraticAlgebra.lift_apply_apply]
    ext <;> simp [u, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
  refine ⟨f, ?_, fun h2 => ⟨fun hb => ?_, fun hu => ?_⟩⟩
  · rw [hf]; ext <;> simp; ring
  · obtain ⟨z, hz⟩ := hb.2 ⟨0, 1⟩
    rw [hf] at hz
    have := congrArg QuadraticAlgebra.im hz
    simp only at this
    exact IsUnit.of_mul_eq_one (2 * z.im) (by linear_combination this)
  · obtain ⟨v, hv⟩ := (h2.mul hu).exists_right_inv
    constructor
    · intro x y hxy
      rw [hf, hf] at hxy
      have e1 := congrArg QuadraticAlgebra.re hxy
      have e2 := congrArg QuadraticAlgebra.im hxy
      simp only at e1 e2
      have e3 : x.im = y.im := by linear_combination v * e2 - (x.im - y.im) * hv
      ext
      · rw [e3] at e1; linear_combination e1
      · exact e3
    · intro w
      refine ⟨⟨w.re + w.im * v * d * t, w.im * v⟩, ?_⟩
      rw [hf]
      ext
      · simp
      · simp only; linear_combination w.im * hv

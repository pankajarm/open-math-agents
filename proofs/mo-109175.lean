import OMAStatements.S_mo_109175
import Mathlib

namespace W239P

open Matrix OMA.S_mo_109175

theorem step {d : ℕ} (A B D : Block d) (n : ℕ) (h : IsUnit D.det) :
    (tridiag A B (n+1) D).det = D.det * (tridiag A B n (A - Bᵀ * D⁻¹ * B)).det := by
  let _ := invertibleOfIsUnitDet D h
  show (fromBlocks D (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A)).det = _
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  cases n with
  | zero => ext i; exact i.elim0
  | succ n =>
    show fromBlocks A (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A)
        - (fromCols B 0)ᵀ * D⁻¹ * fromCols B 0 = fromBlocks (A - Bᵀ * D⁻¹ * B) (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A)
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
    ext (i|i) (j|j) <;> simp

theorem one_case {d : ℕ} (A B D : Block d) :
    (tridiag A B 1 D).det = D.det := by
  show (fromBlocks D (firstRow B 0) (firstRow B 0)ᵀ (tridiag A B 0 A)).det = _
  have h1 : firstRow B 0 = 0 := rfl
  rw [h1, transpose_zero, det_fromBlocks_zero₂₁]
  have : (tridiag A B 0 A).det = 1 := by
    rw [Matrix.det_isEmpty]
  rw [this, mul_one]

noncomputable def fstep {d : ℕ} (A B : Block d) (D : Block d) : Block d := A - Bᵀ * D⁻¹ * B

theorem gen {d : ℕ} (A B : Block d) : ∀ (n : ℕ) (D : Block d),
    (∀ k, k + 1 < n → IsUnit ((fstep A B)^[k] D).det) →
    (tridiag A B n D).det = sweep A B n D := by
  intro n
  induction n with
  | zero => intro D _; rw [Matrix.det_isEmpty]; rfl
  | succ n ih =>
    intro D h
    cases n with
    | zero => rw [one_case]; show _ = D.det * 1; ring
    | succ n =>
      have h0 : IsUnit D.det := h 0 (by omega)
      rw [step A B D _ h0]
      show _ = D.det * sweep A B (n+1) (A - Bᵀ * D⁻¹ * B)
      rw [ih]
      intro k hk
      have := h (k+1) (by omega)
      rwa [Function.iterate_succ_apply] at this

theorem sweep_prod {d : ℕ} (A B : Block d) : ∀ (n : ℕ) (D : Block d),
    sweep A B n D = ∏ k ∈ Finset.range n, ((fstep A B)^[k] D).det := by
  intro n
  induction n with
  | zero => intro D; rfl
  | succ n ih =>
    intro D
    show D.det * sweep A B n (A - Bᵀ * D⁻¹ * B) = _
    rw [Finset.prod_range_succ', ih]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    unfold fstep
    ring

theorem shift {d : ℕ} (A B : Block d) (t : ℝ) : ∀ (n : ℕ) (D : Block d),
    scalar (Blocks d n) t - tridiag A B n D = tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - D) := by
  intro n
  induction n with
  | zero => intro D; ext i; exact i.elim0
  | succ n ih =>
    intro D
    show scalar (Blocks d (n+1)) t - fromBlocks D (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A) =
      fromBlocks (scalar (Fin d) t - D) (firstRow (-B) n) (firstRow (-B) n)ᵀ
        (tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - A))
    rw [← ih A]
    have hf : firstRow (-B) n = - firstRow B n := by
      cases n with
      | zero => ext i j; exact j.elim0
      | succ n => show fromCols (-B) 0 = - fromCols B 0; rw [fromCols_neg, neg_zero]
    rw [hf]
    ext (i|i) (j|j) <;> simp [scalar_apply, diagonal_apply, fromBlocks]

end W239P

open Matrix W239P in
theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  intro d n A B
  classical
  refine ⟨(Finset.range n).biUnion (fun m =>
    (charpoly (OMA.S_mo_109175.tridiag A B (m+1) A)).roots.toFinset), ?_⟩
  intro t ht
  have key : ∀ m D, (charpoly (OMA.S_mo_109175.tridiag A B m D)).eval t =
      (OMA.S_mo_109175.tridiag (scalar (Fin d) t - A) (-B) m (scalar (Fin d) t - D)).det := by
    intro m D
    rw [eval_charpoly, shift]
  have hnz : ∀ m, m < n → (charpoly (OMA.S_mo_109175.tridiag A B (m+1) A)).eval t ≠ 0 := by
    intro m hm h0
    apply ht
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_range.2 hm, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic _).ne_zero]
    exact h0
  have units : ∀ k, k < n → IsUnit ((fstep (scalar (Fin d) t - A) (-B))^[k] (scalar (Fin d) t - A)).det := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h1 := hnz k hk
      rw [key, gen, sweep_prod, Finset.prod_range_succ] at h1
      · exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h1)
      · intro j hj; exact ih j (by omega) (by omega)
  rw [key, gen]
  intro k hk
  exact units k (by omega)

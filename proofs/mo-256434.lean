import OMAStatements.S_mo_256434
import Mathlib

-- Credit: @pankajarm

open Matrix

namespace OMA.X256434
open OMA.S_mo_256434

theorem ext_det {K : Type} [Field K] {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] (T : Matrix ι ι K) (A : Matrix J J K) (L : Matrix J ι K)
    (R : Matrix Unit J K) (b : Matrix ι Unit K) :
    det (fromBlocks 1 0 (-(L * T)) A +
      (of fun i j => Sum.elim (fun a => (1 : Matrix ι ι K) a j) (fun _ => 0) i : Matrix (ι ⊕ J) ι K) * b *
        (of fun _ j => Sum.elim (fun _ => 0) (R ()) j : Matrix Unit (ι ⊕ J) K)) = det (A + L * (T * b) * R) := by
  have h : fromBlocks 1 0 (-(L * T)) A +
      (of fun i j => Sum.elim (fun a => (1 : Matrix ι ι K) a j) (fun _ => 0) i : Matrix (ι ⊕ J) ι K) * b *
        (of fun _ j => Sum.elim (fun _ => 0) (R ()) j : Matrix Unit (ι ⊕ J) K) = fromBlocks 1 (b * R) (-(L * T)) A := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, fromBlocks, Matrix.one_apply]
  rw [h, det_fromBlocks_one₁₁]
  congr 1
  simp [Matrix.mul_assoc, sub_eq_add_neg, Matrix.neg_mul]

open scoped Classical in
theorem value_eq {K : Type} [Field K] {d : YoungDiagram} (q t : K) :
    ∀ (xs : List K) (b : Matrix (Shape d) Unit K),
      (blocks d q t xs).value b = ∑ u, skewP q t xs u * b u () := by
  intro xs
  induction xs with
  | nil =>
    intro b
    simp only [blocks, skewP]
    change Matrix.det (0 + (of fun (_ : Unit) u => if u = (⟨d, le_rfl⟩ : Shape d) then (1:K) else 0) * b * 1 : Matrix Unit Unit K) = _
    rw [Matrix.det_unique]
    simp [Matrix.mul_apply, ite_mul]
  | cons x xs ih =>
    intro b
    have key := ih ((of (fun v u => strip q t x u v) : Matrix (Shape d) (Shape d) K) * b)
    have e1 : (blocks d q t (x :: xs)).value b = (blocks d q t xs).value ((of (fun v u => strip q t x u v) : Matrix (Shape d) (Shape d) K) * b) := by
      simp only [blocks]
      unfold Border.value
      exact @ext_det K _ (Shape d) (blocks d q t xs).idx _ _ (blocks d q t xs).ft (blocks d q t xs).de _ _ _ _ b
    rw [e1, key]
    simp only [skewP, Matrix.mul_apply, of_apply, Finset.sum_mul, Finset.mul_sum, Fintype.univ_unit, Finset.sum_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring

end OMA.X256434

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  intro F _ q t outer inner
  have h : ∀ xs : List F, OMA.S_mo_256434.skewP q t xs inner = OMA.S_mo_256434.formula q t xs inner := by
    intro xs
    unfold OMA.S_mo_256434.formula
    rw [OMA.X256434.value_eq]
    simp
  exact ⟨h, fun n => h _⟩

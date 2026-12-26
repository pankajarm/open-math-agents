import OMAStatements.S_mo_266935
import Mathlib

namespace OMA_H_O
open MeasureTheory OMA.S_mo_266935
open Matrix hiding diag

noncomputable def U (n : ℕ) : Mat n := fun i j =>
  if i = 0 then (if j = 0 then 5/4 else if j = 1 then 3/4 else 0)
  else if i = 1 then (if j = 0 then 3/4 * Complex.I else if j = 1 then 5/4 * Complex.I else 0)
  else if i = j then 1 else 0

noncomputable def V (n : ℕ) : Mat n := parity n * (U n)ᵀ

lemma ss_ne_zero {n : ℕ} (i : Fin n) : (i.succ.succ : Fin (n+2)) ≠ 0 := Fin.succ_ne_zero _
lemma ss_ne_one {n : ℕ} (i : Fin n) : (i.succ.succ : Fin (n+2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma VU (n : ℕ) : V n * U n = 1 := by
  have hI := Complex.I_mul_I
  have key : ∀ i j : Idx n, (V n * U n) i j = (1 : Mat n) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [V, parity, Matrix.diagonal_mul, Matrix.transpose_apply, Fin.succ_zero_eq_one]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [U, ss_ne_zero, ss_ne_one, (ss_ne_zero _).symm, (ss_ne_one _).symm, Matrix.one_apply] <;>
    first
    | (ring_nf; simp; done)
    | (ring_nf; simp; norm_num; done)
    | simp only [eq_comm]
  ext i j
  exact key i j

lemma UV (n : ℕ) : U n * V n = 1 := mul_eq_one_comm.mp (VU n)

lemma PP (n : ℕ) : parity n * parity n = 1 := by
  unfold parity
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

lemma PU (n : ℕ) : parity n * (U n).map star = U n := by
  ext i j
  simp only [parity, Matrix.diagonal_mul, Matrix.map_apply, U]
  by_cases h0 : i = 0
  · subst h0
    split_ifs <;> simp_all
  · by_cases h1 : i = 1
    · subst h1
      split_ifs <;> simp_all
    · split_ifs <;> simp_all

lemma Ustar (n : ℕ) : (U n).map star = parity n * U n := by
  conv_rhs => rw [← PU n, ← Matrix.mul_assoc, PP, Matrix.one_mul]

noncomputable def build (n : ℕ) (x : Levels n) : Mat n := U n * diag x * V n
noncomputable def read (n : ℕ) (H : Mat n) : Levels n := fun i => ((V n * H * U n) i i).re

lemma cont_build (n : ℕ) : Continuous (build n) := by
  unfold build diag
  have : Continuous (fun x : Levels n => (diagonal (fun i => (x i : ℂ)) : Mat n)) :=
    Continuous.matrix_diagonal (by fun_prop)
  exact (continuous_const.matrix_mul this).matrix_mul continuous_const

lemma cont_read (n : ℕ) : Continuous (read n) := by
  unfold read
  refine continuous_pi fun i => Complex.continuous_re.comp ?_
  exact Continuous.matrix_elem
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const) i i

lemma build_U (n : ℕ) (x : Levels n) : build n x * U n = U n * diag x := by
  rw [build, Matrix.mul_assoc, VU, Matrix.mul_one]

lemma read_build (n : ℕ) (x : Levels n) : read n (build n x) = x := by
  funext i
  rw [read, Matrix.mul_assoc, build_U, ← Matrix.mul_assoc, VU, Matrix.one_mul]
  simp [diag]

lemma P_symm (n : ℕ) : (parity n)ᵀ = parity n := by simp [parity]

lemma P_star (n : ℕ) : (parity n).map star = parity n := by
  ext i j
  simp only [parity, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma D_star {n : ℕ} (x : Levels n) : (diag x).map star = diag x := by
  ext i j
  simp only [diag, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma map_star_mul {n : ℕ} (A B : Mat n) : (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

lemma PD {n : ℕ} (x : Levels n) : parity n * diag x = diag x * parity n := by
  simp [parity, diag, Matrix.diagonal_mul_diagonal, mul_comm]

lemma build_symm (n : ℕ) (x : Levels n) : (build n x).IsSymm := by
  unfold Matrix.IsSymm build V
  have hd : (diag x)ᵀ = diag x := by simp [diag]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, P_symm, hd, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (parity n), PD, Matrix.mul_assoc]

lemma build_PT (n : ℕ) (x : Levels n) :
    parity n * (build n x).map star = build n x * parity n := by
  have ht : ((U n)ᵀ).map star = (U n)ᵀ * parity n := by
    rw [Matrix.transpose_map, Ustar, Matrix.transpose_mul, P_symm]
  unfold build V
  rw [map_star_mul, map_star_mul, map_star_mul, D_star, P_star, ht, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (parity n) _ (diag x), PU]
  simp only [Matrix.mul_assoc]

lemma build_charpoly (n : ℕ) (x : Levels n) : (build n x).charpoly = (diag x).charpoly := by
  rw [build, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, VU, Matrix.one_mul]

lemma build_entry (n : ℕ) (x : Levels n) :
    build n x 0 1 = 15/16 * Complex.I * ((x 0 : ℂ) - x 1) := by
  have : build n x 0 1 = ∑ k, U n 0 k * (x k : ℂ) * ((if k = 1 then -1 else 1) * U n 1 k) := by
    simp [build, V, diag, parity, Matrix.mul_apply (M := U n * _), Matrix.mul_diagonal,
      Matrix.diagonal_mul]
  rw [this, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [U, ss_ne_zero, ss_ne_one]
  ring

lemma build_nh (n : ℕ) (x : Levels n) (hx : StrictMono x) : ¬ (build n x).IsHermitian := by
  intro h
  have h1 := h.apply 0 1
  rw [(build_symm n x).apply 0 1, build_entry] at h1
  have h2 := congrArg Complex.im h1
  have h3 : x 0 < x 1 := hx (by simp)
  simp at h2
  linarith

lemma meas_strict (n : ℕ) : IsOpen {x : Levels n | StrictMono x} := by
  have : {x : Levels n | StrictMono x} = ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i < x j} := by
    ext x
    simp [StrictMono]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

lemma cont_gaps (n : ℕ) : Continuous (gaps : Levels n → _) := by
  unfold gaps
  fun_prop
end OMA_H_O

open MeasureTheory OMA.S_mo_266935 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_266935.main := by
  intro n
  letI I1 : MeasurableSpace (Mat n) := borel (Mat n)
  haveI I2 : BorelSpace (Mat n) := ⟨rfl⟩
  have mb : Measurable (OMA_H_O.build n) := (cont_build n).measurable
  have mr : Measurable (OMA_H_O.read n) := (cont_read n).measurable
  have hrb : OMA_H_O.read n ∘ OMA_H_O.build n = id := funext (read_build n)
  refine ⟨OMA_H_O.build n, OMA_H_O.read n, OMA_H_O.U n, cont_build n, cont_read n,
    IsUnit.of_mul_eq_one _ (UV n), PU n, fun x => ⟨read_build n x, build_symm n x, build_PT n x,
      build_U n x, build_charpoly n x, build_nh n x⟩, ?_⟩
  intro μ _ hμ
  have hmap : (μ.map (OMA_H_O.build n)).map (OMA_H_O.read n) = μ := by
    rw [Measure.map_map mr mb, hrb, Measure.map_id]
  refine ⟨?_, hmap, ?_⟩
  · have a1 : ∀ᵐ H ∂(μ.map (OMA_H_O.build n)), StrictMono (OMA_H_O.read n H) := by
      refine (ae_map_iff mb.aemeasurable (mr (meas_strict n).measurableSet)).2 ?_
      filter_upwards [hμ] with x hx
      rw [read_build]; exact hx
    have a2 : ∀ᵐ H ∂(μ.map (OMA_H_O.build n)),
        OMA_H_O.build n (OMA_H_O.read n H) = H := by
      refine (ae_map_iff mb.aemeasurable
        (isClosed_eq ((cont_build n).comp (cont_read n)) continuous_id).measurableSet).2 ?_
      refine Filter.Eventually.of_forall fun x => ?_
      simp [read_build]
    filter_upwards [a1, a2] with H h1 h2
    have e1 := build_nh n _ h1
    have e2 := build_symm n (OMA_H_O.read n H)
    have e3 := build_PT n (OMA_H_O.read n H)
    have e4 := build_U n (OMA_H_O.read n H)
    rw [h2] at e1 e2 e3 e4
    exact ⟨h1, e1, e2, e3, e4⟩
  · have := Measure.map_map (μ := μ.map (OMA_H_O.build n)) (cont_gaps n).measurable mr
    rw [hmap] at this
    exact this.symm

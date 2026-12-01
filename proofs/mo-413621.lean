import OMAStatements.S_mo_413621
import Mathlib

namespace OMA.S_mo_413621
open Filter Matrix
open scoped Topology

private noncomputable def tReal (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private noncomputable def tC (n : ℕ) : ℂ := (tReal n : ℂ)

private lemma tReal_ne_zero (n : ℕ) : tReal n ≠ 0 := by
  unfold tReal
  positivity

private lemma tC_ne_zero (n : ℕ) : tC n ≠ 0 := by
  unfold tC
  exact_mod_cast tReal_ne_zero n

private lemma tendsto_tC : Tendsto tC atTop (𝓝 (0 : ℂ)) := by
  have h : Tendsto tReal atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [show tC = Complex.ofReal ∘ tReal from rfl, ← Complex.ofReal_zero]
  exact (Complex.continuous_ofReal.tendsto 0).comp h

private noncomputable def Aseq (b : Bool) (n : ℕ) : M :=
  match b with
  | false => 0
  | true =>
    let z := tC n
    Matrix.of ![![0, z, 0], ![0, z ^ 2, z], ![0, 0, Complex.I * z ^ 2]]

private noncomputable def Bseq (b : Bool) (n : ℕ) : M :=
  match b with
  | false => 0
  | true =>
    let z := tC n
    Matrix.of ![![0, z, 1 + Complex.I], ![0, z ^ 2, Complex.I * z], ![0, 0, -(Complex.I * z ^ 2)]]

private noncomputable def Lmat (b : Bool) : M :=
  match b with
  | false => 0
  | true => Matrix.of ![![0, 0, 1 + Complex.I], ![0, 0, 0], ![0, 0, 0]]

private noncomputable def Pmat (n : ℕ) : M :=
  let z := tC n
  Matrix.of ![![1, 1, 1], ![0, z, Complex.I * z], ![0, 0, -(1 + Complex.I) * z ^ 2]]

private noncomputable def dvec (n : ℕ) : Fin 3 → ℂ :=
  let z := tC n
  ![0, z ^ 2, Complex.I * z ^ 2]

private lemma conjImage_true (n : ℕ) : ConjImage (Aseq true n) (Bseq true n) := by
  refine ⟨Pmat n, dvec n, ?_, ?_, ?_⟩
  · rw [Pmat, det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hz : tC n ≠ 0 := tC_ne_zero n
    have hI : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    convert mul_ne_zero (neg_ne_zero.mpr hI) (pow_ne_zero 3 hz) using 1
    ring
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [Aseq, Pmat, dvec] <;>
      (try ring_nf) <;> (try simp [Complex.I_sq]) <;> ring
  · ext i j
    have hst : (starRingEnd ℂ) (tC n) = tC n := Complex.conj_ofReal (tReal n)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [Bseq, Pmat, dvec, Complex.conj_I, hst] <;>
      (try ring_nf) <;> (try simp [Complex.I_sq]) <;> ring

private lemma tendsto_matrix_iff {f : ℕ → M} {L : M} :
    Tendsto f atTop (𝓝 L) ↔ ∀ i j : Fin 3, Tendsto (fun n => f n i j) atTop (𝓝 (L i j)) := by
  have h1 : Tendsto f atTop (𝓝 L) ↔ Tendsto (fun n i => f n i) atTop (𝓝 (fun i => L i)) :=
    Iff.rfl
  rw [h1, tendsto_pi_nhds]
  simp only [tendsto_pi_nhds]

private lemma main_proof : ∃ A B : Bool → ℕ → M, ∃ L : Bool → M,
    L false ≠ L true ∧ ∀ b,
      (∀ n, ConjImage (A b n) (B b n)) ∧
      Tendsto (A b) atTop (𝓝 0) ∧ Tendsto (B b) atTop (𝓝 (L b)) := by
  refine ⟨Aseq, Bseq, Lmat, ?_, ?_⟩
  · intro h
    have h02 : Lmat false 0 2 = Lmat true 0 2 := congrFun (congrFun h 0) 2
    simp only [Lmat, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h02
    have := congrArg Complex.re h02
    norm_num at this
  · intro b
    cases b
    · refine ⟨?_, tendsto_const_nhds, tendsto_const_nhds⟩
      intro n
      refine ⟨1, 0, by simp, by simp [Aseq], by simp [Bseq]⟩
    · refine ⟨conjImage_true, ?_, ?_⟩
      · rw [tendsto_matrix_iff]
        intro i j
        have ht := tendsto_tC
        have ht2 : Tendsto (fun n => tC n ^ 2) atTop (𝓝 (0 : ℂ)) := by
          simpa using ht.pow 2
        have hIt2 : Tendsto (fun n => Complex.I * tC n ^ 2) atTop (𝓝 (0 : ℂ)) := by
          simpa using ht2.const_mul Complex.I
        fin_cases i <;> fin_cases j <;>
          simp [Aseq]
        · exact ht
        · exact ht2
        · exact ht
        · exact hIt2
      · rw [tendsto_matrix_iff]
        intro i j
        have ht := tendsto_tC
        have ht2 : Tendsto (fun n => tC n ^ 2) atTop (𝓝 (0 : ℂ)) := by
          simpa using ht.pow 2
        have hIt : Tendsto (fun n => Complex.I * tC n) atTop (𝓝 (0 : ℂ)) := by
          simpa using ht.const_mul Complex.I
        have hmIt2 : Tendsto (fun n => -(Complex.I * tC n ^ 2)) atTop (𝓝 (0 : ℂ)) := by
          simpa using (ht2.const_mul Complex.I).neg
        fin_cases i <;> fin_cases j <;>
          simp [Bseq, Lmat]
        · exact ht
        · exact ht2
        · exact hIt
        · exact hmIt2

end OMA.S_mo_413621

theorem OMA.solution : type_of% @OMA.S_mo_413621.main := OMA.S_mo_413621.main_proof

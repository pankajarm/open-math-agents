import OMAStatements.S_mo_297497
import Mathlib

namespace OMA_H_S
open OMA.S_mo_297497

lemma q_add (a b : Quaternion ℝ) : qToC2 (a + b) = qToC2 a + qToC2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qToC2] <;> ring

lemma q_mul (a b : Quaternion ℝ) : qToC2 (a * b) = qToC2 a * qToC2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qToC2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma q_zero : qToC2 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qToC2] <;> rfl

lemma q_one : qToC2 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [qToC2] <;> rfl

lemma c_one (n : ℕ) : quatToComplex n 1 = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · subst h
    simp [quatToComplex, q_one, Matrix.one_apply]
  · simp [quatToComplex, Matrix.one_apply, h, q_zero]

lemma c_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quatToComplex n (A * B) = quatToComplex n A * quatToComplex n B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hs : ∀ s : Finset (Fin n), qToC2 (∑ k ∈ s, A a k * B k b)
      = ∑ k ∈ s, qToC2 (A a k) * qToC2 (B k b) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [q_zero]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, q_add, q_mul, ih]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [quatToComplex]
  rw [Matrix.mul_apply, hs, Matrix.sum_apply]
  simp only [Matrix.mul_apply]

lemma JJ (n : ℕ) : JMat n * JMat n = -1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [JMat, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · fin_cases i <;> fin_cases j <;> by_cases h : a = b <;> simp [h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

lemma MJ (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (a b : Fin n) (i : Fin 2) :
    (M * JMat n) (a, i) (b, 0) = M (a, i) (b, 1) ∧
    (M * JMat n) (a, i) (b, 1) = -M (a, i) (b, 0) := by
  constructor <;>
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [JMat, Fin.sum_univ_two]
    · intro c _ hc
      simp [JMat, hc]
    · simp

lemma JM (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (a b : Fin n) (j : Fin 2) :
    (JMat n * M) (a, 0) (b, j) = -M (a, 1) (b, j) ∧
    (JMat n * M) (a, 1) (b, j) = M (a, 0) (b, j) := by
  constructor <;>
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [JMat, Fin.sum_univ_two]
    · intro c _ hc
      simp [JMat, Ne.symm hc]
    · simp

lemma img (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    (∃ A, quatToComplex n A = M) ↔ M * JMat n = JMat n * M.map (starRingEnd ℂ) := by
  constructor
  · rintro ⟨A, rfl⟩
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, (MJ n _ a b _).1, (MJ n _ a b _).2,
        (JM n _ a b _).1, (JM n _ a b _).2, Matrix.map_apply] <;>
      apply Complex.ext <;> simp [quatToComplex, qToC2]
  · intro h
    refine ⟨fun a b => ⟨(M (a,0) (b,0)).re, (M (a,0) (b,0)).im, (M (a,1) (b,0)).re,
      -(M (a,1) (b,0)).im⟩, ?_⟩
    ext ⟨a, i⟩ ⟨b, j⟩
    have h1 := congrFun (congrFun h (a, 0)) (b, 0)
    have h2 := congrFun (congrFun h (a, 1)) (b, 0)
    rw [(MJ n _ a b _).1, (JM n _ a b _).1, Matrix.map_apply] at h1
    rw [(MJ n _ a b _).1, (JM n _ a b _).2, Matrix.map_apply] at h2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quatToComplex, qToC2, h1, h2]

section
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] (H : HypercomplexLie L)

lemma II (v : L) : H.I (H.I v) = -v := by
  simpa using LinearMap.congr_fun H.I_sq v
lemma Jsq (v : L) : H.J (H.J v) = -v := by
  simpa using LinearMap.congr_fun H.J_sq v
lemma Kd (v : L) : H.K v = H.I (H.J v) := by
  rw [← H.IJ_eq_K]; rfl
lemma JI (v : L) : H.J (H.I v) = -H.I (H.J v) := by
  have := LinearMap.congr_fun H.JI_eq_neg_K v
  simpa [Kd] using this

lemma main_id (X Y : L) :
    obataConn H X Y - obataConn H Y X = ⁅X, Y⁆ ∧
    obataConn H X (H.I Y) = H.I (obataConn H X Y) ∧
    obataConn H X (H.J Y) = H.J (obataConn H X Y) := by
  have NI := H.N_I
  have NJ := H.N_J
  have NK : ∀ X Y : L, nijenhuis H.K X Y = 0 := H.N_K
  unfold nijenhuis at NI NJ NK
  simp only [Kd H] at NK
  have s1 : ⁅Y, X⁆ = -⁅X, Y⁆ := (lie_skew _ _).symm
  have s2 : ⁅H.I Y, X⁆ = -⁅X, H.I Y⁆ := (lie_skew _ _).symm
  have s3 : ⁅Y, H.J X⁆ = -⁅H.J X, Y⁆ := (lie_skew _ _).symm
  have s4 : ⁅H.I Y, H.J X⁆ = -⁅H.J X, H.I Y⁆ := (lie_skew _ _).symm
  unfold obataConn
  simp only [Kd H]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := (simp only [s1, s2, s3, s4, map_add, map_sub, map_neg, map_zero, II H, Jsq H, JI H, lie_neg, neg_lie, neg_neg]; module))
      ((-1:ℝ)/4) • congrArg (fun v => v) (NJ (H.I (X)) (H.I (Y))) +
      ((-1:ℝ)/4) • congrArg (fun v => v) (NI (X) (Y)) +
      ((1:ℝ)/4) • congrArg (fun v => H.J (v)) (NI (X) (H.J (Y))) +
      ((1:ℝ)/4) • congrArg (fun v => H.J (v)) (NI (H.J (X)) (Y)) +
      ((1:ℝ)/4) • congrArg (fun v => v) (NI (H.J (X)) (H.J (Y))) +
      ((1:ℝ)/4) • congrArg (fun v => v) (NJ (X) (Y)) +
      ((-1:ℝ)/4) • congrArg (fun v => H.I (v)) (NJ (X) (H.I (Y))) +
      ((-1:ℝ)/4) • congrArg (fun v => H.I (v)) (NJ (H.I (X)) (Y))
  · linear_combination (norm := (simp only [map_add, map_sub, map_neg, map_zero, map_smul, II H, Jsq H, JI H, lie_neg, neg_lie, neg_neg]; module))
      ((1:ℝ)/2) • congrArg (fun v => H.I (v)) (NI (X) (Y)) +
      ((-1:ℝ)/2) • congrArg (fun v => H.I (H.J (v))) (NI (X) (H.J (Y)))
  · linear_combination (norm := (simp only [map_add, map_sub, map_neg, map_zero, map_smul, II H, Jsq H, JI H, lie_neg, neg_lie, neg_neg]; module))
      0

lemma isOb : ∃ n : L →ₗ[ℝ] L →ₗ[ℝ] L, IsObataConn H n ∧ ∀ X Y, n X Y = obataConn H X Y := by
  let n : L →ₗ[ℝ] L →ₗ[ℝ] L := LinearMap.mk₂ ℝ (obataConn H)
    (fun a b c => by
      simp only [obataConn, map_add, add_lie]; module)
    (fun r a b => by
      simp only [obataConn, map_smul, smul_lie]; module)
    (fun a b c => by
      simp only [obataConn, map_add, lie_add]; module)
    (fun r a b => by
      simp only [obataConn, map_smul, lie_smul]; module)
  have hn : ∀ X Y, n X Y = obataConn H X Y := fun _ _ => rfl
  refine ⟨n, ⟨?_, ?_, ?_, ?_⟩, hn⟩
  · intro X Y; simp only [hn]; exact (main_id H X Y).1
  · intro X Y; simp only [hn]; exact (main_id H X Y).2.1
  · intro X Y; simp only [hn]; exact (main_id H X Y).2.2
  · intro X Y
    simp only [hn, Kd H]
    rw [(main_id H X _).2.1, (main_id H X Y).2.2]

lemma uniq (n m : L →ₗ[ℝ] L →ₗ[ℝ] L) (hn : IsObataConn H n) (hm : IsObataConn H m)
    (X Y : L) : n X Y = m X Y := by
  obtain ⟨t, i, j, -⟩ := hn
  obtain ⟨t', i', j', -⟩ := hm
  let A : L → L → L := fun X Y => n X Y - m X Y
  have sym : ∀ X Y, A X Y = A Y X := by
    intro X Y
    have := (t X Y).trans (t' X Y).symm
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this
  have ai : ∀ X Y, A X (H.I Y) = H.I (A X Y) := by
    intro X Y; simp only [A, i, i', map_sub]
  have aj : ∀ X Y, A X (H.J Y) = H.J (A X Y) := by
    intro X Y; simp only [A, j, j', map_sub]
  have e1 : A (H.I X) (H.J Y) = H.J (H.I (A X Y)) := by
    rw [aj, sym, ai, sym]
  have e2 : A (H.I X) (H.J Y) = H.I (H.J (A X Y)) := by
    rw [sym, ai, sym, aj]
  have e3 := e1.symm.trans e2
  rw [JI H] at e3
  have e4 : (2:ℝ) • H.I (H.J (A X Y)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← e3]
    exact neg_add_cancel _
  have e5 : H.I (H.J (A X Y)) = 0 := (smul_eq_zero.mp e4).resolve_left two_ne_zero
  have e6 := congrArg (fun v => H.J (H.I v)) e5
  simp only [II H, map_neg, Jsq H, neg_neg, map_zero] at e6
  exact sub_eq_zero.mp e6

end
end OMA_H_S

open OMA.S_mo_297497 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_297497.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, c_one n, ?_, c_mul n, img n, ?_, ?_, ?_⟩
    · intro A B h
      ext a b : 1
      have h1 := congrFun (congrFun h (a, 0)) (b, 0)
      have h2 := congrFun (congrFun h (a, 1)) (b, 0)
      simp [quatToComplex, qToC2, Complex.ext_iff] at h1 h2
      ext
      · exact h1.1
      · exact h1.2
      · exact h2.1
      · exact h2.2
    · intro A B
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [quatToComplex, q_add]
    · intro M hM
      have h := congrArg Matrix.det hM
      rw [Matrix.det_mul, Matrix.det_mul] at h
      have hc : (M.map (starRingEnd ℂ)).det = starRingEnd ℂ M.det :=
        (RingHom.map_det (starRingEnd ℂ) M).symm
      have hJ : (JMat n).det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det (JJ n)
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_neg, Matrix.det_one, mul_one] at this
        exact pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0) this.symm
      rw [hc, mul_comm] at h
      exact Complex.conj_eq_iff_im.mp (mul_left_cancel₀ hJ h).symm
    · unfold isSLH
      rw [c_one, Matrix.det_one]
    · intro A B hA hB
      unfold isSLH at *
      rw [c_mul, Matrix.det_mul, hA, hB, one_mul]
  · intro q
    rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [qToC2, pow_two] <;> ring
  · intro L _ _ H
    obtain ⟨n, h1, h2⟩ := isOb H
    refine ⟨n, ⟨h1, h2⟩, ?_⟩
    intro m hm
    exact LinearMap.ext₂ fun X Y => (hm.2 X Y).trans (h2 X Y).symm
  · intro L _ _ H nabla hn hc X Y Z
    obtain ⟨n, h1, h2⟩ := isOb H
    have he : ∀ X Y, nabla X Y = obataConn H X Y := fun X Y =>
      (uniq H nabla n hn h1 X Y).trans (h2 X Y)
    have key : ∀ X Y Z : L, nabla X (nabla Y Z) = 0 := by
      intro X Y Z
      have z : ∀ (W a b : L), nabla W ⁅a, b⁆ = 0 ∧ nabla W (H.I ⁅a, b⁆) = 0 ∧
          nabla W (H.J ⁅a, b⁆) = 0 ∧ nabla W (H.I (H.J ⁅a, b⁆)) = 0 := by
        intro W a b
        have c : ∀ V : L, ⁅V, ⁅a, b⁆⁆ = 0 ∧ ⁅V, H.I ⁅a, b⁆⁆ = 0 ∧
            ⁅V, H.J ⁅a, b⁆⁆ = 0 ∧ ⁅V, H.I (H.J ⁅a, b⁆)⁆ = 0 := by
          intro V
          have := hc V a b
          simpa only [Kd H] using this
        have h0 : nabla W ⁅a, b⁆ = 0 := by
          rw [he]
          simp [obataConn, Kd H, (c _).1, (c _).2.2.1]
        refine ⟨h0, ?_, ?_, ?_⟩
        · rw [hn.2.1, h0, map_zero]
        · rw [hn.2.2.1, h0, map_zero]
        · rw [hn.2.1, hn.2.2.1, h0, map_zero, map_zero]
      rw [he Y Z]
      simp only [obataConn, Kd H, map_smul, map_add, map_sub, (z _ _ _).1, (z _ _ _).2.1,
        (z _ _ _).2.2.1, (z _ _ _).2.2.2, add_zero, sub_zero, smul_zero]
    refine ⟨key X Y Z, ?_⟩
    have c0 : nabla ⁅X, Y⁆ Z = 0 := by
      have ht := hn.1 ⁅X, Y⁆ Z
      have h3 : nabla Z ⁅X, Y⁆ = 0 := by
        rw [he]
        have c : ∀ V : L, ⁅V, ⁅X, Y⁆⁆ = 0 ∧ ⁅V, H.J ⁅X, Y⁆⁆ = 0 :=
          fun V => ⟨(hc V X Y).1, (hc V X Y).2.2.1⟩
        simp [obataConn, Kd H, (c _).1, (c _).2]
      have h4 : ⁅⁅X, Y⁆, Z⁆ = 0 := by
        rw [← lie_skew, (hc Z X Y).1, neg_zero]
      rw [h3, h4, sub_zero] at ht
      exact ht
    unfold connCurvature
    rw [key, key, c0]
    simp

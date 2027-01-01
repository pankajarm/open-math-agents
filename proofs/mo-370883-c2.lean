import OMAStatements.S_mo_370883_c2
import Mathlib

open Matrix OMA.S_mo_370883_c2

namespace Mo370883c2

/-! ### Two traceless quadratic forms in three variables have a common zero -/

/-- A quadratic form in three variables. -/
def qf (p q r d e f x y z : ℝ) : ℝ :=
  p * x ^ 2 + q * y ^ 2 + r * z ^ 2 + d * (x * y) + e * (y * z) + f * (x * z)

/-- Common zero of a diagonal form and a general form. -/
def CommonZero (a b c p q r d e f : ℝ) : Prop :=
  ∃ x y z : ℝ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 ∧
    qf p q r d e f x y z = 0

lemma same_sign {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) (s t : ℝ) :
    0 < g s → 0 < g t := by
  intro hs
  by_contra ht
  push Not at ht
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨t, ht⟩ ⟨s, hs.le⟩
  exact h0 u hu

lemma core (a b c p q r d e f : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (habc : a + b + c = 0)
    (hpqr : p + q + r = 0) : CommonZero a b c p q r d e f := by
  by_contra hno
  have hne : ∀ x y z : ℝ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 →
      qf p q r d e f x y z ≠ 0 := fun x y z h1 h2 h3 => hno ⟨x, y, z, h1, h2, h3⟩
  have hab : 0 < a + b := by linarith
  have hc : c = -(a + b) := by linarith
  let w : ℝ → ℝ := fun t => Real.sqrt ((a + b * t ^ 2) / (a + b))
  have hw : ∀ t, w t ^ 2 = (a + b * t ^ 2) / (a + b) := fun t => Real.sq_sqrt (by positivity)
  have hwc : Continuous w := by
    simp only [w]
    fun_prop
  have w1 : w 1 = 1 := by
    simp only [w]
    rw [one_pow, mul_one, div_self hab.ne', Real.sqrt_one]
  -- paths from the four sign vectors
  have path : ∀ s u : ℝ, s ^ 2 = 1 → u ^ 2 = 1 →
      ∀ t t' : ℝ, 0 < qf p q r d e f 1 (s * t) (u * w t) →
        0 < qf p q r d e f 1 (s * t') (u * w t') := by
    intro s u hs hu
    refine same_sign (g := fun t => qf p q r d e f 1 (s * t) (u * w t)) ?_ ?_
    · unfold qf
      fun_prop
    · intro t
      apply hne
      · simp
      · rw [mul_pow, mul_pow, hs, hu, hw, hc]
        field_simp
        ring
  have arc : 0 < qf p q r d e f 1 0 (w 0) ↔ 0 < qf p q r d e f 1 0 (-w 0) := by
    rcases ha.eq_or_lt with h0 | hpos
    · have : w 0 = 0 := by simp [w, ← h0]
      rw [this, neg_zero]
    · have hw0 : w 0 ≠ 0 := by
        have : w 0 ^ 2 ≠ 0 := by
          rw [hw]
          positivity
        exact fun h => this (by rw [h]; ring)
      have hk : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (by positivity)
      have harc := same_sign
        (g := fun t => qf p q r d e f (Real.cos t) (Real.sqrt (a / b) * Real.sin t) (w 0)) (by
          unfold qf
          fun_prop) (by
          intro t
          apply hne
          · exact fun h => hw0 h.2.2
          · rw [mul_pow, hk, hw, hc]
            have := Real.sin_sq_add_cos_sq t
            field_simp
            have h2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith
            rw [h2]
            ring)
      have e1 := harc 0 Real.pi
      have e2 := harc Real.pi 0
      simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, mul_zero] at e1 e2
      have e3 : qf p q r d e f (-1) 0 (w 0) = qf p q r d e f 1 0 (-w 0) := by
        unfold qf; ring
      rw [e3] at e1 e2
      exact ⟨e1, e2⟩
  have hv : ∀ s u : ℝ, s ^ 2 = 1 → u ^ 2 = 1 →
      (0 < qf p q r d e f 1 s u ↔ 0 < qf p q r d e f 1 0 (u * w 0)) := by
    intro s u hs hu
    have h1 := path s u hs hu 1 0
    have h2 := path s u hs hu 0 1
    rw [w1, mul_one, mul_one, mul_zero] at h1 h2
    exact ⟨h1, h2⟩
  have v1 := hv 1 1 (by norm_num) (by norm_num)
  have v2 := hv (-1) 1 (by norm_num) (by norm_num)
  have v3 := hv 1 (-1) (by norm_num) (by norm_num)
  have v4 := hv (-1) (-1) (by norm_num) (by norm_num)
  rw [one_mul] at v1 v2
  rw [neg_one_mul, ← arc] at v3 v4
  have hsum : qf p q r d e f 1 1 1 + qf p q r d e f 1 (-1) 1 + qf p q r d e f 1 1 (-1)
      + qf p q r d e f 1 (-1) (-1) = 0 := by
    unfold qf
    linear_combination 4 * hpqr
  have n1 := hne 1 1 1 (by norm_num) (by linear_combination habc)
  by_cases hpos : 0 < qf p q r d e f 1 0 (w 0)
  · have := v1.2 hpos
    have := v2.2 hpos
    have := v3.2 hpos
    have := v4.2 hpos
    linarith
  · have h1 := not_lt.1 (fun h => hpos (v1.1 h))
    have h2 := not_lt.1 (fun h => hpos (v2.1 h))
    have h3 := not_lt.1 (fun h => hpos (v3.1 h))
    have h4 := not_lt.1 (fun h => hpos (v4.1 h))
    exact n1 (by linarith)

lemma swap12 {a b c p q r d e f : ℝ} (h : CommonZero b a c q p r d f e) :
    CommonZero a b c p q r d e f := by
  obtain ⟨x, y, z, h1, h2, h3⟩ := h
  exact ⟨y, x, z, by tauto, by linarith, by unfold qf at *; linarith⟩

lemma swap13 {a b c p q r d e f : ℝ} (h : CommonZero c b a r q p e d f) :
    CommonZero a b c p q r d e f := by
  obtain ⟨x, y, z, h1, h2, h3⟩ := h
  exact ⟨z, y, x, by tauto, by linarith, by unfold qf at *; linarith⟩

lemma neg1 {a b c p q r d e f : ℝ} (h : CommonZero (-a) (-b) (-c) p q r d e f) :
    CommonZero a b c p q r d e f := by
  obtain ⟨x, y, z, h1, h2, h3⟩ := h
  exact ⟨x, y, z, h1, by linarith, h3⟩

lemma half (a b c p q r d e f : ℝ) (habc : a + b + c = 0) (hpqr : p + q + r = 0)
    (hb : 0 < b) : CommonZero a b c p q r d e f := by
  rcases le_total 0 a with ha | ha
  · exact core _ _ _ _ _ _ _ _ _ ha hb habc hpqr
  · rcases le_total 0 c with hc | hc
    · exact swap13 (core _ _ _ _ _ _ _ _ _ hc hb (by linarith) (by linarith))
    · -- `a, c ≤ 0 < b`
      rcases ha.lt_or_eq with ha' | ha'
      · exact neg1 (swap12 (swap13 (core _ _ _ _ _ _ _ _ _ (by linarith) (by linarith)
          (by linarith) (by linarith))))
      · exact core _ _ _ _ _ _ _ _ _ ha'.ge hb habc hpqr

lemma common_zero (a b c p q r d e f : ℝ) (habc : a + b + c = 0) (hpqr : p + q + r = 0) :
    CommonZero a b c p q r d e f := by
  have nz : ∀ a b c p q r d e f : ℝ, a + b + c = 0 → p + q + r = 0 → b ≠ 0 →
      CommonZero a b c p q r d e f := by
    intro a b c p q r d e f h1 h2 hb
    rcases lt_or_gt_of_ne hb with h | h
    · exact neg1 (half _ _ _ _ _ _ _ _ _ (by linarith) h2 (by linarith))
    · exact half _ _ _ _ _ _ _ _ _ h1 h2 h
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · have hc : c = 0 := by linarith
      obtain ⟨x, y, z, h1, _, h3⟩ :=
        core 0 1 (-1) p q r d e f le_rfl one_pos (by norm_num) hpqr
      exact ⟨x, y, z, h1, by rw [ha, hb, hc]; ring, h3⟩
    · exact swap12 (nz _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) ha)
  · exact nz _ _ _ _ _ _ _ _ _ habc hpqr hb

/-- Two traceless `3 × 3` matrices, one of them symmetric, have a common isotropic vector. -/
lemma common_isotropic (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) (hAt : A.trace = 0)
    (hBt : B.trace = 0) : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x ⬝ᵥ A *ᵥ x = 0 ∧ x ⬝ᵥ B *ᵥ x = 0 := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hA
  let U : Matrix (Fin 3) (Fin 3) ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose] using this
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hD : Uᵀ * A * U = diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [U, star_eq_conjTranspose, Function.comp_def] using h
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (Uᵀ * M * U).trace = M.trace := by
    intro M
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have tA := htr A
  have tB := htr B
  rw [hD, hAt] at tA
  rw [hBt] at tB
  set R := Uᵀ * B * U with hR
  rw [trace_fin_three] at tA tB
  simp only [diagonal_apply_eq] at tA
  obtain ⟨x, y, z, h1, h2, h3⟩ := common_zero _ _ _ _ _ _ (R 0 1 + R 1 0) (R 1 2 + R 2 1)
    (R 0 2 + R 2 0) tA tB
  have hq : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (U *ᵥ ![x, y, z]) ⬝ᵥ M *ᵥ (U *ᵥ ![x, y, z]) = ![x, y, z] ⬝ᵥ (Uᵀ * M * U) *ᵥ ![x, y, z] := by
    intro M
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Uᵀ, vecMul_transpose]
  refine ⟨U *ᵥ ![x, y, z], ?_, ?_, ?_⟩
  · intro h0
    have h4 := congrArg (fun v => Uᵀ *ᵥ v) h0
    simp only [mulVec_mulVec, hU, one_mulVec, mulVec_zero] at h4
    exact h1 ⟨congrFun h4 0, congrFun h4 1, congrFun h4 2⟩
  · rw [hq, hD]
    simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      cons_val]
    linarith
  · rw [hq, ← hR]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      cons_val]
    unfold qf at h3
    linarith

/-! ### The upper bound in dimension three -/

/-- `x xᵀ - |x|²/3`. -/
noncomputable def dbl (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vecMulVec x x - ((x ⬝ᵥ x) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma dbl_not_distinct (x : Fin 3 → ℝ) : ¬ HasDistinctEigenvalues (dbl x) := by
  rintro ⟨l, hl, h⟩
  have key : ∀ i, l i = -((x ⬝ᵥ x) / 3) ∨ l i = 2 * (x ⬝ᵥ x) / 3 := by
    intro i
    obtain ⟨v, hv, hA⟩ := h i
    have hA' : (x ⬝ᵥ v) • x - ((x ⬝ᵥ x) / 3) • v = l i • v := by
      rw [← hA, dbl, sub_mulVec, vecMulVec_mulVec, smul_mulVec, one_mulVec]
      simp
    by_cases h0 : x ⬝ᵥ v = 0
    · left
      rw [h0, zero_smul, zero_sub, ← neg_smul] at hA'
      have := sub_eq_zero.2 hA'
      rw [← sub_smul] at this
      rcases smul_eq_zero.1 this with h1 | h1
      · linarith
      · exact absurd h1 hv
    · right
      have h1 := congrArg (fun u => x ⬝ᵥ u) hA'
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
      have h2 : (x ⬝ᵥ v) * (l i - 2 * (x ⬝ᵥ x) / 3) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 h0
      · linarith
  have h01 := hl.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hl.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hl.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases key 0 with a | a <;> rcases key 1 with b | b <;> rcases key 2 with c | c <;>
    first
      | exact h01 (a.trans b.symm)
      | exact h02 (a.trans c.symm)
      | exact h12 (b.trans c.symm)

lemma dbl_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : dbl x ≠ 0 := by
  intro h
  have e : ∀ i j, x i * x j - (x ⬝ᵥ x) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa [dbl, vecMulVec_apply] using this
  have e01 := e 0 1
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  simp only [one_apply_eq, mul_one] at e00 e11 e22
  rw [one_apply_ne (by decide), mul_zero, sub_zero] at e01
  have hs : (x ⬝ᵥ x) / 3 = 0 := by
    have : ((x ⬝ᵥ x) / 3) * ((x ⬝ᵥ x) / 3) = 0 := by
      calc ((x ⬝ᵥ x) / 3) * ((x ⬝ᵥ x) / 3) = (x 0 * x 0) * (x 1 * x 1) := by
            rw [sub_eq_zero.1 e00, sub_eq_zero.1 e11]
        _ = (x 0 * x 1) * (x 0 * x 1) := by ring
        _ = 0 := by rw [e01, zero_mul]
    exact mul_self_eq_zero.1 this
  rw [hs, sub_zero] at e00 e11 e22
  apply hx
  funext i
  fin_cases i
  · exact mul_self_eq_zero.1 e00
  · exact mul_self_eq_zero.1 e11
  · exact mul_self_eq_zero.1 e22

/-- Symmetric traceless `3 × 3` matrices. -/
def S0 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A.IsSymm ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨h1.add h3, by rw [trace_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨isSymm_zero, trace_zero _ _⟩
  smul_mem' := by
    rintro c A ⟨h1, h2⟩
    exact ⟨h1.smul c, by rw [trace_smul, h2, smul_zero]⟩

lemma finrank_S0 : Module.finrank ℝ S0 ≤ 5 := by
  let g : S0 →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun A => ![A.1 0 0, A.1 0 1, A.1 0 2, A.1 1 1, A.1 1 2]
      map_add' := by
        intro A B
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro c A
        funext i
        fin_cases i <;> rfl }
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨A, hs, ht⟩ h
    have h0 : A 0 0 = 0 := congrFun h 0
    have h1 : A 0 1 = 0 := congrFun h 1
    have h2 : A 0 2 = 0 := congrFun h 2
    have h3 : A 1 1 = 0 := congrFun h 3
    have h4 : A 1 2 = 0 := congrFun h 4
    have h1' : A 1 0 = 0 := by rw [hs.apply, h1]
    have h2' : A 2 0 = 0 := by rw [hs.apply, h2]
    have h4' : A 2 1 = 0 := by rw [hs.apply, h4]
    have h5 : A 2 2 = 0 := by
      rw [trace_fin_three] at ht
      linarith
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  simpa using LinearMap.finrank_le_finrank_of_injective hg

lemma dbl_mem (x : Fin 3 → ℝ) : dbl x ∈ S0 := by
  constructor
  · rw [IsSymm, dbl, transpose_sub, transpose_smul, transpose_one, transpose_vecMulVec]
  · rw [dbl, trace_sub, trace_smul, trace_one, trace_vecMulVec]
    simp

/-- A linear functional on matrices is a traceless quadratic form on the matrices `dbl x`. -/
lemma functional_form (g : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm ∧ Q.trace = 0 ∧
      ∀ x, g (dbl x) = x ⬝ᵥ Q *ᵥ x := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := fun i j => g (single i j 1)
  have hg : ∀ M, g M = ∑ i, ∑ j, M i j * G i j := by
    intro M
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one (M i j), ← smul_eq_mul, ← smul_single, map_smul]
    simp [G]
  refine ⟨(1 / 2 : ℝ) • (G + Gᵀ) - (g 1 / 3) • 1, ?_, ?_, fun x => ?_⟩
  · rw [IsSymm, transpose_sub, transpose_smul, transpose_smul, transpose_add, transpose_transpose,
      transpose_one, add_comm]
  · have h1 := hg 1
    simp only [Fin.sum_univ_three, one_apply] at h1
    simp only [trace_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, one_apply,
      smul_eq_mul]
    simp at h1 ⊢
    linarith
  · rw [dbl, map_sub, map_smul, hg (vecMulVec x x), sub_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec]
    simp only [Fin.sum_univ_three, vecMulVec_apply, dotProduct, mulVec, Matrix.add_apply,
      transpose_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma upper (L : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) (hL : IsGenericSpace L) :
    Module.finrank ℝ L ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have hle : L ≤ S0 := fun A hA => hL.1 A hA
  let L' : Submodule ℝ S0 := L.comap S0.subtype
  have hL' : Module.finrank ℝ L' = Module.finrank ℝ L :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquot := L'.finrank_quotient_add_finrank
  have h5 := finrank_S0
  have hk : Module.finrank ℝ (S0 ⧸ L') ≤ 2 := by omega
  let b := Module.finBasis ℝ (S0 ⧸ L')
  have hfun : ∀ i : ℕ, ∃ g : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ,
      ∀ (A : S0) (hi : i < Module.finrank ℝ (S0 ⧸ L')), g A.1 = b.repr (L'.mkQ A) ⟨i, hi⟩ := by
    intro i
    by_cases hi : i < Module.finrank ℝ (S0 ⧸ L')
    · obtain ⟨g, hg⟩ := LinearMap.exists_extend ((b.coord ⟨i, hi⟩) ∘ₗ L'.mkQ)
      exact ⟨g, fun A _ => LinearMap.congr_fun hg A⟩
    · exact ⟨0, fun A h => absurd h hi⟩
  obtain ⟨g0, hg0⟩ := hfun 0
  obtain ⟨g1, hg1⟩ := hfun 1
  obtain ⟨Q0, s0, t0, q0⟩ := functional_form g0
  obtain ⟨Q1, _, t1, q1⟩ := functional_form g1
  obtain ⟨x, hx, z0, z1⟩ := common_isotropic Q0 Q1 s0 t0 t1
  have hmem : (⟨dbl x, dbl_mem x⟩ : S0) ∈ L' := by
    rw [← Submodule.Quotient.mk_eq_zero, ← b.repr.map_eq_zero_iff]
    ext ⟨i, hi⟩
    have hi2 : i < 2 := lt_of_lt_of_le hi hk
    interval_cases i
    · have := hg0 ⟨dbl x, dbl_mem x⟩ hi
      rw [q0, z0] at this
      exact this.symm
    · have := hg1 ⟨dbl x, dbl_mem x⟩ hi
      rw [q1, z1] at this
      exact this.symm
  exact dbl_not_distinct x (hL.2 _ hmem (dbl_ne_zero hx))

/-! ### The plane spanned by a diagonal and a tridiagonal matrix -/

/-- Diagonal part: distinct entries with sum zero. -/
noncomputable def dd (n : ℕ) (i : Fin n) : ℝ := (i : ℝ) - ((n : ℝ) - 1) / 2

/-- Tridiagonal part. -/
def tri (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

lemma dd_inj (n : ℕ) : Function.Injective (dd n) := by
  intro i j h
  unfold dd at h
  have : (i : ℝ) = j := by linarith
  exact Fin.ext (by exact_mod_cast this)

lemma dd_sum (n : ℕ) : ∑ i, dd n i = 0 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = n * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  unfold dd
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n, h]
  simp
  ring

lemma first_zero {n : ℕ} (a b μ : ℝ) (hb : b ≠ 0) (x : Fin n → ℝ)
    (hx : (a • diagonal (dd n) + b • tri n) *ᵥ x = μ • x) (h0 : ∀ i : Fin n, (i : ℕ) = 0 → x i = 0) :
    x = 0 := by
  have hall : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m → x i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact h0 i (hi.trans hm)
      · let k : Fin n := ⟨m - 1, by have := i.2; omega⟩
        have hk : x k = 0 := ih (m - 1) (by omega) k rfl
        have h1 := congrFun hx k
        rw [add_mulVec, smul_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, mulVec_diagonal, hk, mul_zero, smul_zero, smul_zero, zero_add] at h1
        have h2 : (tri n *ᵥ x) k = x i := by
          rw [mulVec, dotProduct, Finset.sum_eq_single i]
          · simp only [tri, k]
            rw [if_pos (Or.inl (by omega)), one_mul]
          · intro j _ hj
            by_cases hjm : (j : ℕ) < m
            · rw [ih j hjm j rfl, mul_zero]
            · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
              simp only [tri, k]
              rw [if_neg (by omega), zero_mul]
          · simp
        rw [h2, smul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hb
  exact funext fun i => hall i i rfl

lemma distinct_of_ne {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (hb : b ≠ 0)
    (hH : (a • diagonal (dd n) + b • tri n).IsHermitian) :
    HasDistinctEigenvalues (a • diagonal (dd n) + b • tri n) := by
  refine ⟨hH.eigenvalues, ?_, fun i => ⟨⇑(hH.eigenvectorBasis i), ?_, hH.mulVec_eigenvectorBasis i⟩⟩
  · intro i j hij
    by_contra hne
    let z : Fin n := ⟨0, by omega⟩
    let u : Fin n → ℝ := ⇑(hH.eigenvectorBasis i)
    let w : Fin n → ℝ := ⇑(hH.eigenvectorBasis j)
    have hu := hH.mulVec_eigenvectorBasis i
    have hw := hH.mulVec_eigenvectorBasis j
    rw [← hij] at hw
    have hz : w z • u - u z • w = 0 := by
      refine first_zero a b (hH.eigenvalues i) hb _ ?_ ?_
      · rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hw, smul_sub, smul_comm, smul_comm (u z)]
      · intro k hk
        have : k = z := Fin.ext hk
        subst this
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hli := hH.eigenvectorBasis.orthonormal.linearIndependent
    have hpair : LinearIndependent ℝ ![hH.eigenvectorBasis i, hH.eigenvectorBasis j] := by
      have := hli.comp ![i, j] (by
        intro s t hst
        fin_cases s <;> fin_cases t <;> simp_all)
      have e : ![hH.eigenvectorBasis i, hH.eigenvectorBasis j] = ⇑hH.eigenvectorBasis ∘ ![i, j] := by
        funext s
        fin_cases s <;> rfl
      rw [e]
      exact this
    rw [LinearIndependent.pair_iff] at hpair
    have h2 := hpair (w z) (-(u z)) (by
      ext k
      have := congrFun hz k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      change w z * u k + -(u z) * w k = 0
      linarith)
    have hu0 : u = 0 := by
      refine first_zero a b (hH.eigenvalues i) hb u hu ?_
      intro k hk
      have : k = z := Fin.ext hk
      subst this
      linarith [h2.2]
    apply hH.eigenvectorBasis.orthonormal.ne_zero i
    ext k
    exact congrFun hu0 k
  · intro h
    apply hH.eigenvectorBasis.orthonormal.ne_zero i
    ext k
    exact congrFun h k

lemma tri_symm (n : ℕ) : (tri n).IsSymm := by
  ext i j
  simp only [transpose_apply, tri, or_comm]

lemma lower (n : ℕ) (hn : 2 ≤ n) : ∃ L : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
    IsGenericSpace L ∧ Module.finrank ℝ L = 2 := by
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal (dd n)
  have hsym : ∀ a b : ℝ, (a • D + b • tri n).IsSymm := fun a b =>
    ((isSymm_diagonal _).smul a).add ((tri_symm n).smul b)
  refine ⟨Submodule.span ℝ {D, tri n}, ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hA
    refine ⟨hsym a b, ?_⟩
    have h1 : D.trace = 0 := by rw [trace_diagonal, dd_sum]
    have h2 : (tri n).trace = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [tri]
    rw [trace_add, trace_smul, trace_smul, h1, h2, smul_zero, smul_zero, add_zero]
  · intro A hA hne
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hA
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by
        rintro rfl
        exact hne (by simp)
      refine ⟨fun i => a * dd n i, fun i j h => dd_inj n (mul_left_cancel₀ ha h), fun i =>
        ⟨Pi.single i 1, by simp, ?_⟩⟩
      rw [zero_smul, add_zero, smul_mulVec]
      funext j
      simp only [D, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; ring
      · simp [hj]
    · refine distinct_of_ne hn a b hb ?_
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hsym a b
  · have hli : LinearIndependent ℝ ![D, tri n] := by
      rw [LinearIndependent.pair_iff]
      intro a b h
      let z : Fin n := ⟨0, by omega⟩
      let o : Fin n := ⟨1, by omega⟩
      have hzo : z ≠ o := fun h => by simpa [z, o] using congrArg Fin.val h
      have e1 := congrFun (congrFun h z) o
      have e2 := congrFun (congrFun h z) z
      have e3 := congrFun (congrFun h o) o
      simp [D, tri, z, o] at e1 e2 e3
      have hb : b = 0 := by simpa [hzo] using e1
      refine ⟨?_, hb⟩
      by_contra ha
      have h1 : dd n z = dd n o := by
        rw [e2.resolve_left ha, e3.resolve_left ha]
      exact hzo (dd_inj n h1)
    have := finrank_span_eq_card hli
    have hr : Set.range ![D, tri n] = {D, tri n} := by
      ext A
      simp [or_comm]
    rw [hr] at this
    simpa using this

end Mo370883c2

open Mo370883c2 in
theorem OMA.solution : type_of% @OMA.S_mo_370883_c2.main := by
  refine ⟨lower, lower 3 (by norm_num), ?_⟩
  rintro d ⟨L, hL, rfl⟩
  exact upper L hL

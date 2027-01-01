import OMAStatements.S_mo_230636_c2
import Mathlib

namespace MO230636C2
open OMA.S_mo_230636_c2 Matrix ContinuousMap
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {p q : ℕ}

abbrev N (p q : ℕ) := Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ

theorem JJ : formPQ p q * formPQ p q = 1 := by
  simp [formPQ, fromBlocks_multiply]

theorem J_inv : (formPQ p q)⁻¹ = formPQ p q := inv_eq_right_inv JJ

theorem J_unit : IsUnit (formPQ p q) := IsUnit.of_mul_eq_one _ JJ

/-- The logarithm of `AᵀA`. -/
noncomputable def lg (A : N p q) : N p q := CFC.log (Aᵀ * A)

theorem lg_sa (A : N p q) : IsSelfAdjoint (lg A) := IsSelfAdjoint.log

theorem lg_symm (A : N p q) : (lg A)ᵀ = lg A := by
  have := lg_sa A
  rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

theorem gram_sa (A : N p q) : IsSelfAdjoint (Aᵀ * A) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; simp

theorem exp_lg (A : N p q) (hA : IsUnit A) : NormedSpace.exp (lg A) = Aᵀ * A := by
  have : (Aᵀ * A).PosDef := by
    have := Matrix.PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit hA)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  exact CFC.exp_log _ this.isStrictlyPositive

/-- `A J Aᵀ = J`. -/
theorem form' (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) : A * formPQ p q * Aᵀ = formPQ p q := by
  have h1 : (formPQ p q * Aᵀ * formPQ p q) * A = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc Aᵀ, h, JJ]
  have h2 := mul_eq_one_comm.1 h1
  calc A * formPQ p q * Aᵀ = (A * (formPQ p q * Aᵀ * formPQ p q)) * formPQ p q := by
        simp only [mul_assoc, JJ, mul_one]
    _ = formPQ p q := by rw [h2, one_mul]

theorem unit_of (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) : IsUnit A := by
  refine IsUnit.of_mul_eq_one (formPQ p q * Aᵀ * formPQ p q) (mul_eq_one_comm.1 ?_)
  rw [mul_assoc, mul_assoc, ← mul_assoc Aᵀ, h, JJ]

theorem J_lg (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) : formPQ p q * lg A * formPQ p q = -lg A := by
  have hu := unit_of A h
  have e1 : NormedSpace.exp (-(formPQ p q * lg A * formPQ p q)) = Aᵀ * A := by
    have : -(formPQ p q * lg A * formPQ p q) = formPQ p q * (-lg A) * (formPQ p q)⁻¹ := by rw [J_inv]; simp
    rw [this, Matrix.exp_conj _ _ J_unit, Matrix.exp_neg, exp_lg A hu, J_inv]
    have : (Aᵀ * A)⁻¹ = formPQ p q * (Aᵀ * A) * formPQ p q := by
      apply inv_eq_right_inv
      calc Aᵀ * A * (formPQ p q * (Aᵀ * A) * formPQ p q) = Aᵀ * (A * formPQ p q * Aᵀ) * A * formPQ p q := by
            simp only [mul_assoc]
        _ = 1 := by rw [form' A h, h, JJ]
    rw [this]
    calc formPQ p q * (formPQ p q * (Aᵀ * A) * formPQ p q) * formPQ p q = (formPQ p q * formPQ p q) * (Aᵀ * A) * (formPQ p q * formPQ p q) := by
          simp only [mul_assoc]
      _ = _ := by rw [JJ, one_mul, mul_one]
  have sa : IsSelfAdjoint (-(formPQ p q * lg A * formPQ p q)) := by
    have hJ : (formPQ p q)ᵀ = formPQ p q := by simp [formPQ, fromBlocks_transpose]
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_neg, transpose_mul, hJ, lg_symm, mul_assoc]
  have e2 : lg A = -(formPQ p q * lg A * formPQ p q) := by
    conv_lhs => rw [lg, ← e1]
    exact CFC.log_exp _ sa
  rw [eq_neg_iff_add_eq_zero]
  nth_rewrite 2 [e2]
  simp

/-- `exp(-(t/2) log(AᵀA))`. -/
noncomputable def E (t : ℝ) (A : N p q) : N p q := NormedSpace.exp ((-(t / 2)) • lg A)

theorem E_symm (t : ℝ) (A : N p q) : (E t A)ᵀ = E t A := by
  rw [E, ← Matrix.exp_transpose, transpose_smul, lg_symm]

theorem E_add (s t : ℝ) (A : N p q) : E (s + t) A = E s A * E t A := by
  rw [E, E, E, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul]
  congr 2; ring

theorem E_zero (A : N p q) : E 0 A = 1 := by simp [E]

theorem E_J (t : ℝ) (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) : E t A * formPQ p q * E t A = formPQ p q := by
  have h1 : formPQ p q * E t A * formPQ p q = E (-t) A := by
    have : (-(-t / 2)) • lg A = formPQ p q * ((-(t / 2)) • lg A) * (formPQ p q)⁻¹ := by
      rw [J_inv, mul_smul_comm, smul_mul_assoc, J_lg A h, smul_neg, ← neg_smul]
      congr 1; ring
    rw [E, E, this, Matrix.exp_conj _ _ J_unit, J_inv]
  calc E t A * formPQ p q * E t A = E t A * (formPQ p q * E t A * formPQ p q) * formPQ p q := by
        simp only [mul_assoc, JJ, mul_one]
    _ = formPQ p q := by rw [h1, ← E_add, add_neg_cancel, E_zero, one_mul]

/-- The deformation. -/
noncomputable def H (t : ℝ) (A : N p q) : N p q := A * E t A

theorem H_form (t : ℝ) (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) : (H t A)ᵀ * formPQ p q * H t A = formPQ p q := by
  calc (H t A)ᵀ * formPQ p q * H t A = E t A * (Aᵀ * formPQ p q * A) * E t A := by
        rw [H, transpose_mul, E_symm]; simp only [mul_assoc]
    _ = formPQ p q := by rw [h, E_J t A h]

theorem H_det (t : ℝ) (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) (hd : A.det = 1) : (H t A).det = 1 := by
  have h1 := congrArg Matrix.det (H_form t A h)
  rw [det_mul, det_mul, det_transpose] at h1
  have hJ : (formPQ p q).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (JJ (p := p) (q := q))
    rw [det_mul, h0] at this; simp at this
  have h2 : (H t A).det * (H t A).det = 1 := by
    apply mul_right_cancel₀ hJ; linear_combination h1
  have h3 : 0 ≤ (H t A).det := by
    rw [H, det_mul, hd, one_mul, show t = t / 2 + t / 2 by ring, E_add, det_mul]
    exact mul_self_nonneg _
  nlinarith

theorem block_det (B : N p q) (h : Bᵀ * formPQ p q * B = formPQ p q) : B.toBlocks₁₁.det ≠ 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, B = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks B).symm⟩
  rw [toBlocks_fromBlocks₁₁]
  rw [formPQ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  have h1 := h.1
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, zero_add, Matrix.neg_mul] at h1
  have h2 : aᵀ * a = 1 + cᵀ * c := by rw [← h1]; abel
  have h3 : (1 + cᵀ * c).PosDef := by
    refine Matrix.PosDef.one.add_posSemidef ?_
    have := posSemidef_conjTranspose_mul_self c
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h4 := h3.det_pos
  rw [← h2, det_mul, det_transpose] at h4
  intro h0
  rw [h0] at h4; simp at h4

theorem lg_cont : Continuous fun A : SOplus p q => lg A.1 := by
  have := CFC.continuousOn_log (A := N p q)
  refine this.comp_continuous (f := fun A : SOplus p q => A.1ᵀ * A.1) ?_ fun A => ⟨gram_sa A.1, ?_⟩
  · exact (continuous_subtype_val.matrix_transpose).matrix_mul continuous_subtype_val
  · have hu := unit_of A.1 A.2.2.1
    exact ((isUnit_transpose _).2 hu).mul hu

theorem H_cont : Continuous fun x : ℝ × SOplus p q => H x.1 x.2.1 := by
  have h1 : Continuous fun x : ℝ × SOplus p q => (-(x.1 / 2)) • lg x.2.1 :=
    (by fun_prop : Continuous fun x : ℝ × SOplus p q => -(x.1 / 2)).smul (lg_cont.comp continuous_snd)
  have h2 : Continuous fun x : ℝ × SOplus p q => E x.1 x.2.1 :=
    letI := NormedAlgebra.restrictScalars ℚ ℝ (N p q)
    (NormedSpace.exp_continuous (𝔸 := N p q)).comp h1
  exact (continuous_subtype_val.comp continuous_snd).mul h2

theorem H_mem (t : ℝ) (A : SOplus p q) : H t A.1 ∈ SOplus p q := by
  refine ⟨H_det t _ A.2.2.1 A.2.1, H_form t _ A.2.2.1, ?_⟩
  let f : ℝ → ℝ := fun s => (H s A.1).toBlocks₁₁.det
  have hf : Continuous f := by
    have : Continuous fun s => H s A.1 := H_cont.comp (by fun_prop : Continuous fun s : ℝ => (s, A))
    exact Continuous.matrix_det (this.matrix_submatrix Sum.inl Sum.inl)
  have h0 : 0 < f 0 := by
    have := A.2.2.2
    simpa [f, H, E_zero] using this
  by_contra hn
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨t, not_lt.1 hn⟩ ⟨0, h0.le⟩
  exact block_det _ (H_form s _ A.2.2.1) hs

/-- The end of the deformation is orthogonal. -/
theorem H_one_orth (A : N p q) (h : Aᵀ * formPQ p q * A = formPQ p q) : (H 1 A)ᵀ * H 1 A = 1 := by
  have h2 : Aᵀ * A = E (-2) A := by
    rw [← exp_lg A (unit_of A h), E]; norm_num
  calc (H 1 A)ᵀ * H 1 A = E 1 A * (Aᵀ * A) * E 1 A := by
        rw [H, transpose_mul, E_symm]; simp only [mul_assoc]
    _ = 1 := by rw [h2, ← E_add, ← E_add]; norm_num [E_zero]

theorem blocks (B : N p q) (ho : Bᵀ * B = 1) (hB : B ∈ SOplus p q) :
    B = fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂ ∧ B.toBlocks₁₁ ∈ specialOrthogonalGroup (Fin p) ℝ ∧
      B.toBlocks₂₂ ∈ specialOrthogonalGroup (Fin q) ℝ := by
  obtain ⟨hd, hf, hp⟩ := hB
  have hc : formPQ p q * B = B * formPQ p q := by
    have h1 : B * Bᵀ = 1 := mul_eq_one_comm.1 ho
    calc formPQ p q * B = (B * Bᵀ) * formPQ p q * B := by rw [h1, one_mul]
      _ = B * (Bᵀ * formPQ p q * B) := by simp only [mul_assoc]
      _ = _ := by rw [hf]
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, B = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks B).symm⟩
  rw [formPQ, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hc
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, zero_add] at hc
  have hb : b = 0 := by
    ext i j
    have := congrFun (congrFun hc.2.1 i) j
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]; linarith
  have hc' : c = 0 := by
    ext i j
    have := congrFun (congrFun hc.2.2.1 i) j
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]; linarith
  subst hb hc'
  rw [toBlocks_fromBlocks₁₁] at hp
  rw [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at ho
  simp only [Matrix.transpose_zero, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add] at ho
  have ha1 : a.det = 1 := by
    have := congrArg Matrix.det ho.1
    rw [det_mul, det_transpose, det_one] at this
    nlinarith
  have hd1 : d.det = 1 := by rwa [det_fromBlocks_zero₂₁, ha1, one_mul] at hd
  exact ⟨rfl, mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ho.1, ha1⟩,
    mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ho.2.2.2, hd1⟩⟩

/-- The block inclusion. -/
def incl : C(specialOrthogonalGroup (Fin p) ℝ × specialOrthogonalGroup (Fin q) ℝ, SOplus p q) where
  toFun g := ⟨fromBlocks g.1.1 0 0 g.2.1, by
    have h1 := mem_specialOrthogonalGroup_iff.1 g.1.2
    have h2 := mem_specialOrthogonalGroup_iff.1 g.2.2
    have h3 := (mem_orthogonalGroup_iff' _ _).1 h1.1
    have h4 := (mem_orthogonalGroup_iff' _ _).1 h2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [det_fromBlocks_zero₂₁, h1.2, h2.2, one_mul]
    · rw [formPQ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h3, h4]
    · rw [toBlocks_fromBlocks₁₁, h1.2]; exact one_pos⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.matrix_fromBlocks (by fun_prop) continuous_const continuous_const (by fun_prop)

/-- The retraction. -/
noncomputable def retr : C(SOplus p q, specialOrthogonalGroup (Fin p) ℝ × specialOrthogonalGroup (Fin q) ℝ) where
  toFun A := (⟨(H 1 A.1).toBlocks₁₁, (blocks _ (H_one_orth _ A.2.2.1) (H_mem 1 A)).2.1⟩,
    ⟨(H 1 A.1).toBlocks₂₂, (blocks _ (H_one_orth _ A.2.2.1) (H_mem 1 A)).2.2⟩)
  continuous_toFun := by
    have : Continuous fun A : SOplus p q => H 1 A.1 :=
      H_cont.comp (by fun_prop : Continuous fun A : SOplus p q => ((1 : ℝ), A))
    exact (Continuous.subtype_mk (this.matrix_submatrix Sum.inl Sum.inl) _).prodMk
      (Continuous.subtype_mk (this.matrix_submatrix Sum.inr Sum.inr) _)

theorem incl_retr (A : SOplus p q) : (incl (retr A)).1 = H 1 A.1 :=
  (blocks _ (H_one_orth _ A.2.2.1) (H_mem 1 A)).1.symm

theorem retr_incl (g : specialOrthogonalGroup (Fin p) ℝ × specialOrthogonalGroup (Fin q) ℝ) :
    retr (incl g) = g := by
  have h3 := (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 g.1.2).1
  have h4 := (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 g.2.2).1
  have h1 : (incl g).1ᵀ * (incl g).1 = 1 := by
    show (fromBlocks g.1.1 0 0 g.2.1)ᵀ * fromBlocks g.1.1 0 0 g.2.1 = 1
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [h3, h4]
  have h2 : H 1 (incl g).1 = fromBlocks g.1.1 0 0 g.2.1 := by
    rw [H, E, lg, h1, CFC.log_one, smul_zero, NormedSpace.exp_zero, mul_one]; rfl
  apply Prod.ext <;> apply Subtype.ext
  · show (H 1 (incl g).1).toBlocks₁₁ = _
    rw [h2, toBlocks_fromBlocks₁₁]
  · show (H 1 (incl g).1).toBlocks₂₂ = _
    rw [h2, toBlocks_fromBlocks₂₂]

theorem homot : (ContinuousMap.id (SOplus p q)).Homotopic (incl.comp retr) :=
  ⟨{ toFun := fun x => ⟨H x.1.1 x.2.1, H_mem _ _⟩
     continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact H_cont.comp (by fun_prop : Continuous fun x : unitInterval × SOplus p q => ((x.1 : ℝ), x.2))
     map_zero_left := fun A => Subtype.ext (by simp [H, E_zero])
     map_one_left := fun A => Subtype.ext (by simpa using (incl_retr A).symm) }⟩

end MO230636C2

open MO230636C2 in
theorem OMA.solution : type_of% @OMA.S_mo_230636_c2.main := by
  intro p q
  refine ⟨⟨incl, retr, ?_, homot.symm⟩, fun a b => rfl⟩
  have : (retr (p := p) (q := q)).comp incl = ContinuousMap.id _ := ContinuousMap.ext retr_incl
  rw [this]

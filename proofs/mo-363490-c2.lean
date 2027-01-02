import OMAStatements.S_mo_363490_c2
import Mathlib

namespace W4_mo_363490

open OMA.S_mo_363490_c2

variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

theorem idx (hK : Module.finrank ℚ K = 2) : K.fixingSubgroup.index = 2 := by
  have h0 : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert (AlgebraicClosure.instIsAlgClosure ℚ)
    · rfl
    · exact Subsingleton.elim (α := @Algebra ℚ (AlgebraicClosure ℚ) _ _) _ _
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ _
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hK]

theorem ext0_mul (ρ : Rep2 l K) {g h : GalQ} (hg : g ∈ K.fixingSubgroup) :
    ext0 ρ (g * h) = ext0 ρ g * ext0 ρ h := by
  by_cases hh : h ∈ K.fixingSubgroup
  · rw [ext0, ext0, ext0, dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh), ← map_mul]; rfl
  · have : g * h ∉ K.fixingSubgroup := fun h1 => hh ((Subgroup.mul_mem_cancel_left _ hg).mp h1)
    rw [ext0, ext0, ext0, dif_neg hh, dif_neg this, mul_zero]

theorem ext0_not (ρ : Rep2 l K) {g : GalQ} (hg : g ∉ K.fixingSubgroup) : ext0 ρ g = 0 := dif_neg hg

theorem ind_mul (hK : Module.finrank ℚ K = 2) (ρ : Rep2 l K) (s : GalQ)
    (hs : s ∉ K.fixingSubgroup) (g h : GalQ) : ind ρ s (g * h) = ind ρ s g * ind ρ s h := by
  have hi := idx hK
  have key : ∀ x y : GalQ, ext0 ρ (x * g * h * y) =
      ext0 ρ (x * g) * ext0 ρ (h * y) + ext0 ρ (x * g * s) * ext0 ρ (s⁻¹ * h * y) := by
    intro x y
    by_cases hx : x * g ∈ K.fixingSubgroup
    · have : x * g * s ∉ K.fixingSubgroup := by
        rw [Subgroup.mul_mem_iff_of_index_two hi]; tauto
      rw [ext0_not ρ this, zero_mul, add_zero, ← ext0_mul ρ hx, mul_assoc (x * g) h y]
    · have : x * g * s ∈ K.fixingSubgroup := by
        rw [Subgroup.mul_mem_iff_of_index_two hi]; tauto
      rw [ext0_not ρ hx, zero_mul, zero_add, ← ext0_mul ρ this]
      congr 1; group
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have := congrFun (congrFun (key (![1, s] i)⁻¹ (![1, s] j)) a) b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at this
  simp only [ind]
  simpa [mul_assoc] using this

theorem ind_one (ρ : Rep2 l K) (s : GalQ) (hs : s ∉ K.fixingSubgroup) : ind ρ s 1 = 1 := by
  have h1 : ext0 ρ 1 = 1 := by rw [ext0, dif_pos (one_mem _)]; exact map_one ρ
  have h2 : s⁻¹ ∉ K.fixingSubgroup := fun h => hs (by simpa using inv_mem h)
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;>
    simp [ind, h1, ext0_not ρ hs, ext0_not ρ h2, Matrix.one_apply]

/-- trace on alternating matrices -/
theorem trace_alt (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ_[l]) (L : H2 l →ₗ[ℚ_[l]] H2 l)
    (hL : ∀ ω, (L ω).1 = A.transpose * ω.1 * A) :
    2 * LinearMap.trace ℚ_[l] (H2 l) L = A.trace ^ 2 - (A * A).trace := by
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ_[l] →ₗ[ℚ_[l]] H2 l :=
    { toFun := fun M => ⟨M - M.transpose, by
        change Matrix.transpose _ = _
        rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]⟩
      map_add' := by intro a b; ext1; simp [Matrix.transpose_add]; abel
      map_smul' := by intro c a; ext1; simp [smul_sub] }
  have h1 : P ∘ₗ (H2 l).subtype = (2 : ℚ_[l]) • LinearMap.id := by
    ext1 ω
    ext1
    have h : ω.1.transpose = -ω.1 := ω.2
    change ω.1 - ω.1.transpose = (2 : ℚ_[l]) • ω.1
    rw [h, two_smul, sub_neg_eq_add]
  have h2 := LinearMap.trace_comp_comm' (R := ℚ_[l]) (L ∘ₗ P) (H2 l).subtype
  rw [LinearMap.comp_assoc, h1] at h2
  have h3 : L ∘ₗ ((2 : ℚ_[l]) • LinearMap.id) = (2 : ℚ_[l]) • L := by ext1 x; simp
  rw [h3, map_smul, smul_eq_mul] at h2
  rw [← h2, LinearMap.trace_eq_matrix_trace ℚ_[l] (Matrix.stdBasis ℚ_[l] (Fin 2 × Fin 2) (Fin 2 × Fin 2)),
    Matrix.trace]
  have h4 : ∀ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (LinearMap.toMatrix (Matrix.stdBasis ℚ_[l] (Fin 2 × Fin 2) (Fin 2 × Fin 2))
        (Matrix.stdBasis ℚ_[l] (Fin 2 × Fin 2) (Fin 2 × Fin 2))
        ((H2 l).subtype ∘ₗ L ∘ₗ P)).diag p = A p.1 p.1 * A p.2 p.2 - A p.2 p.1 * A p.1 p.2 := by
    rintro ⟨i, j⟩
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
    change ((L (P (Matrix.single i j 1))).1) i j = _
    rw [hL]
    change (A.transpose * (Matrix.single i j (1 : ℚ_[l]) - (Matrix.single i j (1 : ℚ_[l])).transpose) * A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ_[l]) i j = _
    rw [Matrix.transpose_single, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and]
  rw [Finset.sum_congr rfl fun p _ => h4 p, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, sq, Matrix.trace, Finset.sum_mul_sum]; rfl
  · rw [Fintype.sum_prod_type, Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.mul_apply]

theorem ind_trace (ρ : Rep2 l K) (s g : GalQ) :
    (ind ρ s g).trace = (ext0 ρ g).trace + (ext0 ρ (s⁻¹ * g * s)).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, ind, Fin.sum_univ_two]

theorem tr_act (hK : Module.finrank ℚ K = 2) (ρ : Rep2 l K) (s : GalQ)
    (hs : s ∉ K.fixingSubgroup) (g : GalQ) :
    2 * LinearMap.trace ℚ_[l] (H2 l) (actH2 ρ s g) =
      ((ext0 ρ g⁻¹).trace + (ext0 ρ (s⁻¹ * g⁻¹ * s)).trace) ^ 2 -
        ((ext0 ρ (g⁻¹ * g⁻¹)).trace + (ext0 ρ (s⁻¹ * (g⁻¹ * g⁻¹) * s)).trace) := by
  rw [trace_alt (ind ρ s g⁻¹) _ (fun _ => rfl), ← ind_mul hK ρ s hs, ind_trace, ind_trace]

theorem conj_mem (hK : Module.finrank ℚ K = 2) (s g : GalQ) (hg : g ∈ K.fixingSubgroup) :
    s⁻¹ * g * s ∈ K.fixingSubgroup := by
  have hi := idx hK
  rw [Subgroup.mul_mem_iff_of_index_two hi, Subgroup.mul_mem_iff_of_index_two hi, inv_mem_iff]
  tauto

theorem p2 (hK : Module.finrank ℚ K = 2) (ρ : Rep2 l K) (s : GalQ)
    (hs : s ∉ K.fixingSubgroup) (g : GalQ) (h : g⁻¹ ∈ K.fixingSubgroup)
    (h' : s⁻¹ * g⁻¹ * s ∈ K.fixingSubgroup) :
    LinearMap.trace ℚ_[l] (H2 l) (actH2 ρ s g) =
      (ρ ⟨g⁻¹, h⟩).det + (ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩).det +
        (ρ ⟨g⁻¹, h⟩).trace * (ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩).trace := by
  have t := tr_act hK ρ s hs g
  have e : s⁻¹ * (g⁻¹ * g⁻¹) * s = (s⁻¹ * g⁻¹ * s) * (s⁻¹ * g⁻¹ * s) := by group
  rw [e, ext0_mul ρ h, ext0_mul ρ h'] at t
  have e1 : ext0 ρ g⁻¹ = ρ ⟨g⁻¹, h⟩ := dif_pos h
  have e2 : ext0 ρ (s⁻¹ * g⁻¹ * s) = ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩ := dif_pos h'
  rw [e1, e2] at t
  generalize ρ ⟨g⁻¹, h⟩ = M at *
  generalize ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩ = N at *
  apply mul_left_cancel₀ (two_ne_zero (α := ℚ_[l]))
  rw [t]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem p3 (hK : Module.finrank ℚ K = 2) (ρ : Rep2 l K) (s : GalQ)
    (hs : s ∉ K.fixingSubgroup) (g : GalQ) (hg : g ∉ K.fixingSubgroup) :
    ∃ h : g⁻¹ * g⁻¹ ∈ K.fixingSubgroup,
      LinearMap.trace ℚ_[l] (H2 l) (actH2 ρ s g) = -(ρ ⟨g⁻¹ * g⁻¹, h⟩).trace := by
  have hi := idx hK
  have hg' : g⁻¹ ∉ K.fixingSubgroup := by rwa [inv_mem_iff]
  have h : g⁻¹ * g⁻¹ ∈ K.fixingSubgroup := Subgroup.mul_self_mem_of_index_two hi _
  refine ⟨h, ?_⟩
  have t := tr_act hK ρ s hs g
  have n2 : s⁻¹ * g⁻¹ * s ∉ K.fixingSubgroup := by
    rw [Subgroup.mul_mem_iff_of_index_two hi, Subgroup.mul_mem_iff_of_index_two hi, inv_mem_iff]
    tauto
  have hu : s⁻¹ * g⁻¹ ∈ K.fixingSubgroup := by
    rw [Subgroup.mul_mem_iff_of_index_two hi, inv_mem_iff]; tauto
  have hv : g * s ∈ K.fixingSubgroup := by
    rw [Subgroup.mul_mem_iff_of_index_two hi]; tauto
  have e : s⁻¹ * (g⁻¹ * g⁻¹) * s = (s⁻¹ * g⁻¹) * ((g⁻¹ * g⁻¹) * (g * s)) := by group
  have e3 : (ext0 ρ (s⁻¹ * (g⁻¹ * g⁻¹) * s)).trace = (ext0 ρ (g⁻¹ * g⁻¹)).trace := by
    rw [e, ext0_mul ρ hu, ext0_mul ρ h, Matrix.trace_mul_comm, Matrix.mul_assoc,
      ← ext0_mul ρ hv, show g * s * (s⁻¹ * g⁻¹) = 1 by group]
    rw [show ext0 ρ 1 = 1 by rw [ext0, dif_pos (one_mem _)]; exact map_one ρ, mul_one]
  rw [ext0_not ρ hg', ext0_not ρ n2, e3, show ext0 ρ (g⁻¹ * g⁻¹) = ρ ⟨g⁻¹ * g⁻¹, h⟩ from dif_pos h] at t
  apply mul_left_cancel₀ (two_ne_zero (α := ℚ_[l]))
  rw [t, Matrix.trace_zero]
  ring

end W4_mo_363490

theorem OMA.solution : type_of% @OMA.S_mo_363490_c2.main := by
  intro l _ K hK ρ s hs
  refine ⟨⟨W4_mo_363490.ind_one ρ s hs, W4_mo_363490.ind_mul hK ρ s hs, ?_, ?_⟩,
    fun g h h' => W4_mo_363490.p2 hK ρ s hs g h h',
    fun g hg => W4_mo_363490.conj_mem hK s g⁻¹ (inv_mem hg),
    fun g hg => W4_mo_363490.p3 hK ρ s hs g hg, ?_⟩
  · ext1 ω
    ext1
    change (OMA.S_mo_363490_c2.ind ρ s 1⁻¹).transpose * ω.1 * OMA.S_mo_363490_c2.ind ρ s 1⁻¹ = ω.1
    rw [inv_one, W4_mo_363490.ind_one ρ s hs]
    simp
  · intro g h
    ext1 ω
    ext1
    change (OMA.S_mo_363490_c2.ind ρ s (g * h)⁻¹).transpose * ω.1 *
      OMA.S_mo_363490_c2.ind ρ s (g * h)⁻¹ = (OMA.S_mo_363490_c2.ind ρ s g⁻¹).transpose *
      ((OMA.S_mo_363490_c2.ind ρ s h⁻¹).transpose * ω.1 * OMA.S_mo_363490_c2.ind ρ s h⁻¹) *
      OMA.S_mo_363490_c2.ind ρ s g⁻¹
    rw [mul_inv_rev, W4_mo_363490.ind_mul hK ρ s hs, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · rintro ⟨C, hC, hI⟩ g h
    have h' := W4_mo_363490.conj_mem hK s g⁻¹ h
    rw [W4_mo_363490.p2 hK ρ s hs g h h']
    have := hI g⁻¹ h h'
    obtain ⟨u, rfl⟩ := hC
    have e : ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩ = u.1 * ρ ⟨g⁻¹, h⟩ * u⁻¹.1 := by
      have := congrArg (· * u⁻¹.1) this
      simpa only [mul_assoc, Units.mul_inv, mul_one] using this
    have e1 : (ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩).trace = (ρ ⟨g⁻¹, h⟩).trace := by
      rw [e, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
    have e2 : (ρ ⟨s⁻¹ * g⁻¹ * s, h'⟩).det = (ρ ⟨g⁻¹, h⟩).det := by
      rw [e, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
        Matrix.det_one, one_mul]
    rw [e1, e2]
    generalize ρ ⟨g⁻¹, h⟩ = M
    simp [Matrix.trace_fin_two, Matrix.trace_fin_three, Matrix.det_fin_two,
      OMA.S_mo_363490_c2.sym2]
    ring

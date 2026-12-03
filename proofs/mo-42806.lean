import OMAStatements.S_mo_42806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  classical
  intro n C
  set V := Submodule.span ℝ (C : Set (Fin n → ℝ)) with hV
  set d := Module.finrank ℝ V with hd
  let e : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  have memV : ∀ y ∈ C, y ∈ V := fun y hy => Submodule.subset_span (by simpa using hy)
  let vec : (Fin d → C) → Fin d → V := fun g i => ⟨(g i).1, memV _ (g i).2⟩
  -- existence of a family with nonzero determinant
  have hex : ∃ g : Fin d → C, e.det (vec g) ≠ 0 := by
    obtain ⟨b, hbt, hbspan, hbli⟩ := exists_linearIndependent ℝ
      (((↑) : V → (Fin n → ℝ)) ⁻¹' (C : Set (Fin n → ℝ)))
    rw [Submodule.span_span_coe_preimage] at hbspan
    let B : Module.Basis b ℝ V := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
    let eqv : b ≃ Fin d := B.indexEquiv e
    have hmem : ∀ i : Fin d, ((eqv.symm i : V) : Fin n → ℝ) ∈ C := fun i => by
      have := hbt (eqv.symm i).2
      simpa using this
    refine ⟨fun i => ⟨_, hmem i⟩, ?_⟩
    have hv : vec (fun i => ⟨_, hmem i⟩) = fun i => ((eqv.symm i : b) : V) := rfl
    rw [hv]
    have hu := (e.is_basis_iff_det (v := fun i => ((eqv.symm i : b) : V))).mp
      ⟨hbli.comp _ eqv.symm.injective, by
        rw [show (fun i => ((eqv.symm i : b) : V)) = (Subtype.val ∘ eqv.symm) from rfl,
          Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe, hbspan]⟩
    exact hu.ne_zero
  obtain ⟨g1, hg1⟩ := hex
  have : Nonempty (Fin d → C) := ⟨g1⟩
  obtain ⟨g, hg⟩ := Finite.exists_max (fun g => |e.det (vec g)|)
  have hdet : e.det (vec g) ≠ 0 := by
    intro h0
    have := hg g1
    rw [h0, abs_zero] at this
    exact hg1 (abs_nonpos_iff.mp this)
  obtain ⟨hli, hsp⟩ := (e.is_basis_iff_det).mpr (Ne.isUnit hdet)
  let B : Module.Basis (Fin d) ℝ V := Module.Basis.mk hli hsp.ge
  -- coefficients are bounded by one
  have hcoef : ∀ y (hy : y ∈ C) (i : Fin d), |B.coord i ⟨y, memV y hy⟩| ≤ 1 := by
    intro y hy i
    have h1 := congrArg (fun f => f ⟨y, memV y hy⟩)
      (e.det_smul_mk_coord_eq_det_update hli hsp.ge i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply] at h1
    have hup : Function.update (vec g) i ⟨y, memV y hy⟩ =
        vec (Function.update g i ⟨y, hy⟩) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [vec]
      · simp [vec, hj]
    rw [AlternatingMap.coe_multilinearMap, hup] at h1
    have h2 := hg (Function.update g i ⟨y, hy⟩)
    rw [← h1, abs_mul] at h2
    have hpos : 0 < |e.det (vec g)| := abs_pos.mpr hdet
    nlinarith
  refine ⟨Finset.univ.image (fun i => (g i).1), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact (g i).2
  · exact (Finset.card_image_le).trans (by simp)
  intro x x' α hα hI y hy
  have hrepr := B.sum_repr ⟨y, memV y hy⟩
  have hy' : y = ∑ i, B.coord i ⟨y, memV y hy⟩ • (g i).1 := by
    have := congrArg (fun v : V => (v : Fin n → ℝ)) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    refine this.symm.trans ?_
    simp [B, vec, Module.Basis.coord_apply]
  rw [← dotProduct_sub]
  have hz := congrArg (fun w => w ⬝ᵥ (x - x')) hy'
  rw [hz, sum_dotProduct]
  have hb : ∀ i, |(B.coord i ⟨y, memV y hy⟩ • (g i).1) ⬝ᵥ (x - x')| ≤ α := by
    intro i
    rw [smul_dotProduct, smul_eq_mul, abs_mul, dotProduct_sub]
    have h3 := hI (g i).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have h4 := hcoef y hy i
    have := abs_nonneg ((g i).1 ⬝ᵥ x - (g i).1 ⬝ᵥ x')
    nlinarith [abs_nonneg (B.coord i ⟨y, memV y hy⟩)]
  calc |∑ i, (B.coord i ⟨y, memV y hy⟩ • (g i).1) ⬝ᵥ (x - x')|
      ≤ ∑ i, |(B.coord i ⟨y, memV y hy⟩ • (g i).1) ⬝ᵥ (x - x')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, α := Finset.sum_le_sum fun i _ => hb i
    _ = (d : ℝ) * α := by simp

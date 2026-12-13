import OMAStatements.S_mo_486078
import Mathlib.Tactic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486078.main) := by
  have key : ∀ t : ℝ, Irrational t →
      ((t : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ))) ∉ OMA.S_mo_486078.torsionLocus := by
    rintro t ht ⟨n, hn, hn0⟩
    have h1 : n • (t : AddCircle (1:ℝ)) = 0 := by
      have := congrArg Prod.fst hn0
      simpa using this
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨m, hm⟩ := h1
    apply ht
    refine ⟨(m : ℚ) / n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    rw [hm]
    field_simp
  have rat_mem : ∀ q : ℚ, (((q : ℝ) : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ))) ∈
      OMA.S_mo_486078.torsionLocus := by
    intro q
    refine ⟨q.den, q.den_pos, ?_⟩
    ext
    · simp only [Prod.smul_fst, Prod.fst_zero]
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨q.num, ?_⟩
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul]
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      rw [Rat.cast_def]
      field_simp
    · simp
  have hcont : Continuous (fun t : ℝ => ((t : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ)))) :=
    (AddCircle.continuous_mk' (1:ℝ)).prodMk continuous_const
  have not_open : ¬ IsOpen OMA.S_mo_486078.torsionLocus := by
    intro hT
    have hU := hT.preimage hcont
    have h0 : (0:ℝ) ∈ (fun t : ℝ => ((t : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ)))) ⁻¹'
        OMA.S_mo_486078.torsionLocus := by
      simpa using rat_mem 0
    obtain ⟨t, htU, htirr⟩ := dense_irrational.inter_open_nonempty _ hU ⟨0, h0⟩
    exact key t htirr htU
  have not_closed : ¬ IsClosed OMA.S_mo_486078.torsionLocus := by
    intro hT
    have hS := hT.preimage hcont
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆
        (fun t : ℝ => ((t : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ)))) ⁻¹'
          OMA.S_mo_486078.torsionLocus := by
      rintro _ ⟨q, rfl⟩; exact rat_mem q
    have := hS.closure_subset_iff.mpr hsub
    rw [Rat.denseRange_cast.closure_range] at this
    exact key _ irrational_sqrt_two (this (Set.mem_univ _))
  rintro (h | h | h | h)
  · exact not_open h
  · exact not_closed h
  · exact not_closed h.isClosed
  · exact not_open (isClosed_compl_iff.mp h.isClosed)

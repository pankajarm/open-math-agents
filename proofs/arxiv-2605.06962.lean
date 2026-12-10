import OMAStatements.S_arxiv_2605_06962
import Mathlib

open Filter MeasureTheory Set
open scoped Topology

theorem OMA.arxiv260506962.half_ne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1 : (0 : ℝ) < m := by rw [hm]; norm_num
  have h2 : (m : ℝ) < 1 := by rw [hm]; norm_num
  have h1' : (0 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < (1 : ℤ) := by exact_mod_cast h2
  omega

theorem OMA.arxiv260506962.two_half :
    (2 : ℤ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [two_zsmul, ← AddCircle.coe_add]
  norm_num

theorem OMA.arxiv260506962.not_univ (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (jumps : Finset (AddCircle (1 : ℝ)))
    (hsec : ∀ x, OMA.S_arxiv_2605_06962.doubling (η x) = x)
    (hcont : ∀ x ∉ jumps, ContinuousAt η x) : closure (range η) ≠ univ := by
  intro hcl
  have hI : Infinite (Set.Ico (0 : ℝ) (0 + 1)) := (Set.Ico_infinite (by norm_num)).to_subtype
  have : Infinite (AddCircle (1 : ℝ)) :=
    Infinite.of_injective _ (AddCircle.equivIco (1 : ℝ) 0).symm.injective
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset jumps
  set y : AddCircle (1 : ℝ) := η x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) with hydef
  have hdy : OMA.S_arxiv_2605_06962.doubling y = x := by
    have := hsec x
    simp only [OMA.S_arxiv_2605_06962.doubling] at this ⊢
    rw [hydef, zsmul_add, OMA.arxiv260506962.two_half, add_zero, this]
  have hne : y ≠ η x := by
    intro e
    apply OMA.arxiv260506962.half_ne
    have : η x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = η x + 0 := by rw [add_zero]; exact e
    exact add_left_cancel this
  obtain ⟨U, V, Uo, Vo, hyU, hxV, hUV⟩ := t2_separation hne
  have hv : η ⁻¹' V ∈ 𝓝 x := hcont x hx (Vo.mem_nhds hxV)
  have hdc : Continuous OMA.S_arxiv_2605_06962.doubling := continuous_zsmul 2
  have hpre : OMA.S_arxiv_2605_06962.doubling ⁻¹' (η ⁻¹' V) ∈ 𝓝 y :=
    hdc.continuousAt.preimage_mem_nhds (by rw [hdy]; exact hv)
  have hy : y ∈ closure (range η) := by rw [hcl]; exact mem_univ _
  obtain ⟨z, ⟨hzU, hzV⟩, ⟨t, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp hy _ (inter_mem (Uo.mem_nhds hyU) hpre)
  simp only [mem_preimage, hsec t] at hzV
  exact Set.disjoint_left.mp hUV hzU hzV

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_06962.main) := by
  intro h
  have hinv : OMA.S_arxiv_2605_06962.InvariantProbability (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨⟨by simp [AddCircle.measure_univ]⟩, (AddCircle.ergodic_zsmul (T := (1 : ℝ)) (n := 2) (by norm_num)).toMeasurePreserving⟩
  have hmax : OMA.S_arxiv_2605_06962.Maximizes (OMA.S_arxiv_2605_06962.observable 1 0 0)
      (volume : Measure (AddCircle (1 : ℝ))) := by
    intro ν _
    simp [OMA.S_arxiv_2605_06962.observable]
  obtain ⟨F, ⟨η, jumps, _, hsec, _, hcont, rfl⟩, hsupp⟩ :=
    h 1 one_pos odd_one 0 0 volume hinv hmax
  apply OMA.arxiv260506962.not_univ η jumps hsec hcont
  apply Set.eq_univ_of_univ_subset
  rw [← Measure.support_eq_univ (μ := (volume : Measure (AddCircle (1 : ℝ))))]
  exact hsupp

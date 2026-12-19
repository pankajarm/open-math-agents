import OMAStatements.S_mo_290682
import Mathlib.Tactic

open OMA.S_mo_290682

lemma W45_closed_limit (S : Set ChowLine) (hS : ChowClosed S) (u v : ℂ → Vector)
    (hu : Continuous u) (hv : Continuous v) (h : ∀ t, ∃ j, minors (u t) (v t) j ≠ 0)
    (hmem : ∀ t, t ≠ 0 → lineOf (u t) (v t) (h t) ∈ S) :
    lineOf (u 0) (v 0) (h 0) ∈ S := by
  obtain ⟨F, -, hF⟩ := hS
  rw [hF]
  intro f hf
  have hm : Continuous (fun t => minors (u t) (v t)) := by
    apply continuous_pi
    intro j
    simp only [minors]
    exact (((continuous_apply j.1).comp hu).mul ((continuous_apply j.2).comp hv)).sub
      (((continuous_apply j.2).comp hu).mul ((continuous_apply j.1).comp hv))
  have hc : Continuous (fun t => MvPolynomial.eval (minors (u t) (v t)) f) :=
    (MvPolynomial.continuous_eval f).comp hm
  have hz : Set.EqOn (fun t => MvPolynomial.eval (minors (u t) (v t)) f) (fun _ => 0)
      {(0 : ℂ)}ᶜ := by
    intro t ht
    exact (hF _ _ (h t)).1 (hmem t ht) f hf
  have := hc.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const hz
  exact congrFun this 0

theorem OMA.solution : type_of% @OMA.S_mo_290682.main := by
  constructor
  · intro hS
    let u : ℂ → Vector := fun t => ![0, t, 1, 0]
    let v : ℂ → Vector := fun _ => ![0, 0, 0, 1]
    have hu : Continuous u := by
      apply continuous_pi
      intro j
      fin_cases j <;> simp [u] <;> fun_prop
    have hv : Continuous v := continuous_const
    have h : ∀ t, ∃ j, minors (u t) (v t) j ≠ 0 := fun t => ⟨(2, 3), by simp [minors, u, v]⟩
    have key := W45_closed_limit _ hS u v hu hv h (by
      intro t ht
      show ¬ Set.Finite _
      intro hfin
      apply Set.infinite_of_injective_forall_mem (α := ℂ)
        (f := fun b => fun j => t⁻¹ * u t j + b * v t j) _ _ hfin
      · intro b1 b2 hb
        have := congrFun hb 3
        simpa [u, v] using this
      · intro b
        refine ⟨⟨t⁻¹, b, rfl⟩, ?_, ?_⟩
        · simp [u, v]
        · simp [u, v, ht])
    apply key
    apply Set.Finite.subset (Set.finite_empty)
    rintro x ⟨⟨a, b, rfl⟩, -, h1⟩
    simp [u, v] at h1
  · intro hS
    let u : ℂ → Vector := fun t => ![t, 1, 0, 0]
    let v : ℂ → Vector := fun _ => ![0, 0, 1, 0]
    have hu : Continuous u := by
      apply continuous_pi
      intro j
      fin_cases j <;> simp [u] <;> fun_prop
    have hv : Continuous v := continuous_const
    have h : ∀ t, ∃ j, minors (u t) (v t) j ≠ 0 := fun t => ⟨(1, 2), by simp [minors, u, v]⟩
    have key := W45_closed_limit _ hS u v hu hv h (by
      intro t ht
      show Set.Finite _
      apply Set.Finite.subset (Set.finite_empty)
      rintro x ⟨⟨a, b, rfl⟩, h0, h1⟩
      simp [u, v] at h0 h1
      rcases h0 with h0 | h0
      · subst h0
        simp at h1
      · exact ht h0)
    revert key
    show ¬ Set.Finite _
    intro hfin
    apply Set.infinite_of_injective_forall_mem (α := ℂ)
      (f := fun b => fun j => 1 * u 0 j + b * v 0 j) _ _ hfin
    · intro b1 b2 hb
      have := congrFun hb 2
      simpa [u, v] using this
    · intro b
      refine ⟨⟨1, b, rfl⟩, ?_, ?_⟩
      · simp [u, v]
      · simp [u, v]

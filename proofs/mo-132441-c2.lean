import OMAStatements.S_mo_132441_c2

open OMA.S_mo_132441_c2 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_132441_c2.main := by
  intro Ω _
  have lift (ℓ : StrongDual ℂ (A Ω)) : ∃ L, res Ω L = ℓ ∧ ‖L‖ = ‖ℓ‖ := by
    obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq (A Ω) ℓ
    exact ⟨L, ContinuousLinearMap.ext hL, hn⟩
  have bound (L : StrongDual ℂ (Ambient Ω)) : ‖res Ω L‖ ≤ ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => L.le_opNorm x.val
  have sur : Function.Surjective (res Ω) := fun ℓ => (lift ℓ).imp fun _ h => h.1
  refine ⟨⟨(res Ω).quotKerEquivOfSurjective sur, fun _ _ => rfl⟩, ?_⟩
  intro ℓ
  refine ⟨⟨lift ℓ, ?_⟩, ?_⟩
  · rintro _ ⟨L, rfl, rfl⟩
    exact bound L
  · intro J pairing
    obtain ⟨L, hL, hn⟩ := lift ℓ
    constructor
    · refine ⟨J.symm L, ?_, (J.symm.norm_map _).trans hn⟩
      intro f
      rw [← pairing, J.apply_symm_apply, ← hL]
      rfl
    · rintro _ ⟨g, hg, rfl⟩
      have h : ℓ = res Ω (J g) := by
        ext f
        exact (hg f).trans (pairing g f.val).symm
      rw [h]
      exact (bound (J g)).trans (J.norm_map _).le

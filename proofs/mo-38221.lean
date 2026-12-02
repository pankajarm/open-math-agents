import OMAStatements.S_mo_38221
import Mathlib

theorem OMA.S_mo_38221.aux_eq (n p r : ℕ) :
    OMA.S_mo_38221.boundary n (OMA.S_mo_38221.ball n p) r =
      OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p := by
  ext x
  simp only [OMA.S_mo_38221.boundary, OMA.S_mo_38221.ball, OMA.S_mo_38221.dist,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, y, hy, hr⟩
    refine ⟨?_, fun hx => ?_⟩
    · have hsub : x \ y ⊆ symmDiff x y := by
        rw [Finset.symmDiff_def]; exact Finset.subset_union_left
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_le_card_sdiff_add_card (s := x) (t := y)
      omega
    · have := h1 x hx
      simp at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro h
      have : x = y := by
        have := (symmDiff_eq_bot (a := x) (b := y)).1 h
        exact this
      subst this
      exact h2 hy
    · obtain ⟨y, hyx, hy⟩ := Finset.exists_subset_card_eq (s := x) (n := p) (by omega)
      refine ⟨y, by omega, ?_⟩
      rw [symmDiff_of_ge hyx, Finset.card_sdiff_of_subset hyx]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  refine ⟨OMA.S_mo_38221.aux_eq n p r, ?_⟩
  rw [OMA.S_mo_38221.aux_eq n p r]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Ioc p (p + r))]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have : Finset.filter (fun x => x.card = i)
        (OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p) =
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
      ext x
      simp only [Finset.mem_Ioc] at hi
      simp only [OMA.S_mo_38221.ball, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_powersetCard, Finset.subset_univ]
      omega
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    simp only [Finset.mem_coe, OMA.S_mo_38221.ball, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_Ioc] at hx ⊢
    omega

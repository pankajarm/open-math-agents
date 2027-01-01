import OMAStatements.S_mo_473464_c2
import Mathlib.Init

open OMA.S_mo_473464_c2

theorem OMA.solution : type_of% @OMA.S_mo_473464_c2.main := by
  intro I ne L norm directed witnesses
  obtain ⟨i₀⟩ := ne
  let U : Logic := fun p => ∃ i, L i p
  have hn : Normal U := by
    refine ⟨fun p q => ⟨i₀, (norm i₀).k p q⟩,
      fun p q r => ⟨i₀, (norm i₀).s p q r⟩,
      fun p => ⟨i₀, (norm i₀).dn p⟩,
      fun p q => ⟨i₀, (norm i₀).modal p q⟩, ?_, ?_, ?_⟩
    · rintro p q ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨k, hki, hkj⟩ := directed i j
      exact ⟨k, (norm k).mp p q (hki _ hi) (hkj _ hj)⟩
    · rintro p ⟨i, hi⟩
      exact ⟨i, (norm i).nec p hi⟩
    · rintro σ p ⟨i, hi⟩
      exact ⟨i, (norm i).repl σ p hi⟩
  have eq : joinLogic L = U := by
    funext p
    apply propext
    constructor
    · exact fun h => h U hn (fun i _ hi => ⟨i, hi⟩)
    · rintro ⟨i, hi⟩ M _ incl
      exact incl i p hi
  rw [eq]
  refine ⟨hn, ?_⟩
  intro Γ hΓ
  obtain ⟨fs, hw⟩ := witnesses Γ
  have filter (xs : List Frame) : ∃ i, ∀ F ∈ xs, Valid F (L i) → Valid F U := by
    induction xs with
    | nil => exact ⟨i₀, by simp⟩
    | cons G gs ih =>
      obtain ⟨i, hi⟩ := ih
      have hG : ∃ j, Valid G (L j) → Valid G U := by
        by_cases ev : ∀ j, Valid G (L j)
        · refine ⟨i₀, ?_⟩
          rintro _ p ⟨j, hp⟩
          exact ev j p hp
        · apply Classical.byContradiction
          intro h
          apply ev
          intro j
          apply Classical.byContradiction
          intro hj
          exact h ⟨j, fun hv => (hj hv).elim⟩
      obtain ⟨j, hj⟩ := hG
      obtain ⟨k, hki, hkj⟩ := directed i j
      refine ⟨k, ?_⟩
      intro F mem hv
      rcases List.mem_cons.mp mem with rfl | ht
      · exact hj (fun p hp => hv p (hkj p hp))
      · exact hi F ht (fun p hp => hv p (hki p hp))
  obtain ⟨i, hi⟩ := filter fs
  obtain ⟨F, hm, hv, hr⟩ := hw i (fun ps h hp => hΓ ps h ⟨i, hp⟩)
  exact ⟨F, hi F hm hv, hr⟩

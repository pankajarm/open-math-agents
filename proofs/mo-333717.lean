import OMAStatements.S_mo_333717
import Mathlib
-- Credit: @pankajarm

open Classical in
theorem OMA.S_mo_333717.aux (X : Type) [TopologicalSpace X] (R : Type) [CommRing R]
    [Nontrivial R] [TopologicalSpace R] [DiscreteTopology R]
    (h : ¬ IsPreconnected (Set.univ : Set X)) :
    ∃ e : C(X, R), e * e = e ∧ (∀ k : ℕ, 1 ≤ k → e ^ k ≠ 0) ∧
      ¬ ∃ r : R, e = ContinuousMap.const X r := by
  have h' : ¬ PreconnectedSpace X := fun hs => h hs.isPreconnected_univ
  rw [preconnectedSpace_iff_clopen] at h'
  push Not at h'
  obtain ⟨U, hU, hU0, hU1⟩ := h'
  obtain ⟨a, ha⟩ := hU0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ U := by
    by_contra hc; push Not at hc; exact hU1 (Set.eq_univ_of_forall hc)
  let g : Bool → R := fun t => if t then 1 else 0
  have hc : Continuous (g ∘ U.boolIndicator) :=
    (continuous_of_discreteTopology).comp ((continuous_boolIndicator_iff_isClopen U).mpr hU)
  let e : C(X, R) := ⟨g ∘ U.boolIndicator, hc⟩
  have he : ∀ x, e x = if x ∈ U then 1 else 0 := by
    intro x
    show g (U.boolIndicator x) = _
    by_cases hx : x ∈ U
    · simp [g, Set.boolIndicator, hx]
    · simp [g, Set.boolIndicator, hx]
  have hee : e * e = e := by
    ext x; rw [ContinuousMap.mul_apply, he x]; split_ifs <;> simp
  refine ⟨e, hee, ?_, ?_⟩
  · intro k hk hz
    have hpow : ∀ m : ℕ, e ^ (m + 1) = e := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, hee]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hpow] at hz
    have := congrArg (fun f : C(X, R) => f a) hz
    simp only [he a, if_pos ha, ContinuousMap.zero_apply] at this
    exact one_ne_zero this
  · rintro ⟨r, hr⟩
    have h1 := congrArg (fun f : C(X, R) => f a) hr
    have h2 := congrArg (fun f : C(X, R) => f b) hr
    simp only [he, if_pos ha, if_neg hb, ContinuousMap.const_apply] at h1 h2
    exact one_ne_zero (h1.trans h2.symm)

theorem OMA.solution : type_of% @OMA.S_mo_333717.main := by
  intro X _ R _ _ _ _ h
  exact OMA.S_mo_333717.aux X R h

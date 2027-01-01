import OMAStatements.S_mo_247441_c2
import Mathlib

namespace W4cMo247441

theorem minors {K : Type} [Field K] {r : ℕ} (s m : Fin r → K) (hm : m ≠ 0) :
    s ∈ K ∙ m ↔ ∀ i j, s i * m j = s j * m i := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, m k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (funext hc)
    refine ⟨s k / m k, funext fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have := h i k
    field_simp
    linear_combination -this

theorem rank_le_one {K : Type} [Field K] {r : ℕ} (s m : Fin r → K) (hm : m ≠ 0) :
    Module.finrank K (Submodule.span K ({s, m} : Set (Fin r → K))) ≤ 1 ↔ s ∈ K ∙ m := by
  constructor
  · intro h
    by_contra hs
    have hli : LinearIndependent K ![m, s] := by
      rw [LinearIndependent.pair_iff' hm]
      intro a ha
      exact hs (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
    have h2 := finrank_span_eq_card hli
    have hr : Set.range ![m, s] = ({s, m} : Set (Fin r → K)) := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union, Set.pair_comm]
    rw [hr] at h2
    simp at h2
    omega
  · intro h
    rw [Submodule.span_insert_eq_span h, finrank_span_singleton hm]

end W4cMo247441

open W4cMo247441 in
theorem OMA.solution : type_of% @OMA.S_mo_247441_c2.main := by
  intro K _ r s m
  refine ⟨?_, fun hm => minors s m hm⟩
  by_cases hm : m = 0
  · subst hm
    have : ∀ i j, s i * (0 : Fin r → K) j = s j * (0 : Fin r → K) i := by simp
    simp only [this, implies_true, iff_true]
    rw [Set.pair_comm, Submodule.span_insert_zero]
    calc Module.finrank K (Submodule.span K ({s} : Set (Fin r → K)))
        ≤ ({s} : Set (Fin r → K)).toFinset.card := finrank_span_le_card _
      _ = 1 := by simp
  · rw [rank_le_one s m hm, minors s m hm]

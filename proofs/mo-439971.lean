import OMAStatements.S_mo_439971
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_439971

theorem x201_math_common {F : Filter ℕ} (p q : Mathias F) (h : p.stem = q.stem) :
    ∃ r : Mathias F, mathiasLe r p ∧ mathiasLe r q := by
  refine ⟨⟨p.stem, p.reservoir ∩ q.reservoir, Filter.inter_mem p.mem_filter q.mem_filter,
    fun a ha b hb => p.above a ha b hb.1⟩, ?_, ?_⟩
  · exact ⟨subset_refl _, Set.inter_subset_left, fun a ha hn => absurd ha hn⟩
  · refine ⟨h ▸ subset_refl _, Set.inter_subset_right, fun a ha hn => ?_⟩
    exact absurd (h ▸ ha) hn

theorem x201_math_solution :
    ∀ (F : Filter ℕ),
      (∃ (ι : Type) (_ : Countable ι) (C : ι → Set (Mathias F)),
        (∀ p : Mathias F, ∃ i : ι, p ∈ C i) ∧
        ∀ i : ι, ∀ A : Finset (Mathias F), (∀ p ∈ A, p ∈ C i) →
          ∃ q : Mathias F, ∀ p ∈ A, mathiasLe q p) ∧
      (∀ S : Set (Mathias F),
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ ∃ r : Mathias F, mathiasLe r p ∧ mathiasLe r q) →
          S.Countable) := by
  intro F
  refine ⟨⟨Finset ℕ, inferInstance, fun s => {p | p.stem = s}, fun p => ⟨p.stem, rfl⟩, ?_⟩, ?_⟩
  · intro s A hA
    rcases A.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
    · exact ⟨⟨∅, Set.univ, Filter.univ_mem, fun a ha => absurd ha (Finset.notMem_empty a)⟩,
        fun p hp => absurd (hE ▸ hp) (Finset.notMem_empty p)⟩
    · refine ⟨⟨s, ⋂ p ∈ A, p.reservoir, (Filter.biInter_finset_mem A).2 fun p _ => p.mem_filter,
        fun a ha b hb => ?_⟩, fun p hp => ?_⟩
      · have h0 : p0.stem = s := hA p0 hp0
        exact p0.above a (h0 ▸ ha) b (Set.mem_iInter₂.1 hb p0 hp0)
      · have h1 : p.stem = s := hA p hp
        refine ⟨h1 ▸ subset_refl _, Set.biInter_subset_of_mem hp, fun a ha hn => ?_⟩
        exact absurd (h1 ▸ ha) hn
  · intro S hS
    have hinj : Function.Injective (fun p : S => (p.1.stem : Finset ℕ)) := by
      intro p q hpq
      by_contra hne
      exact hS p.1 p.2 q.1 q.2 (fun h => hne (Subtype.ext h)) (x201_math_common p.1 q.1 hpq)
    have : Countable S := hinj.countable
    exact Set.countable_coe_iff.mp this

theorem OMA.solution : type_of% @OMA.S_mo_439971.main := x201_math_solution

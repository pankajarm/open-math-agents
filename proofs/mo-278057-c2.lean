import OMAStatements.S_mo_278057_c2
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IsLUB

open OMA.S_mo_278057_c2
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_278057_c2.main := by
  intro C _ step
  let fiber (c : C) (q : ℚ) : Set ℝ :=
    {x | ∃ u : ℕ → ℚ, u 0 = q ∧ (∀ n, u (n+1) = step c n (u n)) ∧
        Tendsto (fun n => (u n : ℝ)) atTop (nhds x)}
  have single (c : C) (q : ℚ) : (fiber c q).Subsingleton := by
    rintro x ⟨u, hu, eu, tu⟩ y ⟨v, hv, ev, tv⟩
    have huv : u = v := by
      funext n
      induction n with
      | zero => exact hu.trans hv.symm
      | succ n ih => rw [eu n, ev n, ih]
    subst v
    exact tendsto_nhds_unique tu tv
  have hc : (attainable step).Countable := by
    have h : (⋃ c, ⋃ q, fiber c q).Countable :=
      countable_iUnion (fun c => countable_iUnion (fun q => (single c q).countable))
    apply h.mono
    rintro x ⟨c, u, eu, tu⟩
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨u 0, u, rfl, eu, tu⟩⟩
  refine ⟨hc, ?_⟩
  intro a b hab hmiss
  have all : (Ioo a b).Countable := by
    apply ((hc.union (countable_range ((↑) : ℚ → ℝ))).union hmiss).mono
    intro x hx
    by_cases h : x ∈ attainable step
    · exact Or.inl (Or.inl h)
    by_cases hr : x ∈ range ((↑) : ℚ → ℝ)
    · exact Or.inl (Or.inr hr)
    obtain ⟨u, hu, _, ht⟩ :=
      Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone x
    exact Or.inr ⟨hx, h, fun q he => hr ⟨q, he.symm⟩, u, hu, ht⟩
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp all)

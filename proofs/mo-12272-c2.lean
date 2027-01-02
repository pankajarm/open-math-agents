import OMAStatements.S_mo_12272_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_12272_c2

theorem OMA.solution : type_of% @OMA.S_mo_12272_c2.main := by
  have small : Metric.ball (0 : ℂ) (1/4) ⊆ cubic := by
    intro c hc n
    rw [Metric.mem_ball, dist_zero_right] at hc
    suffices ‖orb c n‖ ≤ 1/2 by linarith
    induction n with
    | zero => norm_num [orb]
    | succ n ih =>
      rw [orb]
      apply (norm_add_le _ _).trans
      rw [norm_pow]
      have h := pow_le_pow_left₀ (norm_nonneg _) ih 3
      linarith
  have inner : (0 : ℂ) ∈ interior cubic :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num)) small)
  have proper : cubic ≠ Set.univ := by
    intro h
    have hc : (3 : ℂ) ∈ cubic := h.symm ▸ Set.mem_univ _
    have h' := hc 1
    norm_num [orb] at h'
  obtain ⟨c,hc⟩ := (nonempty_frontier_iff (s := cubic)).mpr ⟨⟨0, interior_subset inner⟩, proper⟩
  have symm (z : ℂ) (n : ℕ) : orb (-z) n = -orb z n := by
    induction n with
    | zero => simp [orb]
    | succ n ih => rw [orb, orb, ih]; ring
  let N : ℂ ≃ₜ ℂ := ⟨⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩, continuous_neg, continuous_neg⟩
  have pre : N ⁻¹' cubic = cubic := by
    ext z
    change (∀ n, ‖orb (-z) n‖ ≤ 2) ↔ (∀ n, ‖orb z n‖ ≤ 2)
    simp only [symm, norm_neg]
  have eq : N ⁻¹' frontier cubic = frontier cubic := by rw [N.preimage_frontier, pre]
  let s : Boundary ≃ₜ Boundary := N.subtype (fun z => (Set.ext_iff.mp eq z).symm)
  have free (z : Boundary) : s z ≠ z := by
    intro he
    have hz : -z.val = z.val := congrArg Subtype.val he
    have zero : z.val = 0 := by linear_combination -1/2 * hz
    exact z.property.2 (zero.symm ▸ inner)
  refine ⟨⟨⟨c,hc⟩⟩, s, fun z => ⟨rfl, Subtype.ext (neg_neg _), free z⟩, ?_⟩
  intro X _ f hf
  refine ⟨f ∘ s, hf.comp s.isEmbedding, ?_, ?_⟩
  · rw [Set.range_comp, s.surjective.range_eq, Set.image_univ]
  intro h
  exact free ⟨c,hc⟩ (hf.injective (congrFun h ⟨c,hc⟩))

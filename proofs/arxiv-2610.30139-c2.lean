import OMAStatements.S_arxiv_2610_30139_c2
import Mathlib

/-
Route. The key identity exchanges the sums over paths and roads: the travel part of the LP value (10) is
`∑ e, c e * load e / C`. The capacity constraint `load e ≤ C * y e` is `load e / C ≤ y e`, which is
`⌈load e / C⌉₊ ≤ y e` (`Nat.ceil_le`). The upper bound uses `⌈a⌉₊ < a + 1` for `a ≥ 0` on loaded roads and
`⌈0⌉₊ = 0` on the others.
-/

namespace K1_arxiv_2610_30139

open OMA.S_arxiv_2610_30139_c2

theorem travel_eq {P E : Type} [Fintype P] [Fintype E] [DecidableEq E]
    (roads : P → Finset E) (c : E → ℝ) (x : P → ℝ) :
    ∑ p, x p * (∑ e ∈ roads p, c e) = ∑ e, c e * edgeLoad roads x e := by
  unfold edgeLoad
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem relaxed_eq {P E V : Type} [Fintype P] [Fintype E] [DecidableEq E]
    (roads : P → Finset E) (transit : P → Finset V) (f : V → ℝ) (c : E → ℝ) (C : ℝ)
    (x : P → ℝ) :
    relaxedCost roads transit f c C x =
      (∑ e, c e * (edgeLoad roads x e / C)) + ∑ p, x p * ∑ v ∈ transit p, f v := by
  unfold relaxedCost
  have h := travel_eq roads c x
  have h2 : ∑ e, c e * (edgeLoad roads x e / C) = (∑ e, c e * edgeLoad roads x e) / C := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => ?_; ring
  have h3 : ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v) =
      (∑ p, x p * (∑ e ∈ roads p, c e)) / C + ∑ p, x p * ∑ v ∈ transit p, f v := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_; ring
  rw [h3, h2, h]

theorem load_nonneg {P E : Type} [Fintype P] [DecidableEq E]
    (roads : P → Finset E) (x : P → ℝ) (hx : ∀ p, 0 ≤ x p) (e : E) : 0 ≤ edgeLoad roads x e :=
  Finset.sum_nonneg fun p _ => hx p

end K1_arxiv_2610_30139

open K1_arxiv_2610_30139 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30139_c2.main := by
  intro P E K V _ _ _ _ _ commodity roads transit d W f c C hC hc x hx
  have hl := load_nonneg roads x hx.1
  have hcap : ∀ y : E → ℕ, (∀ e, OMA.S_arxiv_2610_30139_c2.edgeLoad roads x e ≤ C * y e) ↔
      ∀ e, OMA.S_arxiv_2610_30139_c2.roundedCount C roads x e ≤ y e := by
    intro y
    refine forall_congr' fun e => ?_
    unfold OMA.S_arxiv_2610_30139_c2.roundedCount
    rw [Nat.ceil_le, div_le_iff₀ hC, mul_comm]
  have hlow : ∀ y : E → ℕ, (∀ e, OMA.S_arxiv_2610_30139_c2.edgeLoad roads x e ≤ C * y e) →
      OMA.S_arxiv_2610_30139_c2.relaxedCost roads transit f c C x ≤
        OMA.S_arxiv_2610_30139_c2.milpCost transit f c x y := by
    intro y hy
    rw [relaxed_eq]
    unfold OMA.S_arxiv_2610_30139_c2.milpCost
    gcongr with e _
    · exact hc e
    · rw [div_le_iff₀ hC, mul_comm]; exact hy e
  refine ⟨hcap, fun y hy => ⟨hlow y hy, ?_⟩, ?_, ?_⟩
  · unfold OMA.S_arxiv_2610_30139_c2.milpCost
    have hy' := (hcap y).1 hy
    gcongr with e _
    · exact hc e
    · exact_mod_cast hy' e
  · rw [relaxed_eq]
    unfold OMA.S_arxiv_2610_30139_c2.milpCost
    have key : ∀ e, c e * (OMA.S_arxiv_2610_30139_c2.roundedCount C roads x e : ℝ) ≤
        c e * (OMA.S_arxiv_2610_30139_c2.edgeLoad roads x e / C) +
          if 0 < OMA.S_arxiv_2610_30139_c2.edgeLoad roads x e then c e else 0 := by
      intro e
      unfold OMA.S_arxiv_2610_30139_c2.roundedCount
      split_ifs with h
      · have := Nat.ceil_lt_add_one (div_nonneg (hl e) hC.le)
        nlinarith [hc e]
      · have h0 : OMA.S_arxiv_2610_30139_c2.edgeLoad roads x e = 0 := le_antisymm (not_lt.1 h) (hl e)
        simp [h0]
    have hs := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => key e
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hs
    linarith
  · intro e δ hδ hle
    unfold OMA.S_arxiv_2610_30139_c2.roundedCount at *
    apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ hC, mul_comm]; exact hle
    · exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hC.le)

import OMAStatements.S_arxiv_2609_30853_c2
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2609_30853_c2

private theorem amt_nonneg {l : Rows} {x : List ℝ} (h : box l x) : 0 ≤ amount x := by
  induction l generalizing x with
  | nil =>
    cases x with
    | nil => simp [amount]
    | cons => contradiction
  | cons a l ih =>
    obtain ⟨p,u⟩ := a
    cases x with
    | nil => contradiction
    | cons y r =>
      rw [box] at h
      rw [amount]
      exact add_nonneg h.1 (ih h.2.2)

-- Price every unit of surplus in a comparison allocation at the lower
-- bound for the remaining prices. This keeps the induction valid even
-- when the greedy first allocation exceeds the competitor's.
private theorem surplus (l : Rows) (lo b : ℝ) (ho : ordered lo l)
    (hb : 0 ≤ b) (hc : b ≤ capacity l) :
    box l (fill l b) ∧ amount (fill l b) = b ∧
    ∀ x, box l x → b ≤ amount x →
      cost l (fill l b) + lo * (amount x - b) ≤ cost l x := by
  induction l generalizing lo b with
  | nil =>
    rw [capacity] at hc
    have he := le_antisymm hc hb
    subst b
    refine ⟨by simp [fill, box], by simp [fill, amount], ?_⟩
    intro x hx _
    cases x with
    | nil => simp [fill, cost, amount]
    | cons => contradiction
  | cons a l ih =>
    obtain ⟨p,u⟩ := a
    rw [ordered] at ho
    obtain ⟨hp, hu, htail⟩ := ho
    rw [capacity] at hc
    have residual : 0 ≤ b - min b u := sub_nonneg.mpr (min_le_left _ _)
    have cap_nonneg : ∀ (r : Rows) (c : ℝ), ordered c r → 0 ≤ capacity r := by
      intro r
      induction r with
      | nil => intros; simp [capacity]
      | cons a t i =>
        obtain ⟨v,w⟩ := a
        intro c hr
        rw [ordered] at hr
        rw [capacity]
        exact add_nonneg hr.2.1 (i v hr.2.2)
    have feasible : b - min b u ≤ capacity l := by
      rcases le_total b u with h|h
      · rw [min_eq_left h, sub_self]
        exact cap_nonneg l p htail
      · rw [min_eq_right h]
        linarith
    obtain ⟨hf,he,hopt⟩ := ih p (b - min b u) htail residual feasible
    rw [fill, box, amount]
    refine ⟨⟨le_min hb hu, min_le_right _ _, hf⟩, by rw [he]; linarith, ?_⟩
    intro x hx hsum
    cases x with
    | nil => contradiction
    | cons y r =>
      rw [box] at hx
      rw [amount] at hsum ⊢
      have hr : b - min b u ≤ amount r := by
        rcases le_total b u with h|h
        · rw [min_eq_left h, sub_self]
          exact amt_nonneg hx.2.2
        · rw [min_eq_right h]
          linarith [hx.2.1]
      have ht := hopt r hx.2.2 hr
      have hprice := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hsum)
      rw [cost, cost]
      linarith only [ht, hprice]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853_c2.main := by
  intro l lo b ho hb hc
  obtain ⟨hf, he, hopt⟩ := surplus l lo b ho hb hc
  refine ⟨hf, he, ?_⟩
  intro x hx hxsum
  simpa [hxsum] using hopt x hx hxsum.ge

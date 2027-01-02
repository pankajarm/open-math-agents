import OMAStatements.S_arxiv_2512_22946_c2

open OMA.S_arxiv_2512_22946_c2

private theorem cont (L : List ℝ) : Continuous (horner L) := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih =>
    change Continuous fun s => a + s * horner L s
    exact continuous_const.add (continuous_id.mul ih)

private theorem recover {L M : List ℝ} (hlen : L.length = M.length)
    (he : ∀ s : ℝ, 0 < s → horner L s = horner M s) : L = M := by
  induction L generalizing M with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons a L ih =>
    cases M with
    | nil => simp at hlen
    | cons b M =>
      have hall : Set.EqOn (horner (a::L)) (horner (b::M)) (Set.Ioi (0 : ℝ)) :=
        fun _ hs => he _ hs
      have hzero := hall.closure (cont _) (cont _)
      rw [closure_Ioi] at hzero
      have hab := hzero (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      change a + 0 * horner L 0 = b + 0 * horner M 0 at hab
      simp only [zero_mul, add_zero] at hab
      subst b
      congr 1
      apply ih (by simpa using hlen)
      intro s hs
      have h : a + s * horner L s = a + s * horner M s := he s hs
      exact mul_left_cancel₀ hs.ne' (add_left_cancel h)

private theorem equalJets {A B : Jets} (ha : shaped A) (hb : shaped B)
    (h : compareAtCorner A B) : A = B := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply recover ((ha k).trans (hb k).symm)
    intro s hs
    obtain ⟨u, c, T, w, R, hu, hc, lead, err⟩ := h k ih s hs
    by_contra bad
    have hp := abs_pos.mpr (mul_ne_zero (mul_ne_zero hs.ne' (sub_ne_zero.mpr bad)) hu)
    obtain ⟨N, he⟩ := err _ (mul_pos hp hc)
    obtain ⟨hc', hl⟩ := lead (max N T) (le_max_right _ _)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hc' hp.le).trans hl))
      (he _ (le_max_left _ _))

private theorem inside {n : ℕ} {S T : Finset (Fin n → ℝ)} {A E : Jets}
    (ha : shaped A) (he : shaped E) (hne : A ≠ E)
    (test : ∀ z ∈ S, z ∉ poly T → compareAtCorner A E) :
    poly S ⊆ poly T := by
  intro x hx f b hs
  apply hx f b
  intro z hz
  have h : z ∈ poly T := by
    by_contra bad
    exact hne (equalJets ha he (test z hz bad))
  exact h f b hs

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_22946_c2.main := by
  intro n S T A B E ha hb he nae nbe ht hs hc
  have eq : poly S = poly T :=
    Set.Subset.antisymm (inside ha he nae ht) (inside hb he nbe hs)
  exact ⟨eq, equalJets ha hb (hc eq)⟩

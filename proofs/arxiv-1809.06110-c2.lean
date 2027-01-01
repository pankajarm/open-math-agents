import OMAStatements.S_arxiv_1809_06110_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1809_06110_c2

private lemma capped {x y ε : ℝ} (R : ℝ) (he : 0 < ε) (h : x < y + ε) :
    min x R < min y R + ε := by
  rcases le_total y R with h' | h'
  · rw [min_eq_left h']
    exact lt_of_le_of_lt (min_le_left _ _) h
  · rw [min_eq_right h']
    exact lt_of_le_of_lt (min_le_right _ _) (lt_add_of_pos_right _ he)

private lemma clipCurve {L : ℝ → ℝ} (R : ℝ) (h : Curve L) :
    Curve (fun t => min (L t) R) := by
  intro t ht ε he
  obtain ⟨δ, hd, control⟩ := h t ht ε he
  refine ⟨δ, hd, ?_⟩
  intro s hs lt gt
  obtain ⟨f,g⟩ := control s hs lt gt
  exact ⟨capped R he f, capped R he g⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06110_c2.main := by
  intro Ω coord E a b c e pass lower upper critical
  by_cases below : c < e
  · let d := (c+e)/2
    have cd : c < d := by unfold d; linarith
    have de : d < e := by unfold d; linarith
    obtain ⟨R, hR⟩ := lower d de
    refine ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro v cv
    obtain ⟨L, u, path, bound⟩ := pass.2 _ (lt_min cd cv)
    refine ⟨L, u, path, pass.1 L u path, ?_⟩
    intro t ht
    have small := lt_of_lt_of_le (bound t ht) (min_le_left _ _)
    have h : L t < R := lt_of_not_ge fun g => (not_lt_of_ge (hR _ g (u t)).le) small
    exact ⟨h.le.trans (le_max_right _ _), lt_of_lt_of_le (bound t ht) (min_le_right _ _)⟩
  have cap : ∃ R > 0, a.1 ≤ R ∧ b.1 ≤ R ∧
      ∀ r ≥ R, ∀ w, E R w ≤ max c (E r w) := by
    rcases (le_of_not_gt below).eq_or_lt with eq | high
    · exact critical eq.symm
    obtain ⟨K, hK⟩ := upper c high
    let R := max (max 1 K) (max a.1 b.1)
    have large : max 1 K ≤ R := le_max_left _ _
    have ends : max a.1 b.1 ≤ R := le_max_right _ _
    refine ⟨R, lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans large),
      (le_max_left _ _).trans ends, (le_max_right _ _).trans ends, ?_⟩
    exact fun r _ w => (hK R ((le_max_right _ _).trans large) w).le.trans (le_max_left _ _)
  obtain ⟨R, pos, ha, hb, clip⟩ := cap
  refine ⟨R, pos, ?_⟩
  intro d cd
  obtain ⟨L, u, path, bound⟩ := pass.2 d cd
  let T (t : ℝ) := min (L t) R
  have path' : Reaction coord a b T u := by
    refine ⟨clipCurve R path.1, path.2.1, ?_, ?_,
      fun t ht => lt_min (path.2.2.2.2 t ht) pos⟩
    · rw [← path.2.2.1] at ha
      unfold T
      rw [min_eq_left ha]
      exact path.2.2.1
    · rw [← path.2.2.2.1] at hb
      unfold T
      rw [min_eq_left hb]
      exact path.2.2.2.1
  refine ⟨T, u, path', pass.1 T u path', ?_⟩
  intro t ht
  refine ⟨min_le_right _ _, ?_⟩
  unfold T
  rcases le_total (L t) R with h | h
  · rw [min_eq_left h]
    exact bound t ht
  · rw [min_eq_right h]
    exact lt_of_le_of_lt (clip _ h (u t)) (max_lt cd (bound t ht))

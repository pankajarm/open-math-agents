import OMAStatements.S_mo_439662_c2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open Set

private lemma barrier (D d : ℝ → ℝ) (T M : ℝ) (hc : Continuous D) (hi : D 0 ≤ M)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt D (d t) t)
    (sign : ∀ t ∈ Ioo 0 T, M < D t → d t ≤ 0) :
    ∀ t ∈ Icc 0 T, D t ≤ M := by
  intro t ht
  let S := {s ∈ Icc (0 : ℝ) t | D s ≤ M}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨s, hs, hmax⟩ := compact.exists_isMaxOn
    ⟨0, ⟨le_rfl, ht.1⟩, hi⟩ continuousOn_id
  by_contra! large
  have hst : s < t := hs.1.2.lt_of_ne (by
    intro e
    exact large.not_ge (e ▸ hs.2))
  have sub : Ioo s t ⊆ Ioo (0 : ℝ) T :=
    fun _ hx => ⟨hs.1.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  obtain ⟨c,hc',eq⟩ := exists_hasDerivAt_eq_slope D d hst hc.continuousOn
    (fun u hu => hd u (sub hu))
  have gt : M < D c := by
    by_contra! le
    exact hc'.1.not_ge (hmax (show c ∈ S from ⟨⟨(sub hc').1.le, hc'.2.le⟩, le⟩))
  have pos := div_pos (sub_pos.mpr (hs.2.trans_lt large)) (sub_pos.mpr hst)
  exact (sign c (sub hc') gt).not_gt (eq.symm ▸ pos)

theorem OMA.solution : type_of% @OMA.S_mo_439662_c2.main := by
  intro T C b W X _ hC hb hw hw0 bound sol
  obtain ⟨cx, hx, dx⟩ := sol 0 le_rfl
  have estimate (ε : ℝ) (he : 0 ≤ ε) : ∀ t ∈ Icc 0 T, |X ε t - X 0 t| ≤ 2*ε*C := by
    obtain ⟨cy, hy, dy⟩ := sol ε he
    let D := fun t => (X ε t - ε * W t) - (X 0 t - 0 * W t)
    let d := fun t => b (X ε t) - b (X 0 t)
    have dh : ∀ t ∈ Ioo 0 T, HasDerivAt D (d t) t :=
      fun t ht => (dy t ht).sub (dx t ht)
    have con : Continuous D :=
      (cy.sub (continuous_const.mul hw)).sub (cx.sub (continuous_const.mul hw))
    have ini : D 0 = 0 := by simp [D, hw0, hx, hy]
    have mn := mul_nonneg he hC.le
    have noise (t : ℝ) (ht : t ∈ Icc 0 T) : |ε * W t| ≤ ε*C := by
      rw [abs_mul, abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left (bound t ht) he
    have upper := barrier D d T (ε*C) con (by rw [ini]; exact mn) dh (by
      intro t ht h
      have h₁ := (abs_le.mp (noise t (Ioo_subset_Icc_self ht))).1
      dsimp [D] at h
      exact sub_nonpos.mpr (hb (by linarith)))
    have lower := barrier (-D) (-d) T (ε*C) con.neg (by simp [ini, mn])
      (fun t ht => (dh t ht).neg) (by
        intro t ht h
        have h₂ := (abs_le.mp (noise t (Ioo_subset_Icc_self ht))).2
        simp only [Pi.neg_apply, D] at h
        exact neg_nonpos.mpr (sub_nonneg.mpr (hb (by linarith))))
    intro t ht
    have hu := upper t ht
    have hl := lower t ht
    obtain ⟨n₁,n₂⟩ := abs_le.mp (noise t ht)
    simp only [Pi.neg_apply, D] at hu hl
    rw [abs_le]
    constructor <;> linarith
  refine ⟨estimate, fun η hη => ⟨η/(2*C), div_pos hη (by linarith), ?_⟩⟩
  intro ε he t ht
  apply (estimate ε he.1.le t ht).trans_lt
  linarith [(lt_div_iff₀ (by linarith : 0 < 2*C)).mp he.2]

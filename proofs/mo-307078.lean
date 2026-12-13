import OMAStatements.S_mo_307078
import Mathlib
-- Credit: @pankajarm

namespace OMA.X307078

open Polynomial Filter

theorem pos_case (P : Polynomial ℝ) (hodd : Odd P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ x : ℝ, P.eval x = 0 := by
  have hn : 0 < P.natDegree := hodd.pos
  have hdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.mp hn
  have h1 := tendsto_atTop_of_leadingCoeff_nonneg P hdeg hlc.le
  obtain ⟨b, hb⟩ := (h1.eventually (eventually_gt_atTop 0)).exists
  set Q := P.comp (-X) with hQ
  have hqd : (-X : ℝ[X]).natDegree = 1 := by simp
  have hQn : Q.natDegree = P.natDegree := by rw [hQ, natDegree_comp, hqd, mul_one]
  have hQlc : Q.leadingCoeff = -P.leadingCoeff := by
    rw [hQ, leadingCoeff_comp (by rw [hqd]; norm_num)]
    simp [hodd.neg_one_pow]
  have hQdeg : 0 < Q.degree := natDegree_pos_iff_degree_pos.mp (hQn ▸ hn)
  have h2 := tendsto_atBot_of_leadingCoeff_nonpos Q hQdeg (by rw [hQlc]; linarith)
  obtain ⟨a, ha⟩ := (h2.eventually (eventually_lt_atBot 0)).exists
  have ha' : P.eval (-a) < 0 := by simpa [hQ, eval_comp] using ha
  have := intermediate_value_univ (-a) b P.continuous
  obtain ⟨x, hx⟩ := this ⟨ha'.le, hb.le⟩
  exact ⟨x, hx⟩

theorem part1 (P : Polynomial ℝ) (hodd : Odd P.natDegree) : ∃ x : ℝ, P.eval x = 0 := by
  have hP : P ≠ 0 := by
    intro h; rw [h] at hodd; simp at hodd
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hP) with h | h
  · obtain ⟨x, hx⟩ := pos_case (-P) (by rwa [natDegree_neg]) (by rw [leadingCoeff_neg]; linarith)
    exact ⟨x, by simpa using hx⟩
  · exact pos_case P hodd h

theorem part2 (R : Type) [CommRing R] [IsDomain R] [LinearOrder R] (P : Polynomial R)
    (hP : P ≠ 0) (hex : ∃ x : R, P.eval x = 0) :
    ∃! r : R, P.eval r = 0 ∧ ∀ x : R, P.eval x = 0 → r ≤ x := by
  classical
  have hmem : ∀ x, x ∈ P.roots.toFinset ↔ P.eval x = 0 := by
    intro x; simp [Multiset.mem_toFinset, mem_roots hP]
  obtain ⟨x0, hx0⟩ := hex
  have hne : P.roots.toFinset.Nonempty := ⟨x0, (hmem x0).2 hx0⟩
  refine ⟨P.roots.toFinset.min' hne, ⟨(hmem _).1 (Finset.min'_mem _ _),
    fun x hx => Finset.min'_le _ _ ((hmem x).2 hx)⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  exact le_antisymm (Finset.le_min' _ _ _ fun z hz => hy2 z ((hmem z).1 hz))
    (Finset.min'_le _ _ ((hmem y).2 hy1))

theorem solve : type_of% @OMA.S_mo_307078.main := ⟨part1, part2⟩

end OMA.X307078

theorem OMA.solution : type_of% @OMA.S_mo_307078.main := OMA.X307078.solve

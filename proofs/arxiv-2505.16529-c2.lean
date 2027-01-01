import OMAStatements.S_arxiv_2505_16529_c2
import Mathlib

/-
Route: `H` is normal of index two, so `a * b ∈ H ↔ (a ∈ H ↔ b ∈ H)`. For `g ∉ H` the elements `g c` and
`c⁻¹ g` lie in `H`, and `c⁻¹ g c ∈ H` for `g ∈ H`. Multiplicativity is a four-case matrix product; in each
entry the two arguments of `r` lie in `H` and multiply to the required one (checked by `group`).
-/

namespace K2_arxiv_2505_16529

open OMA.S_arxiv_2505_16529_c2

theorem mul_case {G F : Type} [Group G] [Field F] (H : Subgroup G) (c : G) (r : G → F)
    (hH : H.index = 2) (hc : c ∉ H)
    (hr : ∀ a b, a ∈ H → b ∈ H → r (a * b) = r a * r b) (g h : G) :
    indMatrix H c r (g * h) = indMatrix H c r g * indMatrix H c r h := by
  have hm : ∀ {a b : G}, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := fun {a b} => Subgroup.mul_mem_iff_of_index_two hH
  -- useful memberships
  have hci : c⁻¹ ∉ H := fun h' => hc (by simpa using H.inv_mem h')
  have m1' : ∀ x, x ∈ H → c⁻¹ * x * c ∈ H := by
    intro x hx
    have : c⁻¹ * x ∉ H := by rw [hm]; tauto
    exact hm.2 ⟨fun h' => absurd h' this, fun h' => absurd h' hc⟩
  have m2 : ∀ x, x ∉ H → x * c ∈ H := by intro x hx; rw [hm]; tauto
  have m3 : ∀ x, x ∉ H → c⁻¹ * x ∈ H := by intro x hx; rw [hm]; tauto
  have rw' : ∀ {x y : G}, x = y → r x = r y := fun h => by rw [h]
  unfold indMatrix
  by_cases hg : g ∈ H <;> by_cases hh : h ∈ H
  · have hgh : g * h ∈ H := H.mul_mem hg hh
    rw [if_pos hgh, if_pos hg, if_pos hh]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · exact hr g h hg hh
    · rw [← hr _ _ (m1' g hg) (m1' h hh)]; exact rw' (by group)
  · have hgh : g * h ∉ H := by rw [hm]; tauto
    rw [if_neg hgh, if_pos hg, if_neg hh]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [← hr _ _ hg (m2 h hh)]; exact rw' (by group)
    · rw [← hr _ _ (m1' g hg) (m3 h hh)]; exact rw' (by group)
  · have hgh : g * h ∉ H := by rw [hm]; tauto
    rw [if_neg hgh, if_neg hg, if_pos hh]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [← hr _ _ (m2 g hg) (m1' h hh)]; exact rw' (by group)
    · rw [← hr _ _ (m3 g hg) hh]; exact rw' (by group)
  · have hgh : g * h ∈ H := by rw [hm]; tauto
    rw [if_pos hgh, if_neg hg, if_neg hh]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [← hr _ _ (m2 g hg) (m3 h hh)]; exact rw' (by group)
    · rw [← hr _ _ (m3 g hg) (m2 h hh)]; exact rw' (by group)

end K2_arxiv_2505_16529

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16529_c2.main := by
  intro G F _ _ H c r hH hc hr1 hr
  refine ⟨?_, K2_arxiv_2505_16529.mul_case H c r hH hc hr, ?_, ?_⟩
  · unfold OMA.S_arxiv_2505_16529_c2.indMatrix
    rw [if_pos H.one_mem]
    have : c⁻¹ * 1 * c = 1 := by group
    rw [this, hr1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro g hg
    unfold OMA.S_arxiv_2505_16529_c2.indMatrix
    rw [if_pos hg, Matrix.trace_fin_two]
    simp
  · intro g hg
    unfold OMA.S_arxiv_2505_16529_c2.indMatrix
    rw [if_neg hg, Matrix.trace_fin_two]
    simp

import OMAStatements.S_mo_345830
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_345830.foldrPair {G D : Type} (tr : G → D) (o : G) (z : D)
    (add : D → D → D) (pair : D → Int) (hz : pair z = 0)
    (hadd : ∀ x y, pair (add x y) = pair x + pair y) (htr : ∀ g, tr g = tr o)
    (h2 : pair (tr o) = 2) (K : List G) :
    pair ((K.map tr).foldr add z) = 2 * (K.length : Int) := by
  induction K with
  | nil => simp [hz]
  | cons g K ih =>
    simp only [List.map_cons, List.foldr_cons, hadd, ih, htr g, h2, List.length_cons]
    push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_345830.main := by
  intro G D Pic _ K o tr same _ pol z add pair degree square genus sections ho hnd hso hpol
    hinj hdeg hz hadd htr h2 hsq hsec hgen
  have hd : degree = 1 := by
    rw [hdeg]
    have : K.filter (fun g => decide (same g)) = K.filter (fun g => g == o) := by
      apply List.filter_congr
      intro g _
      by_cases hg : same g
      · have := hinj _ _ (hpol g hg); subst this; simp [hg]
      · have : g ≠ o := by rintro rfl; exact hg hso
        simp [hg, this]
    rw [this, ← List.count_eq_length_filter, List.count_eq_one_of_mem hnd ho]
  have hs : square = 2 * (K.length : Int) := by
    rw [hsq hd]
    exact OMA.S_mo_345830.foldrPair tr o z add pair hz hadd htr h2 K
  have hpos : 0 < K.length := List.length_pos_of_mem ho
  refine ⟨hd, hs, by omega, by omega, by omega⟩

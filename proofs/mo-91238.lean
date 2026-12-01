import OMAStatements.S_mo_91238
import Mathlib

namespace W284_91238
open OMA.S_mo_91238

theorem mark_le (d : ℕ) : ∀ (x : List ℚ) (r : ℚ), r ∈ x → mark d r ≤ threshold d x := by
  intro x
  induction x with
  | nil => intro r h; simp at h
  | cons a l ih =>
    intro r h
    unfold threshold at ih ⊢
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih r h) (le_max_right _ _)

theorem gt_mult (d : ℕ) (x : List ℚ) (r : ℚ) (hr : r ∈ x) (h : threshold d x < r) :
    Multiple d r := by
  classical
  by_contra hm
  have h1 := mark_le d x r hr
  unfold mark at h1
  simp only [hm, if_false] at h1
  have : r ≤ max 0 r := le_max_right _ _
  linarith

theorem mult_add (d : ℕ) (r : ℚ) (h : Multiple d r) : Multiple d (r + d) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, by push_cast; ring⟩

theorem mult_one (d : ℕ) (hd : 0 < d) (r : ℚ) (h : Multiple d r) : Multiple 1 r := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k + 1) * d - 1, ?_⟩
  have h1 : 1 ≤ (k + 1) * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.sub_add_cancel h1]
  push_cast
  ring

theorem mark_move (d : ℕ) (x : List ℚ) (r : ℚ) (hr : r ∈ x) :
    mark d (move d (threshold d x) r) = mark d r := by
  classical
  unfold move
  split_ifs with h
  · have hm := gt_mult d x r hr h
    unfold mark
    rw [if_pos hm, if_pos (mult_add d r hm)]
  · rfl

theorem threshold_shift (d : ℕ) (x : List ℚ) :
    threshold d (upperShift d x) = threshold d x := by
  unfold upperShift
  conv_lhs => unfold threshold
  rw [List.map_map]
  unfold threshold
  congr 1
  apply List.map_congr_left
  intro r hr
  exact mark_move d x r hr

theorem move_strictMono (d : ℕ) (c : ℚ) : StrictMono (move d c) := by
  intro r u h
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  unfold move
  split_ifs with h1 h2 h2 <;> linarith

theorem uniform (d : ℕ) (hd : 0 < d) : Uniform (upperShift d) := by
  intro x
  set c := threshold d x with hc
  have hTT : upperShift d (upperShift d x) = (upperShift d x).map (move d c) := by
    show (upperShift d x).map (move d (threshold d (upperShift d x))) = _
    rw [threshold_shift]
  have hT : upperShift d x = x.map (move d c) := rfl
  have key : ∀ r ∈ x ++ upperShift d x, c < r → Multiple d r := by
    intro r hr hcr
    rcases List.mem_append.mp hr with h | h
    · exact gt_mult d x r h hcr
    · rw [hT, List.mem_map] at h
      obtain ⟨y, hy, rfl⟩ := h
      unfold move at hcr ⊢
      split_ifs with h2
      · exact mult_add d y (gt_mult d x y hy h2)
      · rw [if_neg h2] at hcr; exact absurd hcr h2
  have hL : upperShift d x ++ upperShift d (upperShift d x)
      = (x ++ upperShift d x).map (move d c) := by
    rw [hTT, List.map_append, ← hT]
  unfold Related
  rw [hL, List.forall₂_map_right_iff, List.forall₂_same]
  intro r hr
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    unfold move
    split_ifs
    · obtain ⟨k, hk⟩ := h1
      exact ⟨k + d, by rw [hk]; push_cast; ring⟩
    · exact h1
  · intro h1
    unfold move
    split_ifs with h2
    · exact absurd (mult_one d hd r (key r hr h2)) h1
    · rfl
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro u _
    exact (move_strictMono d c).lt_iff_lt.symm

end W284_91238

theorem OMA.solution : type_of% @OMA.S_mo_91238.main := by
  classical
  refine ⟨W284_91238.uniform, ?_⟩
  intro h
  have h2 := congrFun h [2]
  have m2 : OMA.S_mo_91238.Multiple 2 2 := ⟨0, by norm_num⟩
  have m1 : OMA.S_mo_91238.Multiple 1 2 := ⟨1, by norm_num⟩
  simp only [OMA.S_mo_91238.upperShift, OMA.S_mo_91238.threshold, OMA.S_mo_91238.mark,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, if_pos m2, if_pos m1,
    OMA.S_mo_91238.move, List.cons.injEq] at h2
  norm_num at h2

import OMAStatements.S_mo_278101
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242w3a

theorem anti_embedded (s : ℕ → ℝ) (hs : StrictAnti s) : OMA.S_mo_278101.embedded s := by
  intro n
  refine ⟨s (n+1), (if n = 0 then s 0 + 1 else s (n-1)), hs (Nat.lt_succ_self n), ?_, ?_⟩
  · split_ifs with h
    · subst h; linarith
    · exact hs (by omega)
  · intro m hl hr
    rcases lt_trichotomy m n with h | h | h
    · exfalso
      split_ifs at hr with h0
      · omega
      · have : s (n-1) ≤ s m := hs.antitone (by omega)
        linarith
    · exact h
    · exfalso
      have : s m ≤ s (n+1) := hs.antitone (by omega)
      linarith

theorem F_anti (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    StrictAnti (fun n : ℕ => (1 - t) * (-(n:ℝ)) + t * (1 / ((n:ℝ) + 1))) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 1 / ((n:ℝ) + 1 + 1) < 1 / ((n:ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt <;> linarith
  push_cast
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; nlinarith
  · nlinarith

theorem solution' : type_of% @OMA.S_mo_278101.main := by
  refine ⟨fun n => -(n:ℝ), fun n => 1 / ((n:ℝ) + 1),
    fun n t => (1 - t) * (-(n:ℝ)) + t * (1 / ((n:ℝ) + 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := anti_embedded _ (F_anti 0 le_rfl zero_le_one)
    simpa using this
  · have := anti_embedded _ (F_anti 1 zero_le_one le_rfl)
    simpa using this
  · intro m n
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    intro h; linarith
  · intro n
    refine ⟨?_, by simp, by simp⟩
    fun_prop
  · intro t h0 h1
    exact anti_embedded _ (F_anti t h0 h1)
  · rintro ⟨C, hC⟩
    obtain ⟨l, r, hl, hr, h⟩ := hC 0 (Or.inl ⟨0, by simp⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < r by simpa using hr)
    have hb : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨l', r', hl', hr', h'⟩ := hC (1 / ((n:ℝ) + 1)) (Or.inr ⟨n, rfl⟩)
    rcases h with h | h
    · -- (0, r) ⊆ C
      have inC : ∀ y : ℝ, 0 < y → y < r → y ∈ C := fun y hy hyr =>
        (h y (by linarith) hyr).2 hy.le
      rcases h' with h' | h'
      · set b := 1 / ((n:ℝ) + 1)
        set y := max (b / 2) ((l' + b) / 2)
        have hy1 : b / 2 ≤ y := le_max_left _ _
        have hy2 : (l' + b) / 2 ≤ y := le_max_right _ _
        have hy3 : y < b := max_lt (by linarith) (by linarith)
        have := (h' y (by linarith) (by linarith)).1 (inC y (by linarith) (by linarith))
        linarith
      · set b := 1 / ((n:ℝ) + 1)
        set y := min ((b + r) / 2) ((b + r') / 2)
        have hy1 : y ≤ (b + r) / 2 := min_le_left _ _
        have hy2 : y ≤ (b + r') / 2 := min_le_right _ _
        have hy3 : b < y := lt_min (by linarith) (by linarith)
        have := (h' y (by linarith) (by linarith)).1 (inC y (by linarith) (by linarith))
        linarith
    · have hbC : 1 / ((n:ℝ) + 1) ∈ C := by
        rcases h' with h' | h'
        · exact (h' _ hl' hr').2 le_rfl
        · exact (h' _ hl' hr').2 le_rfl
      have := (h _ (by linarith) hn).1 hbC
      linarith

end OMA.X242w3a

theorem OMA.solution : type_of% @OMA.S_mo_278101.main := OMA.X242w3a.solution'

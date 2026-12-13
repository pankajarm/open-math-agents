import OMAStatements.S_mo_322397
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_322397

open Classical in
theorem x5_ne {E : Type} {A : ℕ → Type} (f : (n : ℕ) → E → A n)
    (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k) (j k : E) (h : j ≠ k) :
    sepDist f hsep j k = (1 : ℝ) / ((Nat.find (hsep j k h) : ℝ) + 1) := by
  unfold sepDist; rw [dif_neg h]

theorem x5_eq {E : Type} {A : ℕ → Type} (f : (n : ℕ) → E → A n)
    (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k) (j : E) :
    sepDist f hsep j j = 0 := by
  unfold sepDist; rw [dif_pos rfl]

open Classical in
theorem x5_find_symm {E : Type} {A : ℕ → Type} (f : (n : ℕ) → E → A n)
    (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k) (j k : E) (h : j ≠ k) :
    Nat.find (hsep j k h) = Nat.find (hsep k j (Ne.symm h)) := by
  apply le_antisymm
  · exact Nat.find_min' _ (fun e => Nat.find_spec (hsep k j (Ne.symm h)) e.symm)
  · exact Nat.find_min' _ (fun e => Nat.find_spec (hsep j k h) e.symm)

open Classical in
theorem x5_find_tri {E : Type} {A : ℕ → Type} (f : (n : ℕ) → E → A n)
    (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k) (j k l : E) (h1 : j ≠ k) (h2 : k ≠ l)
    (h3 : j ≠ l) : min (Nat.find (hsep j k h1)) (Nat.find (hsep k l h2)) ≤ Nat.find (hsep j l h3) := by
  by_contra hc
  push Not at hc
  have hs := Nat.find_spec (hsep j l h3)
  have ha : f (Nat.find (hsep j l h3)) j = f (Nat.find (hsep j l h3)) k := by
    have := Nat.find_min (hsep j k h1) (lt_of_lt_of_le hc (min_le_left _ _))
    simpa using this
  have hb : f (Nat.find (hsep j l h3)) k = f (Nat.find (hsep j l h3)) l := by
    have := Nat.find_min (hsep k l h2) (lt_of_lt_of_le hc (min_le_right _ _))
    simpa using this
  exact hs (ha.trans hb)

open Classical in
theorem x5_all : ∀ (E : Type) (A : ℕ → Type) (f : (n : ℕ) → E → A n)
      (hsep : ∀ j k : E, j ≠ k → ∃ n : ℕ, f n j ≠ f n k),
      (∀ j k : E, 0 ≤ sepDist f hsep j k) ∧
      (∀ j k : E, sepDist f hsep j k = 0 ↔ j = k) ∧
      (∀ j k : E, sepDist f hsep j k = sepDist f hsep k j) ∧
      (∀ j k l : E, sepDist f hsep j l ≤ max (sepDist f hsep j k) (sepDist f hsep k l)) := by
  intro E A f hsep
  have nn : ∀ j k : E, 0 ≤ sepDist f hsep j k := by
    intro j k
    by_cases h : j = k
    · subst h; rw [x5_eq]
    · rw [x5_ne f hsep j k h]; positivity
  refine ⟨nn, ?_, ?_, ?_⟩
  · intro j k
    by_cases h : j = k
    · subst h; simp [x5_eq]
    · rw [x5_ne f hsep j k h]; simp only [h, iff_false]; exact ne_of_gt (by positivity)
  · intro j k
    by_cases h : j = k
    · subst h; rfl
    · rw [x5_ne f hsep j k h, x5_ne f hsep k j (Ne.symm h), x5_find_symm f hsep j k h]
  · intro j k l
    by_cases h3 : j = l
    · subst h3; rw [x5_eq]; exact le_max_of_le_left (nn _ _)
    by_cases h1 : j = k
    · subst h1; rw [x5_eq]; exact le_max_right _ _
    by_cases h2 : k = l
    · subst h2; rw [x5_eq]; exact le_max_left _ _
    rw [x5_ne f hsep j l h3, x5_ne f hsep j k h1, x5_ne f hsep k l h2]
    have t := x5_find_tri f hsep j k l h1 h2 h3
    rcases le_total (Nat.find (hsep j k h1)) (Nat.find (hsep k l h2)) with hab | hab
    · rw [min_eq_left hab] at t
      apply le_max_of_le_left
      have : ((Nat.find (hsep j k h1) : ℕ) : ℝ) ≤ (Nat.find (hsep j l h3) : ℝ) := by exact_mod_cast t
      gcongr
    · rw [min_eq_right hab] at t
      apply le_max_of_le_right
      have : ((Nat.find (hsep k l h2) : ℕ) : ℝ) ≤ (Nat.find (hsep j l h3) : ℝ) := by exact_mod_cast t
      gcongr

theorem OMA.solution : type_of% @OMA.S_mo_322397.main := x5_all

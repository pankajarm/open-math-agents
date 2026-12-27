import OMAStatements.S_neural_code_six_neurons_7max_9
import Mathlib

/-!
An explicit planar realization, with coordinates (x, y). Let X = {x < 20, y < 20, 20 < x + y} be the
open medial triangle of the triangle with vertices (0, 0), (40, 0), (0, 40). Then
U4 = X ∩ {x + y < 35}, U5 = X ∩ {y - x < 15}, U6 = X ∩ {x - y < 15} cut off one corner of X each, and
U1 = {-2 < y < 2}, U2 = {-2 < x < 2}, U3 = {38 < x + y < 42} are strips along the sides of the big
triangle; each meets X only in one of the three corners.
-/

namespace NeuralSevenNine

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- An open half-plane. -/
def H (a b c : ℝ) : Set E := {p | c < a * p 0 + b * p 1}

lemma H_open (a b c : ℝ) : IsOpen (H a b c) :=
  isOpen_lt continuous_const (by fun_prop)

lemma H_convex (a b c : ℝ) : Convex ℝ (H a b c) := by
  intro p hp q hq s t hs ht hst
  have h := (convex_Ioi c) (show a * p 0 + b * p 1 ∈ Set.Ioi c from hp)
    (show a * q 0 + b * q 1 ∈ Set.Ioi c from hq) hs ht hst
  simp only [smul_eq_mul, Set.mem_Ioi] at h
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

def U : Fin 6 → Set E :=
  ![H 0 1 (-2) ∩ H 0 (-1) (-2),
    H 1 0 (-2) ∩ H (-1) 0 (-2),
    H 1 1 38 ∩ H (-1) (-1) (-42),
    H (-1) 0 (-20) ∩ (H 0 (-1) (-20) ∩ (H 1 1 20 ∩ H (-1) (-1) (-35))),
    H (-1) 0 (-20) ∩ (H 0 (-1) (-20) ∩ (H 1 1 20 ∩ H 1 (-1) (-15))),
    H (-1) 0 (-20) ∩ (H 0 (-1) (-20) ∩ (H 1 1 20 ∩ H (-1) 1 (-15)))]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _)))
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _)))
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _)))

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _)))
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _)))
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _)))

/-- The six conditions at a point, in plain real coordinates. -/
lemma mem_all (p : E) :
    (p ∈ U 0 ↔ -2 < p 1 ∧ p 1 < 2) ∧
    (p ∈ U 1 ↔ -2 < p 0 ∧ p 0 < 2) ∧
    (p ∈ U 2 ↔ 38 < p 0 + p 1 ∧ p 0 + p 1 < 42) ∧
    (p ∈ U 3 ↔ p 0 < 20 ∧ p 1 < 20 ∧ 20 < p 0 + p 1 ∧ p 0 + p 1 < 35) ∧
    (p ∈ U 4 ↔ p 0 < 20 ∧ p 1 < 20 ∧ 20 < p 0 + p 1 ∧ p 1 - p 0 < 15) ∧
    (p ∈ U 5 ↔ p 0 < 20 ∧ p 1 < 20 ∧ 20 < p 0 + p 1 ∧ p 0 - p 1 < 15) := by
  have k (a b c : ℝ) : p ∈ H a b c ↔ c < a * p 0 + b * p 1 := Iff.rfl
  refine ⟨and_congr ?_ ?_, and_congr ?_ ?_, and_congr ?_ ?_,
    and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)), and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)),
    and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))⟩ <;>
    rw [k] <;> constructor <;> intro h <;> linarith

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5},
    {4, 5}, {0}, {1}, {2}, ∅}

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b3 = true → b4 = true ∨ b5 = true) ∧ (b4 = true → b3 = true ∨ b5 = true) ∧
      (b5 = true → b3 = true ∨ b4 = true) ∧
      (b0 = true → ¬ b5 = true) ∧ (b1 = true → ¬ b4 = true) ∧ (b2 = true → ¬ b3 = true) ∧
      ¬(b0 = true ∧ b1 = true ∧ b2 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ OMA.S_neural_code_six_neurons_7max_9.code := by
  intro b0 b1 b2 b3 b4 b5 h
  change ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF
  revert h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y : ℝ) :
    ((x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x + y < 35) → (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ y - x < 15) ∨
      (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x - y < 15)) ∧
    ((x < 20 ∧ y < 20 ∧ 20 < x + y ∧ y - x < 15) → (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x + y < 35) ∨
      (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x - y < 15)) ∧
    ((x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x - y < 15) → (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x + y < 35) ∨
      (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ y - x < 15)) ∧
    ((-2 < y ∧ y < 2) → ¬(x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x - y < 15)) ∧
    ((-2 < x ∧ x < 2) → ¬(x < 20 ∧ y < 20 ∧ 20 < x + y ∧ y - x < 15)) ∧
    ((38 < x + y ∧ x + y < 42) → ¬(x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x + y < 35)) ∧
    ¬((-2 < y ∧ y < 2) ∧ (-2 < x ∧ x < 2) ∧ (38 < x + y ∧ x + y < 42)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    rcases lt_or_ge (y - x) 15 with g | g
    · exact Or.inl ⟨a, b, c, g⟩
    · exact Or.inr ⟨a, b, c, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    rcases lt_or_ge (x + y) 35 with g | g
    · exact Or.inl ⟨a, b, c, g⟩
    · exact Or.inr ⟨a, b, c, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    rcases lt_or_ge (x + y) 35 with g | g
    · exact Or.inl ⟨a, b, c, g⟩
    · exact Or.inr ⟨a, b, c, by linarith⟩
  · rintro ⟨a, b⟩ ⟨c, d, e, f⟩; linarith
  · rintro ⟨a, b⟩ ⟨c, d, e, f⟩; linarith
  · rintro ⟨a, b⟩ ⟨c, d, e, f⟩; linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_7max_9.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simp only [decide_eq_true_eq]
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all p
  have r := rel (p 0) (p 1)
  rw [← m4, ← m5, ← m0, ← m1, ← m2, ← m3] at r
  simpa only [h] using r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (-2 < y ∧ y < 2) ↔ 0 ∈ σ)
    (h1 : (-2 < x ∧ x < 2) ↔ 1 ∈ σ)
    (h2 : (38 < x + y ∧ x + y < 42) ↔ 2 ∈ σ)
    (h3 : (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x + y < 35) ↔ 3 ∈ σ)
    (h4 : (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ y - x < 15) ↔ 4 ∈ σ)
    (h5 : (x < 20 ∧ y < 20 ∧ 20 < x + y ∧ x - y < 15) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all !₂[x, y]
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact m0.trans h0
  · exact m1.trans h1
  · exact m2.trans h2
  · exact m3.trans h3
  · exact m4.trans h4
  · exact m5.trans h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_7max_9.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [OMA.S_neural_code_six_neurons_7max_9.code, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (39/2) (1) <;> norm_num <;> decide
  · apply pt _ (1) (39/2) <;> norm_num <;> decide
  · apply pt _ (39/2) (39/2) <;> norm_num <;> decide
  · apply pt _ (12) (12) <;> norm_num <;> decide
  · apply pt _ (0) (0) <;> norm_num <;> decide
  · apply pt _ (40) (0) <;> norm_num <;> decide
  · apply pt _ (0) (40) <;> norm_num <;> decide
  · apply pt _ (19) (3) <;> norm_num <;> decide
  · apply pt _ (3) (19) <;> norm_num <;> decide
  · apply pt _ (18) (18) <;> norm_num <;> decide
  · apply pt _ (10) (0) <;> norm_num <;> decide
  · apply pt _ (0) (10) <;> norm_num <;> decide
  · apply pt _ (30) (10) <;> norm_num <;> decide
  · apply pt _ (10) (5) <;> norm_num <;> decide

end NeuralSevenNine

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_9.main :=
  ⟨2, NeuralSevenNine.U, ⟨NeuralSevenNine.U_open, fun σ =>
    ⟨NeuralSevenNine.word_real σ, fun ⟨p, hp⟩ => NeuralSevenNine.word_mem σ p hp⟩⟩,
    NeuralSevenNine.U_convex⟩

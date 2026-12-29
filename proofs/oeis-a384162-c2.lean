import OMAStatements.S_oeis_a384162_c2

/-!
Proof outline. For a word b :: w the product of the run lengths is computed by a
function `h w b r` that carries the letter b of the current run and its length r so far.
Summed over all words w of length k over p + 1 letters, `h w c r` equals
`al k * r + be k` for every letter c, where al and be satisfy a linear recursion.
Their sum satisfies the Chebyshev recurrence with argument t = p + 2.
-/

namespace OMA.P_oeis_a384162_c2

open OMA.S_oeis_a384162_c2

def h : List ℕ → ℕ → ℕ → ℕ
  | [], _, r => r
  | a :: as, b, r => if b = a then h as a (r + 1) else r * h as a 1

theorem loop_eq (as : List ℕ) : ∀ (b : ℕ) (g : List ℕ) (gs : List (List ℕ)),
    ((List.splitBy.loop (· == ·) as b g gs).map List.length).prod
      = (gs.map List.length).prod * h as b (g.length + 1) := by
  induction as with
  | nil =>
    intro b g gs
    simp [List.splitBy.loop, h, mul_comm]
  | cons a as ih =>
    intro b g gs
    by_cases hba : b = a
    · subst hba
      simp [List.splitBy.loop, h, ih]
    · have hb : (b == a) = false := by simpa using hba
      simp [List.splitBy.loop, h, ih, hb, hba, mul_comm, mul_assoc]

theorem markings_cons (b : ℕ) (w : List ℕ) : markings (b :: w) = h w b 1 := by
  unfold markings
  rw [List.splitBy, loop_eq]
  simp

theorem sum_flatMap {α : Type} (l : List ℕ) (f : ℕ → List α) (g : α → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.flatMap_cons, ih]

theorem sum_ne (q c X Y : ℕ) (hc : q ≤ c) :
    ((List.range q).map (fun a => if c = a then X else Y)).sum = q * Y := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : ¬ c = q := by omega
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp [h1]
    ring

theorem sum_one (q c X Y : ℕ) (hc : c < q + 1) :
    ((List.range (q + 1)).map (fun a => if c = a then X else Y)).sum = X + q * Y := by
  induction q with
  | zero =>
    have : c = 0 := by omega
    subst this
    simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h1 : c = q + 1
    · rw [sum_ne (q + 1) c X Y (by omega)]
      simp [h1]
      ring
    · rw [ih (by omega)]
      simp [h1]
      ring

def ab (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => ((p + 1) * (ab p k).1 + p * (ab p k).2, (ab p k).1 + (ab p k).2)

theorem sum_h (p : ℕ) : ∀ (k c r : ℕ), c < p + 1 →
    ((words (p + 1) k).map (fun w => h w c r)).sum = (ab p k).1 * r + (ab p k).2 := by
  intro k
  induction k with
  | zero =>
    intro c r _
    simp [words, h, ab]
  | succ k ih =>
    intro c r hc
    have key : ∀ a ∈ List.range (p + 1),
        (((words (p + 1) k).map (a :: ·)).map (fun w => h w c r)).sum
          = if c = a then (ab p k).1 * (r + 1) + (ab p k).2
            else r * ((ab p k).1 + (ab p k).2) := by
      intro a ha
      have ha' : a < p + 1 := List.mem_range.mp ha
      rw [List.map_map]
      by_cases hca : c = a
      · rw [if_pos hca, ← ih a (r + 1) ha']
        congr 1
        apply List.map_congr_left
        intro w _
        simp [h, hca]
      · rw [if_neg hca]
        have e : ((words (p + 1) k).map ((fun w => h w c r) ∘ (a :: ·))).sum
            = ((words (p + 1) k).map (fun w => r * h w a 1)).sum := by
          congr 1
          apply List.map_congr_left
          intro w _
          simp [h, hca]
        rw [e, List.sum_map_mul_left, ih a 1 ha']
        ring
    show (((List.range (p + 1)).flatMap fun a => (words (p + 1) k).map (a :: ·)).map
      (fun w => h w c r)).sum = _
    rw [sum_flatMap, List.map_congr_left key, sum_one _ _ _ _ hc]
    simp only [ab]
    ring

theorem sum_const (q X : ℕ) : ((List.range q).map (fun _ => X)).sum = q * X := by
  simp

/-- The sum of the two coefficients satisfies the Chebyshev recurrence with t = p + 2. -/
theorem ab_U (p : ℕ) : ∀ k : ℕ,
    (((ab p k).1 + (ab p k).2 : ℕ) : ℤ) = scaledU ((p : ℤ) + 2) k ∧
    (((ab p (k + 1)).1 + (ab p (k + 1)).2 : ℕ) : ℤ) = scaledU ((p : ℤ) + 2) (k + 1) := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp [ab, scaledU]
    · simp [ab, scaledU]
      ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := ih.1
    have h2 := ih.2
    rw [scaledU, ← h1, ← h2]
    simp only [ab]
    push_cast
    ring

theorem main' : ∀ n : ℕ, 1 ≤ n → (markedWords n : ℤ) = (n : ℤ) * companion (n - 1) := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have key : ∀ a ∈ List.range (p + 1),
      (((words (p + 1) p).map (a :: ·)).map markings).sum = (ab p p).1 + (ab p p).2 := by
    intro a ha
    have ha' : a < p + 1 := List.mem_range.mp ha
    rw [List.map_map]
    have e : ((words (p + 1) p).map (markings ∘ (a :: ·))).sum
        = ((words (p + 1) p).map (fun w => h w a 1)).sum := by
      congr 1
      apply List.map_congr_left
      intro w _
      simp [markings_cons]
    rw [e, sum_h p p a 1 ha']
    ring
  have hm : markedWords (p + 1) = (p + 1) * ((ab p p).1 + (ab p p).2) := by
    show (((List.range (p + 1)).flatMap fun a => (words (p + 1) p).map (a :: ·)).map
      markings).sum = _
    rw [sum_flatMap, List.map_congr_left key, sum_const]
  have hU := (ab_U p p).1
  have hc : companion (p + 1 - 1) = scaledU ((p : ℤ) + 2) p := by
    simp [companion]
  rw [hm, hc, ← hU]
  push_cast
  ring

end OMA.P_oeis_a384162_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a384162_c2.main := OMA.P_oeis_a384162_c2.main'

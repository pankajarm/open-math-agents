import OMAStatements.S_oeis_a288665_c2
import Mathlib

-- Part (i) is the proof on upstream main (PR #192122 by @Lede-dev), with namespaces renamed.
namespace A288665C2

open OMA.S_oeis_a288665_c2

/-- Each block expands to a word: none is 00, some false is 0110, some true is 010. -/
def e : Option Bool → List Bool
  | none => [false, false]
  | some false => [false, true, true, false]
  | some true => [false, true, false]

/-- What one scan pass does to each block. -/
def s : Option Bool → List (Option Bool)
  | none => [some false]
  | some false => [some true, none]
  | some true => [none, none]

theorem h : ∀ l : List (Option Bool), scan (l.flatMap e) = (l.flatMap s).flatMap e ∧
    ((((l.flatMap s).flatMap s).flatMap s).flatMap e).length =
      ((l.flatMap s).flatMap e).length + 2 * (l.flatMap e).length
  | [] => ⟨rfl, rfl⟩
  | a :: l => by
    obtain ⟨hs, hl⟩ := h l
    rcases a with _ | (_ | _) <;> simp [e, s, scan, hs] at * <;> omega

def b : ℕ → List (Option Bool)
  | 0 => [none]
  | n + 1 => (b n).flatMap s

theorem w (n : ℕ) : word n = (b n).flatMap e := by
  induction n <;> simp_all [word, b, e, fun l => (h l).1]

theorem k : ∀ n, (word n).length = a288668 n
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    rw [a288668, ← k n, ← k (n + 1)]
    simp only [w]
    exact (h _).2

-- Part (ii).

theorem pre_flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α} (hp : l₁ <+: l₂) :
    l₁.flatMap f <+: l₂.flatMap f := by
  obtain ⟨t, rfl⟩ := hp
  exact ⟨t.flatMap f, by simp [List.flatMap_append]⟩

theorem b_pre (m : ℕ) : b (3 * m) <+: b (3 * (m + 1)) := by
  induction m with
  | zero => exact ⟨[none, some false], by decide⟩
  | succ m ih =>
    have e1 : 3 * (m + 1) = 3 * m + 3 := by ring
    have e2 : 3 * (m + 1 + 1) = 3 * (m + 1) + 3 := by ring
    rw [e2]
    rw [e1] at ih ⊢
    simp only [b]
    exact pre_flatMap s (pre_flatMap s (pre_flatMap s ih))

theorem word_pre (m : ℕ) : word (3 * m) <+: word (3 * (m + 1)) := by
  rw [w, w]; exact pre_flatMap e (b_pre m)

theorem word_pre_le {m n : ℕ} (hmn : m ≤ n) : word (3 * m) <+: word (3 * n) := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (word_pre _)

theorem a_ge : ∀ n, n + 2 ≤ a288668 n
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    have := a_ge n
    have := a_ge (n + 1)
    rw [a288668]; omega

theorem len_gt (i : ℕ) : i < (word (3 * i)).length := by
  rw [k]; have := a_ge (3 * i); omega

theorem agree {m n i : ℕ} (hi : i < (word (3 * m)).length) (hj : i < (word (3 * n)).length) :
    (word (3 * m))[i] = (word (3 * n))[i] := by
  rcases le_total m n with hmn | hmn
  · exact (word_pre_le hmn).getElem hi
  · exact ((word_pre_le hmn).getElem hj).symm

end A288665C2

open A288665C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288665_c2.main := by
  refine ⟨k, word_pre, ?_⟩
  refine ⟨fun i => (OMA.S_oeis_a288665_c2.word (3 * i))[i]'(len_gt i), ?_, ?_⟩
  · intro m i hi
    exact agree hi (len_gt i)
  · intro y hy
    funext i
    exact (hy i i (len_gt i)).symm

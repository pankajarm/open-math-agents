import OMAStatements.S_oeis_a239068_c2
import Mathlib

namespace A239068Proof
open OMA.S_oeis_a239068_c2

def R (x1 x2 x3 y1 y2 : ℕ) : Prop :=
    0 < x1 → 0 < y1 → y1 + y2 ≤ x1 + x2 + x3 → y2 ≤ x1 + x2 + x3 - (y1 + y2) →
    x1 + x2 + x3 - (y1 + y2) ≤ 10 →
    x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = y1 ^ 2 + y2 ^ 2 + (x1 + x2 + x3 - (y1 + y2)) ^ 2 →
    (x1 = y1 ∧ x2 = y2) ∨ (x1 + (x1 + x2 + x3 - (y1 + y2)) = x2 + y2 ∧ x2 + y2 = x3 + y1) ∨
    (x1 = 1 ∧ x2 = 6 ∧ x3 = 9 ∧ y1 = 3 ∧ y2 = 3) ∨ (x1 = 3 ∧ x2 = 3 ∧ x3 = 10 ∧ y1 = 1 ∧ y2 = 6) ∨
    (x1 = 1 ∧ x2 = 8 ∧ x3 = 8 ∧ y1 = 2 ∧ y2 = 5) ∨ (x1 = 2 ∧ x2 = 5 ∧ x3 = 10 ∧ y1 = 1 ∧ y2 = 8)

instance (x1 x2 x3 y1 y2 : ℕ) : Decidable (R x1 x2 x3 y1 y2) := by unfold R; infer_instance

def Q2 (x1 x2 x3 : ℕ) : Prop := ∀ y1 < 11, ∀ y2 < 11, y1 ≤ y2 → R x1 x2 x3 y1 y2

instance (x1 x2 x3 : ℕ) : Decidable (Q2 x1 x2 x3) := by unfold Q2; infer_instance

def Q (x1 x2 : ℕ) : Prop := x1 ≤ x2 → ∀ x3 < 11, x2 ≤ x3 → Q2 x1 x2 x3

instance (x1 x2 : ℕ) : Decidable (Q x1 x2) := by unfold Q; infer_instance

theorem search : ∀ x1 < 11, ∀ x2 < 11, Q x1 x2 := by
  decide +kernel

theorem len3 {x : List ℕ} (h : x.length = 3) : ∃ a b c, x = [a, b, c] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, rfl⟩

theorem len2 {x : List ℕ} (h : x.length = 2) : ∃ a b, x = [a, b] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at h
  exact ⟨a, b, rfl⟩

theorem deg1 (x y : List ℕ) (h : IsIdeal 1 x y) : IsSymmetric x y := by
  obtain ⟨hx, hy, -, -, -, -, -, hp⟩ := h
  obtain ⟨a, b, rfl⟩ := len2 hx
  obtain ⟨c, d, rfl⟩ := len2 hy
  have h1 := hp 1 le_rfl le_rfl
  simp [powsum] at h1
  unfold IsSymmetric
  simp only [List.length_cons, List.length_nil]
  norm_num
  intro i hi
  interval_cases i <;> simp <;> omega

theorem deg2 (x y : List ℕ) (h : IsIdeal 2 x y) (hns : ¬ IsSymmetric x y) (hb : ∀ a ∈ x ++ y, a ≤ 10) :
    (x = [1, 6, 9] ∧ y = [3, 3, 10]) ∨ (x = [3, 3, 10] ∧ y = [1, 6, 9]) ∨
      (x = [1, 8, 8] ∧ y = [2, 5, 10]) ∨ (x = [2, 5, 10] ∧ y = [1, 8, 8]) := by
  obtain ⟨hx, hy, hsx, hsy, hpx, hpy, hne, hp⟩ := h
  obtain ⟨x1, x2, x3, rfl⟩ := len3 hx
  obtain ⟨y1, y2, y3, rfl⟩ := len3 hy
  have h1 := hp 1 le_rfl (by norm_num)
  have h2 := hp 2 (by norm_num) le_rfl
  simp [powsum] at h1 h2
  simp at hsx hsy hpx hpy hb
  have hy3 : y3 = x1 + x2 + x3 - (y1 + y2) := by omega
  subst hy3
  have key := search x1 (by omega) x2 (by omega) (by omega) x3 (by omega) (by omega) y1 (by omega) y2 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by linarith)
  rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨a1, a2, a3, a4, a5⟩
  · exfalso; apply hne; subst e1; subst e2; simp only [List.cons.injEq, and_true, true_and]; omega
  · exfalso; apply hns
    unfold IsSymmetric
    simp only [List.length_cons, List.length_nil]
    norm_num
    intro i hi
    interval_cases i <;> simp <;> omega
  · subst a1 a2 a3 a4 a5; simp
  · subst a1 a2 a3 a4 a5; simp
  · subst a1 a2 a3 a4 a5; simp
  · subst a1 a2 a3 a4 a5; simp

theorem row_ok (x y : List ℕ) (hl : x.length = 3 ∧ y.length = 3) (hs : x.Pairwise (· ≤ ·) ∧ y.Pairwise (· ≤ ·))
    (hpos : (∀ a ∈ x, 0 < a) ∧ (∀ a ∈ y, 0 < a)) (hne : x ≠ y) (h1 : powsum x 1 = powsum y 1)
    (h2 : powsum x 2 = powsum y 2) : IsIdeal 2 x y := by
  refine ⟨hl.1, hl.2, hs.1, hs.2, hpos.1, hpos.2, hne, ?_⟩
  intro k hk1 hk2
  interval_cases k
  · exact h1
  · exact h2

end A239068Proof

open OMA.S_oeis_a239068_c2 A239068Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a239068_c2.main := by
  refine ⟨deg1, fun x y => ⟨fun h => deg2 x y h.1 h.2.1 h.2.2, ?_⟩⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    refine ⟨row_ok _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_, by decide⟩ <;>
    unfold IsSymmetric <;> decide

import OMAStatements.S_mo_264038_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_264038_c2

private theorem flipScore (F : ℝ → ℝ) (p q : Pt) :
    score F (reflZ p) (reflZ q) = score F p q := by
  unfold score reflZ
  dsimp
  rw [show (-p.1 - -q.1)^2 = (p.1-q.1)^2 by ring]

private theorem strip (F : ℝ → ℝ) (mono : StrictMono F)
    (x y z t : ℝ) (hy : 0 < y) (hz : 0 < z) :
    side F (x,y) (x,z) (t,1) (t,1) ↔ x^2 ≤ (x-t)^2 := by
  have ord (a : ℝ) (ha : 0 < a) :
      score F (x,a) (0,1) ≤ score F (x,a) (t,1) ↔ x^2 ≤ (x-t)^2 := by
    simp only [score, sub_zero, mul_one, mono.le_iff_le,
      div_le_div_iff_of_pos_right (show 0 < 2*a by positivity), add_le_add_iff_left,
      add_le_add_iff_right]
  constructor
  · intro h
    by_contra ne
    exact (not_lt.mpr h) (add_lt_add (lt_of_not_ge (fun b => ne ((ord y hy).mp b)))
      (lt_of_not_ge (fun b => ne ((ord z hz).mp b))))
  · exact fun h => add_le_add ((ord y hy).mpr h) ((ord z hz).mpr h)

theorem OMA.solution : type_of% @OMA.S_mo_264038_c2.main := by
  intro F mono O
  refine ⟨?_, ?_, ?_⟩
  · intro inv p q
    have send (p q : Pt) (h : region F O p q) : region F O (reflZ p) (reflZ q) := by
      refine ⟨h.1,h.2.1,?_⟩
      intro a b hab
      have r := h.2.2 _ _ (inv a b hab)
      have e : reflZ (0,1) = (0,1) := by simp [reflZ]
      have ra : reflZ (reflZ a) = a := by simp [reflZ]
      have rb : reflZ (reflZ b) = b := by simp [reflZ]
      unfold side at r ⊢
      rw [← e, flipScore, flipScore]
      rwa [← ra, ← rb, flipScore, flipScore]
    exact ⟨send p q, fun h => by simpa [reflZ] using send _ _ h⟩
  · intro swap p q
    have send (p q : Pt) (h : region F O p q) : region F O q p := by
      refine ⟨h.2.1,h.1,?_⟩
      intro a b hab
      unfold side
      rw [add_comm, add_comm (score F q a)]
      exact h.2.2 b a (swap a b hab)
    exact ⟨send p q,send q p⟩
  · intro x y z L hy hz hl
    have cut :
        (side F (x,y) (x,z) (L,1) (L,1) ∧ side F (x,y) (x,z) (-L,1) (-L,1)) ↔
          -L ≤ 2*x ∧ 2*x ≤ L := by
      rw [strip F mono x y z L hy hz, strip F mono x y z (-L) hy hz]
      constructor
      · rintro ⟨a,b⟩
        constructor
        · apply (mul_le_mul_iff_right₀ hl).mp
          nlinarith
        · apply (mul_le_mul_iff_right₀ hl).mp
          nlinarith
      · rintro ⟨a,b⟩
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left b hl.le]
        · nlinarith [mul_le_mul_of_nonneg_left a hl.le]
    exact ⟨cut, fun a b h => cut.mp ⟨h.2.2 _ _ a, h.2.2 _ _ b⟩⟩

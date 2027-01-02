import OMAStatements.S_mo_356848_c2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

open OMA.S_mo_356848_c2

variable {R T : Type} [Ring R] [AddCommGroup T] (t : Cyclic R T)

private lemma retractionTrace {X Y : Periodic R} (f : ChainMap X Y)
    (g : ChainMap Y X) (h : Retracts f g) :
    t.tr X.e (g.u * f.u) - t.tr X.o (g.v * f.v) = euler t X := by
  obtain ⟨s, r, h₁, h₂⟩ := h
  rw [h₁, h₂]
  simp only [map_add, euler]
  rw [t.cyc X.δ s, t.cyc r X.d]
  abel

private lemma sameTrace {X Y : Periodic R} (h : Equivalent X Y) :
    euler t X = euler t Y := by
  obtain ⟨f, g, hf, hg⟩ := h
  rw [← retractionTrace t f g hf, ← retractionTrace t g f hg]
  rw [t.cyc g.u f.u, t.cyc g.v f.v]

private lemma blockTrace {m n k : ℕ} (b : Blocks R m n k) :
    t.tr k 1 = t.tr m 1 + t.tr n 1 := by
  calc
    _ = t.tr k (b.i * b.p + b.j * b.q) := congrArg (t.tr k) b.total.symm
    _ = _ := by rw [map_add, t.cyc b.i b.p, t.cyc b.j b.q, b.pi, b.qj]

theorem OMA.solution : type_of% @OMA.S_mo_356848_c2.main := by
  intro R T _ _ t
  constructor
  · intro X Y h
    exact sameTrace t h
  · intro A B C D f h hDC
    obtain ⟨E, O, _, _⟩ := h
    rw [← sameTrace t hDC]
    unfold euler
    rw [blockTrace t E, blockTrace t O]
    abel

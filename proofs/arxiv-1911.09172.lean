import OMAStatements.S_arxiv_1911_09172
import Mathlib

def OMA.W285.S {n : ℕ} (p : ZMod n × ZMod n) : ZMod n × ZMod n := (p.1 + p.2, p.1)

theorem OMA.W285.iterS (n m : ℕ) (k : ℕ) :
    (@OMA.W285.S n)^[k] (0, (m : ZMod n)) =
      ((m : ZMod n) * (Nat.fib k : ZMod n), (m : ZMod n) * (Nat.fib (k + 1) : ZMod n) -
        (m : ZMod n) * (Nat.fib k : ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [OMA.W285.S, Prod.mk.injEq]
    rw [show k + 1 + 1 = k + 2 by ring, Nat.fib_add_two]
    push_cast
    constructor <;> ring

theorem OMA.W285.periodic_iff (n : ℕ) (k : ℕ) (p : ZMod n × ZMod n) :
    Function.IsPeriodicPt (@OMA.S_arxiv_1911_09172.rotationMap n) k p ↔
      Function.IsPeriodicPt (@OMA.W285.S n) k p := by
  have h1 : Function.LeftInverse (@OMA.W285.S n) (@OMA.S_arxiv_1911_09172.rotationMap n) := by
    intro x; simp [OMA.W285.S, OMA.S_arxiv_1911_09172.rotationMap]
  have h2 : Function.LeftInverse (@OMA.S_arxiv_1911_09172.rotationMap n) (@OMA.W285.S n) := by
    intro x; simp [OMA.W285.S, OMA.S_arxiv_1911_09172.rotationMap]
  constructor
  · intro h
    have := (h1.iterate k) p
    unfold Function.IsPeriodicPt Function.IsFixedPt at h ⊢
    rw [h] at this
    exact this
  · intro h
    have := (h2.iterate k) p
    unfold Function.IsPeriodicPt Function.IsFixedPt at h ⊢
    rw [h] at this
    exact this

theorem OMA.W285.fib_iff (n k : ℕ) :
    (∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n)) ↔
      ((Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0; simpa using this
    · have := h 1; rw [add_comm] at this; simpa using this
  · rintro ⟨h0, h1⟩
    have key : ∀ j, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n) ∧
        (Nat.fib (j + 1 + k) : ZMod n) = (Nat.fib (j + 1) : ZMod n) := by
      intro j
      induction j with
      | zero => simp [h0, add_comm 1 k, h1]
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        rw [show j + 1 + 1 + k = (j + k) + 2 by ring, Nat.fib_add_two, Nat.fib_add_two]
        push_cast
        rw [ih.1, show j + k + 1 = j + 1 + k by ring, ih.2]
    exact fun j => (key j).1

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (@OMA.S_arxiv_1911_09172.rotationMap n) := by
      intro x y hxy
      have := congrArg (@OMA.W285.S n) hxy
      simpa [OMA.W285.S, OMA.S_arxiv_1911_09172.rotationMap] using this
    exact Function.mem_periodicPts.mp (hinj.mem_periodicPts _)
  · intro hc k
    rw [OMA.W285.periodic_iff, OMA.W285.fib_iff]
    have hu : IsUnit (m : ZMod n) := (ZMod.unitOfCoprime m hc).isUnit
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [OMA.W285.iterS, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb⟩
      have h0 : (Nat.fib k : ZMod n) = 0 := (hu.mul_right_eq_zero).mp ha
      refine ⟨h0, ?_⟩
      rw [h0, mul_zero, sub_zero] at hb
      apply hu.mul_left_cancel
      rw [hb, mul_one]
    · rintro ⟨h0, h1⟩
      rw [h0, h1]
      simp


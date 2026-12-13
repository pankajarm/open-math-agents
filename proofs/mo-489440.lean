import OMAStatements.S_mo_489440
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1A

open OMA.S_mo_489440

theorem bAll_eq (g : ℕ → ℕ → ℕ) :
    bAll g = fun x (n : ℕ) => n.rec (motive := fun _ => ℕ) ((fun _ => 0) x)
      fun n IH => (fun (a : ℕ) (p : ℕ × ℕ) => p.2 + g a p.1) x (n, IH) := by
  funext x n
  induction n with
  | zero => rfl
  | succ n ih => simp only [bAll] at *; rw [ih]

theorem bEx_eq (g : ℕ → ℕ → ℕ) :
    bEx g = fun x (n : ℕ) => n.rec (motive := fun _ => ℕ) ((fun _ => 1) x)
      fun n IH => (fun (a : ℕ) (p : ℕ × ℕ) => p.2 * g a p.1) x (n, IH) := by
  funext x n
  induction n with
  | zero => rfl
  | succ n ih => simp only [bEx] at *; rw [ih]

theorem bAll_iff (g : ℕ → ℕ → ℕ) (x n : ℕ) : bAll g x n = 0 ↔ ∀ i < n, g x i = 0 := by
  induction n with
  | zero => simp [bAll]
  | succ n ih =>
    simp only [bAll, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · subst h; exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

theorem bEx_iff (g : ℕ → ℕ → ℕ) (x n : ℕ) : bEx g x n = 0 ↔ ∃ i < n, g x i = 0 := by
  induction n with
  | zero => simp [bEx]
  | succ n ih =>
    simp only [bEx, Nat.mul_eq_zero, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
      · exact Or.inl ⟨i, h', h⟩
      · subst h'; exact Or.inr h

theorem sol : type_of% @OMA.S_mo_489440.main := by
  refine ⟨fun g hg => ⟨?_, ?_, bAll_iff g, bEx_iff g⟩, fun g hg => ?_⟩
  · rw [bAll_eq]
    exact Primrec.nat_rec (g := fun (a : ℕ) (p : ℕ × ℕ) => p.2 + g a p.1) (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
  · rw [bEx_eq]
    exact Primrec.nat_rec (g := fun (a : ℕ) (p : ℕ × ℕ) => p.2 * g a p.1) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
  · refine ⟨fun n => g n.unpair.1 n.unpair.2,
      hg.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair), ?_⟩
    constructor
    · intro h n; exact h _ _
    · intro h x y
      have := h (Nat.pair x y)
      simpa [Nat.unpair_pair] using this

end OMA.X200w1A

theorem OMA.solution : type_of% @OMA.S_mo_489440.main := OMA.X200w1A.sol

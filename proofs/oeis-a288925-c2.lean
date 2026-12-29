import OMAStatements.S_oeis_a288925_c2

/-!
Proof outline. Five blocks of letters are used: A = 00, B = 1000, C = 011000, D = 01000,
E = 11000. One pass of the mapping sends a word that begins with a block to the image of the
block followed by the pass on the rest, and the images are A -> B, B -> A C, C -> D E,
D -> A A E, E -> B E. So every iterate is a product of blocks, the n-th iterate being the n-fold
image of the single block A. The lengths of the n-fold images of the five blocks satisfy a
linear system, from which the recurrence of order five follows by elimination.
-/

namespace OMA.P_oeis_a288925_c2

open OMA.S_oeis_a288925_c2

inductive Blk
  | A | B | C | D | E

open Blk

def chars : Blk → List Bool
  | A => [false, false]
  | B => [true, false, false, false]
  | C => [false, true, true, false, false, false]
  | D => [false, true, false, false, false]
  | E => [true, true, false, false, false]

def img : Blk → List Blk
  | A => [B]
  | B => [A, C]
  | C => [D, E]
  | D => [A, A, E]
  | E => [B, E]

def flat (l : List Blk) : List Bool := l.flatMap chars

def sub (l : List Blk) : List Blk := l.flatMap img

theorem flat_append (l m : List Blk) : flat (l ++ m) = flat l ++ flat m := by
  simp [flat]

theorem step_blk (b : Blk) (r : List Bool) :
    step (chars b ++ r) = flat (img b) ++ step r := by
  cases b <;> simp [chars, img, flat, step]

theorem step_flat (l : List Blk) : step (flat l) = flat (sub l) := by
  induction l with
  | nil => simp [flat, sub, step]
  | cons b t ih =>
    have h1 : flat (b :: t) = chars b ++ flat t := by simp [flat]
    have h2 : sub (b :: t) = img b ++ sub t := by simp [sub]
    rw [h1, h2, step_blk, ih, flat_append]

theorem sub_append (l m : List Blk) : sub (l ++ m) = sub l ++ sub m := by
  simp [sub]

theorem iter_append (n : ℕ) (l m : List Blk) :
    sub^[n] (l ++ m) = sub^[n] l ++ sub^[n] m := by
  induction n generalizing l m with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, sub_append, ih]

theorem w_eq (n : ℕ) : w n = flat (sub^[n] [A]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show step (w n) = _
    rw [ih, step_flat]

/-- Number of letters of the n-fold image of a block. -/
def len (n : ℕ) (b : Blk) : ℤ := ((flat (sub^[n] [b])).length : ℤ)

theorem len_list (n : ℕ) (b : Blk) (l : List Blk) :
    ((flat (sub^[n] (b :: l))).length : ℤ) = len n b + ((flat (sub^[n] l)).length : ℤ) := by
  have h : b :: l = [b] ++ l := rfl
  rw [h, iter_append, flat_append, List.length_append]
  push_cast
  rfl

theorem len_nil (n : ℕ) : ((flat (sub^[n] ([] : List Blk))).length : ℤ) = 0 := by
  have h : sub^[n] ([] : List Blk) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact ih
  rw [h]; rfl

theorem len_succ (n : ℕ) (b : Blk) :
    len (n + 1) b = ((flat (sub^[n] (img b))).length : ℤ) := by
  unfold len
  rw [Function.iterate_succ_apply]
  have h : sub [b] = img b := by simp [sub]
  rw [h]

theorem lA (n : ℕ) : len (n + 1) A = len n B := by
  rw [len_succ]; show ((flat (sub^[n] [B])).length : ℤ) = _; rfl

theorem lB (n : ℕ) : len (n + 1) B = len n A + len n C := by
  rw [len_succ]; show ((flat (sub^[n] [A, C])).length : ℤ) = _
  rw [len_list]; rfl

theorem lC (n : ℕ) : len (n + 1) C = len n D + len n E := by
  rw [len_succ]; show ((flat (sub^[n] [D, E])).length : ℤ) = _
  rw [len_list]; rfl

theorem lD (n : ℕ) : len (n + 1) D = len n A + (len n A + len n E) := by
  rw [len_succ]; show ((flat (sub^[n] [A, A, E])).length : ℤ) = _
  rw [len_list, len_list]; rfl

theorem lE (n : ℕ) : len (n + 1) E = len n B + len n E := by
  rw [len_succ]; show ((flat (sub^[n] [B, E])).length : ℤ) = _
  rw [len_list]; rfl

theorem rec5 (n : ℕ) :
    len (n + 5) A = len (n + 4) A + len (n + 3) A + 3 * len (n + 1) A - 2 * len n A := by
  have a0 := lA n
  have a1 := lA (n + 1)
  have a2 := lA (n + 2)
  have a3 := lA (n + 3)
  have a4 := lA (n + 4)
  have b0 := lB n
  have b1 := lB (n + 1)
  have b2 := lB (n + 2)
  have b3 := lB (n + 3)
  have c0 := lC n
  have c1 := lC (n + 1)
  have c2 := lC (n + 2)
  have d0 := lD n
  have d1 := lD (n + 1)
  have e0 := lE n
  have e1 := lE (n + 1)
  have e2 := lE (n + 2)
  have e3 := lE (n + 3)
  linarith

theorem l0 : len 0 A = 2 := rfl
theorem l1 : len 1 A = 4 := by decide
theorem l2 : len 2 A = 8 := by decide
theorem l3 : len 3 A = 14 := by decide
theorem l4 : len 4 A = 26 := by decide

theorem a_len : ∀ n : ℕ, a n = len n A
  | 0 => by rw [l0]; rfl
  | 1 => by rw [l1]; rfl
  | 2 => by rw [l2]; rfl
  | 3 => by rw [l3]; rfl
  | 4 => by rw [l4]; rfl
  | n + 5 => by
    have h : a (n + 5) = a (n + 4) + a (n + 3) + 3 * a (n + 1) - 2 * a n := by
      rw [a]
    rw [h, rec5, a_len (n + 4), a_len (n + 3), a_len (n + 1), a_len n]

theorem main' : ∀ n : ℕ, a n = ((w n).length : ℤ) := by
  intro n
  rw [a_len, w_eq]
  rfl

end OMA.P_oeis_a288925_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a288925_c2.main := OMA.P_oeis_a288925_c2.main'

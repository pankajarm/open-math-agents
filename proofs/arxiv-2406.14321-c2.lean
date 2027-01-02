import OMAStatements.S_arxiv_2406_14321_c2
import Mathlib.Init

open OMA.S_arxiv_2406_14321_c2

private theorem addDiff (n : Nat) (f g : Nat → Int) (x : Nat) :
    delta n (fun t => f t + g t) x = delta n f x + delta n g x := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [delta]
    rw [← ih]
    have h : (fun t : Nat => f (t+1) + g (t+1) - (f t + g t)) =
        (fun t => (f (t+1) - f t) + (g (t+1) - g t)) := by funext t; omega
    rw [h]

private theorem mulDiff (n : Nat) (a : Int) (f : Nat → Int) (x : Nat) :
    delta n (fun t => a * f t) x = a * delta n f x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [delta, ← Int.mul_sub]
    exact ih _

private theorem zeroDiff (n x : Nat) : delta n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [delta, Int.sub_self] using ih

private theorem addConv (f g h : Nat → Int) (n : Nat) :
    conv f (fun k => g k + h k) n = conv f g n + conv f h n := by
  induction n generalizing g h with
  | zero => exact Int.mul_add _ _ _
  | succ n ih =>
    simp only [conv, Int.mul_add]
    rw [ih (fun k => g (k+1)) (fun k => h (k+1))]
    omega

variable {P : Nat → Nat → Int}

private theorem leftStep (h : Pascal P) (x : Nat) (f : Nat → Int) (n : Nat) :
    conv (P (x+1)) f (n+1) = conv (P x) f (n+1) + conv (P (x+1)) f n := by
  induction n generalizing f with
  | zero =>
    simp only [conv, h.2.2, h.1, Int.add_mul, Int.one_mul]
    omega
  | succ n ih =>
    have e := ih (fun i => f (i+1))
    simp only [conv, h.2.2 x (n+1), Int.add_mul] at e ⊢
    omega

private theorem rightStep (h : Pascal P) (x : Nat) (f : Nat → Int) (n : Nat) :
    conv f (P (x+1)) (n+1) = conv f (P x) (n+1) + conv f (P (x+1)) n := by
  have e : (fun i => P (x+1) (i+1)) = (fun i => P x (i+1) + P (x+1) i) :=
    funext (h.2.2 x)
  simp only [conv, h.1, e]
  rw [
      addConv f (fun i => P x (i+1)) (P (x+1)), Int.add_assoc]

private theorem pairs (h : Pascal P) (n a b : Nat) :
    delta n (fun x => conv (P (a+x)) (P (b+x)) n) 0 = 2^n := by
  induction n generalizing a b with
  | zero => simp [delta, conv, h.1]
  | succ n ih =>
    have e : (fun x => conv (P (a+(x+1))) (P (b+(x+1))) (n+1) -
        conv (P (a+x)) (P (b+x)) (n+1)) =
        (fun x => conv (P (a+1+x)) (P (b+1+x)) n + conv (P (a+x)) (P (b+1+x)) n) := by
      funext x
      rw [← Nat.add_assoc a x 1, ← Nat.add_assoc b x 1, show a+1+x = a+x+1 by omega, show b+1+x = b+x+1 by omega]
      have u := leftStep h (a+x) (P (b+x+1)) n
      have v := rightStep h (b+x) (P (a+x)) n
      omega
    rw [delta, e, addDiff, ih, ih, Int.pow_succ]
    omega

private theorem reducePart (h : Pascal P) (n k a : Nat) :
    delta (n+1) (fun x => P (a+x) (k+1)) 0 =
      delta n (fun x => P (a+1+x) k) 0 := by
  have e : (fun x => P (a+(x+1)) (k+1) - P (a+x) (k+1)) =
      (fun x => P (a+1+x) k) := by
    funext x
    rw [← Nat.add_assoc a x 1, show a+1+x = a+x+1 by omega]
    have p := h.2.2 (a+x) k
    omega
  rw [delta, e]

private theorem singlePart (h : Pascal P) (n a : Nat) :
    delta n (fun x => P (a+x) (n+1)) 0 = (a : Int) + n - 1 := by
  induction n generalizing a with
  | zero => simp [delta, h.2.1]
  | succ n ih =>
    rw [reducePart h, ih]
    omega

private theorem low (h : Pascal P) (n k a : Nat) (hk : k < n) :
    delta n (fun x => P (a+x) k) 0 = 0 := by
  induction n generalizing k a with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp only [delta, h.1, Int.sub_self, zeroDiff]
    | succ k =>
      rw [reducePart h]
      exact ih _ _ (by omega)

private theorem eraseLow (h : Pascal P) (n : Nat) {R : Nat → Int} (hr : Lower P n R) :
    delta n R 0 = 0 := by
  induction hr with
  | term k hk => simpa only [Nat.zero_add] using low h n k 0 hk
  | plus _ _ a b => rw [addDiff, a, b, Int.zero_add]
  | scale c _ ih => rw [mulDiff, ih, Int.mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14321_c2.main := by
  intro n P M R _ h hr decomp
  have p : delta n (fun x => P x (n+1)) 0 = (n : Int) - 1 := by
    simpa using singlePart h n 0
  have q : delta n (fun x => conv (P x) (P x) n) 0 = 2^n := by
    simpa using pairs h n 0 0
  have e : delta n (fun x => 2 * M x) 0 =
      delta n (fun x => 2 * P x (n+1) + conv (P x) (P x) n + R x) 0 :=
    congrArg (fun f => delta n f 0) (funext decomp)
  rw [mulDiff, addDiff, addDiff, mulDiff, p, q, eraseLow h n hr] at e
  rw [Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

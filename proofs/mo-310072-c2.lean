import OMAStatements.S_mo_310072_c2
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_310072_c2

variable {G : Type} [Group G] {n : Nat} {L : State → Nat → Fin 3 → G}

private def clearFirst (s : State) (k : Nat) : State := fun j => if j < k then 0 else s j

private def path (L : State → Nat → Fin 3 → G) (s : State) : Nat → G
  | 0 => 1
  | k+1 => path L s k * L (clearFirst s k) k 0

private theorem early (s : State) (k i : Nat) (x : Fin 3) (h : i < k) :
    clearFirst (setAt s i x) k = clearFirst s k := by
  funext j
  unfold clearFirst setAt
  grind

private theorem late (s : State) (k i : Nat) (x : Fin 3) (h : k ≤ i) :
    clearFirst (setAt s i x) k = setAt (clearFirst s k) i x := by
  funext j
  unfold clearFirst setAt
  grind

private theorem succClear (s : State) (k : Nat) :
    clearFirst s (k+1) = setAt (clearFirst s k) k 0 := by
  funext j
  unfold clearFirst setAt
  grind

private theorem commute (h : laws n L) (s : State) (i : Nat) (x : Fin 3) (hi : i < n)
    (k : Nat) (hk : k ≤ i) :
    L s i x * path L (setAt s i x) k = path L s k * L (clearFirst s k) i x := by
  induction k with
  | zero =>
    have hz : clearFirst s 0 = s := by funext j; simp [clearFirst]
    simp [path,hz]
  | succ k ih =>
    rw [path,path,← mul_assoc,ih (by omega),late s k i x (by omega),
      mul_assoc,h.2.2 _ i k x 0 hi (by omega) (by omega),succClear,mul_assoc]

private theorem cancel (h : laws n L) (s : State) (i : Nat) (x : Fin 3) (hi : i < n)
    (k : Nat) (hk : i < k) : L s i x * path L (setAt s i x) k = path L s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [path,path,← mul_assoc]
    by_cases he : i = k
    · subst k
      rw [commute h s i x hi i (by omega),late s i i x (by omega),mul_assoc,h.2.1 _ i x 0 hi]
    · rw [ih (by omega),early s k i x (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_310072_c2.main := by
  intro G _ n L h s t ht hc
  have he : product L s t * path L (walk s t) n = path L s n := by
    clear hc
    induction t generalizing s with
    | nil => simp [product,walk]
    | cons e t ih =>
      obtain ⟨i,x⟩ := e
      have hi : i < n := ht (i,x) (by simp)
      rw [walk,product,mul_assoc,ih _ (fun e he => ht e (List.mem_cons_of_mem _ he))]
      exact cancel h s i x hi n hi
  rw [hc] at he
  exact mul_right_cancel (he.trans (one_mul _).symm)

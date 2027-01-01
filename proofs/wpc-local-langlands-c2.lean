import OMAStatements.S_wpc_local_langlands_c2
import Mathlib.Tactic.Ring

open OMA.S_wpc_local_langlands_c2

variable {K : Type} [Field K]

private lemma symmetric {l m : List K} (p : l.Perm m) : ∀ k, den l k = den m k := by
  induction p with
  | nil => exact fun _ => rfl
  | cons x h ih =>
    intro k
    cases k with
    | zero => exact ih 0
    | succ k => simp only [den,ih]
  | swap x y l =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      cases k <;> simp only [den] <;> ring
  | trans h g ih ij => exact fun k => (ih k).trans (ij k)

private lemma high (l : List K) : ∀ k, l.length < k → den l k = 0 := by
  induction l with
  | nil => intro k h; cases k with
    | zero => simp at h
    | succ => rfl
  | cons a l ih =>
    intro k h
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => rw [den,ih k (by omega),ih (k+1) (by omega),mul_zero,sub_zero]

private def horner (x : K) (f : Nat → K) : Nat → K
  | 0 => f 0
  | d+1 => x * horner x f d + f (d+1)

private lemma step (x a : K) (l : List K) (d : Nat) :
    horner x (den (a :: l)) (d+1) =
      (x-a)*horner x (den l) d + den l (d+1) := by
  induction d with
  | zero => simp only [horner,den]; ring
  | succ d ih =>
    rw [horner, ih, den, show horner x (den l) (d+1) = x * horner x (den l) d + den l (d+1) from rfl]
    ring

private lemma root (x : K) (l : List K) :
    horner x (den l) l.length = 0 ↔ x ∈ l := by
  induction l with
  | nil => simp [horner,den]
  | cons a l ih =>
    rw [List.length_cons, step, high l _ (Nat.lt_succ_self _), add_zero,
      mul_eq_zero, sub_eq_zero, ih,List.mem_cons]

private lemma recover (l m : List K) (len : l.length = m.length)
    (eq : ∀ k, den l k = den m k) : l.Perm m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact List.Perm.nil
    | cons => simp at len
  | cons a l ih =>
    have ha := (root a (a::l)).mpr (List.mem_cons_self ..)
    rw [len, funext eq] at ha
    obtain ⟨s,t,rfl⟩ := List.append_of_mem ((root a m).mp ha)
    have move : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    have len' : l.length = (s ++ t).length := by
      have h := len.trans move.length_eq
      simpa using h
    have prod (k) := (eq k).trans (symmetric move k)
    have cancel (k) : den l k = den (s ++ t) k := by
      induction k with
      | zero => exact prod 0
      | succ k hk =>
        have h := prod (k+1)
        simp only [den] at h
        rw [hk] at h
        exact sub_left_inj.mp h
    exact (List.Perm.cons a (ih _ len' cancel)).trans move.symm

theorem OMA.solution : type_of% @OMA.S_wpc_local_langlands_c2.main := by
  intro K _ l m len
  constructor
  · intro h
    apply recover l m len
    intro k
    by_cases small : k ≤ l.length
    · exact h k small
    · rw [high l _ (by omega),high m _ (by omega)]
  · exact fun p k _ => symmetric p k

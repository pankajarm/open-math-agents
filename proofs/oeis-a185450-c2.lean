import OMAStatements.S_oeis_a185450_c2
import Mathlib.Init

open OMA.S_oeis_a185450_c2

private theorem scaleStep (n : Nat) (x : Int) : step (n+1) (5*x) = 5*step n x := by
  have h : (5:Int)^n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ]
      omega
  unfold step
  rw [Int.pow_succ]
  split <;> split <;> omega

private theorem liftCycle (n : Nat) (r : Int) (h : cycle n r) : cycle (n+1) (5*r) := by
  have lift (t : Nat) (x : Int) (hc : closes n r t x = true) :
      closes (n+1) (5*r) t (5*x) = true := by
    induction t generalizing x with
    | zero =>
      simp only [closes,beq_iff_eq] at hc ⊢
      rw [hc]
    | succ t ih =>
      simp only [closes,Bool.and_eq_true,decide_eq_true_eq] at hc ⊢
      rw [scaleStep]
      exact ⟨by omega,ih _ hc.2⟩
  obtain ⟨t,ht,hc⟩ := h
  exact ⟨t,ht,lift t r hc⟩

private def seeds : Nat → List (Int × Nat)
  | 0 => [(-136,11),(-10,3),(-1,1),(0,1),(1,2)]
  | 1 => [(1,3),(19,5),(23,5),(187,27),(347,27)]
  | 2 => [(-3004,34),(7,16),(17,8)]
  | 3 => [(1,7),(47,33),(143,33),(899,118)]
  | 4 => [(29,101),(569,33)]
  | 5 => [(71,134),(1163,165)]
  | 6 => [(227,433),(479,433)]
  | _+7 => []

private def certified (n : Nat) : Bool :=
  (seeds n).all fun q => decide (0 < q.2) && closes n q.1 q.2 q.1

private theorem cert (n : Nat) : certified n = true := by
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | _+7 => rfl

private def reps : Nat → List Int
  | 0 => (seeds 0).map Prod.fst
  | n+1 => (reps n).map (fun x => 5*x) ++ (seeds (n+1)).map Prod.fst

private theorem fresh (n : Nat) (x : Int) (h : x ∈ (seeds n).map Prod.fst) :
    cycle n x := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have hc := cert n
  unfold certified at hc
  have := List.all_eq_true.mp hc q hq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at this
  exact ⟨q.2,this⟩

private theorem valid (n : Nat) (x : Int) (h : x ∈ reps n) : cycle n x := by
  induction n generalizing x with
  | zero => exact fresh _ _ h
  | succ n ih =>
    rw [reps] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact liftCycle _ _ (ih y hy)
    · exact fresh _ _ h

private theorem verify (n m : Nat) (h : (reps n).Nodup ∧ (reps n).length = m) :
    atLeast n m := ⟨reps n,h.1,h.2,valid n⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a185450_c2.main := by
  refine ⟨liftCycle,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply verify; decide +kernel

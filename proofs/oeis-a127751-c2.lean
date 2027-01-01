import OMAStatements.S_oeis_a127751_c2
import Mathlib.Init

open OMA.S_oeis_a127751_c2

private def cumulative (f : Nat → Int) (n : Nat) : Int :=
  if n = 0 then 0 else
    cumulative f (n/2) + (3*((n-1:Nat):Int)+1) * f (n-1)
termination_by n
decreasing_by omega

private theorem step (f : Nat → Int) (n : Nat) :
    cumulative f (n+1) = cumulative f ((n+1)/2) + (3*(n:Int)+1) * f n := by
  rw [cumulative]
  simp

private theorem uniquePref (f y : Nat → Int) (h : solves f y) (n : Nat) :
    pref y n = cumulative f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [pref,cumulative]; simp
    | succ n =>
      rw [step,← ih _ (show (n+1)/2 < n+1 by omega)]
      have := h n
      omega

private theorem evenVal (y : Nat → Int) (h : solves (fun _ => 1) y) (k : Nat) :
    y (2*k) = if k = 0 then 1 else 3 := by
  split
  next hk =>
    subst k
    have he := h 0
    simp [pref] at he
    exact he
  next hk =>
    have h₁ := h (2*k)
    have h₂ := h (2*k-1)
    rw [pref,show (2*k+1)/2 = k by omega, Int.mul_one] at h₁
    rw [show 2*k-1+1 = 2*k by omega,show 2*k/2 = k by omega, Int.mul_one] at h₂
    omega

private theorem oddVal (y : Nat → Int) (h : solves (fun _ => 1) y) (k : Nat) :
    y (2*k+1) = 3+y k := by
  have h₁ := h (2*k+1)
  have h₂ := h (2*k)
  rw [pref,show (2*k+1+1)/2 = k+1 by omega,show pref y (k+1) = pref y k + y k by rfl, Int.mul_one] at h₁
  rw [show (2*k+1)/2 = k by omega,Int.mul_one] at h₂
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a127751_c2.main := by
  constructor
  · intro f
    let y := fun n => cumulative f (n+1)-cumulative f n
    have hy : ∀ n, pref y n = cumulative f n := by
      intro n
      induction n with
      | zero => rw [pref,cumulative]; simp
      | succ n ih =>
        rw [pref,ih]
        unfold y
        omega
    refine ⟨y,?_,?_⟩
    · intro n
      rw [hy,hy,step]
      omega
    · intro z hz
      funext n
      have h₁ := uniquePref f z hz (n+1)
      have h₂ := uniquePref f z hz n
      rw [pref] at h₁
      unfold y
      omega
  · intro y h r k
    induction r with
    | zero =>
      intro n hn
      rw [Nat.pow_zero,Nat.one_mul] at hn
      rw [show n = 2*k by omega,evenVal y h]
      simp
    | succ r ih =>
      intro n hn
      let t := 2^r * (2*k+1)
      have ht : 0 < t := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      have he : n+1 = t*2 := by
        rw [hn,Nat.pow_succ]
        unfold t
        rw [Nat.mul_right_comm]
      rw [show n = 2*(t-1)+1 by omega,oddVal y h,ih (t-1) (by change t-1+1 = t; omega)]
      omega

import OMAStatements.S_mo_146002_c2
import Mathlib.Init

open OMA.S_mo_146002_c2

private theorem spikes (n : Nat) (j : Int) : weighted n j =
    (if j = -(n:Int) then 1 else 0) - (if j = (n:Int)+2 then 1 else 0) := by
  unfold weighted coeff
  repeat' split
  all_goals omega

private theorem ends (f : Nat → Int) (n : Nat)
    (h : ∀ i, 0 < i → i ≤ n → f i = 0) : total f (n+1) = f 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih (fun i hi hj => h i hi (by omega)),h (n+1) (by omega) (by omega)]
    omega

private theorem pairFormula (m n : Nat) : pair m n = if m = n then 2 else 0 := by
  let f := fun i : Nat => weighted m ((i:Int)-m) * weighted n ((i:Int)-m)
  have h (i : Nat) (lo : 0 < i) (hi : i ≤ 2*m+1) : f i = 0 := by
    have h1 : (i:Int)-m ≠ -(m:Int) := by omega
    have h2 : (i:Int)-m ≠ (m:Int)+2 := by omega
    have hz : weighted m ((i:Int)-m) = 0 := by
      rw [spikes,if_neg h1,if_neg h2]
      rfl
    simp only [f,hz,Int.zero_mul]
  change total f (2*m+2) + f (2*m+2) = _
  rw [ends f (2*m+1) h]
  have hp : ((2*m+2 : Nat) : Int)-m = (m:Int)+2 := by omega
  have h1 : -(m:Int) ≠ (n:Int)+2 := by omega
  have h2 : (m:Int)+2 ≠ -(n:Int) := by omega
  have h3 : -(m:Int) ≠ (m:Int)+2 := by omega
  have h4 : (m:Int)+2 ≠ -(m:Int) := by omega
  by_cases he : m = n
  · subst n
    simp only [f,hp,Int.natCast_zero,Int.zero_sub,spikes,if_neg h3,if_neg h4,if_true]
    decide
  · have h5 : -(m:Int) ≠ -(n:Int) := by omega
    have h6 : (m:Int)+2 ≠ (n:Int)+2 := by omega
    simp only [f,hp,Int.natCast_zero,Int.zero_sub,spikes,if_neg h1,if_neg h2,
      if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg he,if_true]
    decide

theorem OMA.solution : type_of% @OMA.S_mo_146002_c2.main := by
  refine ⟨spikes,pairFormula,?_⟩
  intro u
  induction u with
  | nil =>
    intro v h
    cases v <;> simp_all [tensor]
  | cons m u ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons n v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [tensor,pairFormula,ih v h]
      by_cases e : m=n <;> by_cases f : u=v <;> simp [e,f,Int.pow_succ,Int.mul_comm]

import OMAStatements.S_oeis_a356799_c2
import Mathlib.Init

open OMA.S_oeis_a356799_c2


private theorem recover (k : Nat) (p : Point) (hp : inside k p) :
    label k p / k = p.x/p.d ∧ label k p % k = p.y/p.d := by
  have hy := (Nat.div_lt_iff_lt_mul hp.1).mpr hp.2.2.1
  have h : label k p / k = p.x/p.d := by
    apply Nat.div_eq_of_lt_le
    · unfold label
      rw [Nat.mul_comm (p.x/p.d)]
      exact Nat.le_add_right _ _
    · unfold label
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (p.x/p.d)]
      omega
  have eq := Nat.div_add_mod (label k p) k
  rw [h] at eq
  unfold label at eq
  exact ⟨h,Nat.add_left_cancel eq⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a356799_c2.main := by
  intro k hk
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [← Nat.div_lt_iff_lt_mul hk, (recover k p hp).1]
    exact (Nat.div_lt_iff_lt_mul hp.1).mpr hp.2.1
  · intro p q hp hq
    have side (i : Nat) (hi : i ≤ k) (h : same k p q) :=
      h i hi
    constructor
    · intro h
      have cut (i : Nat) (hi : i ≤ k) :
          (p.x/p.d < i ↔ q.x/q.d < i) ∧ (p.y/p.d < i ↔ q.y/q.d < i) := by
        simp only [Nat.div_lt_iff_lt_mul hp.1, Nat.div_lt_iff_lt_mul hq.1]
        exact side i hi h
      have a := (Nat.div_lt_iff_lt_mul hp.1).mpr hp.2.1
      have b := (Nat.div_lt_iff_lt_mul hq.1).mpr hq.2.1
      have c := (Nat.div_lt_iff_lt_mul hp.1).mpr hp.2.2.1
      have d := (Nat.div_lt_iff_lt_mul hq.1).mpr hq.2.2.1
      have x := (cut _ (Nat.le_of_lt a)).1
      have u := (cut _ (Nat.le_of_lt b)).1
      have y := (cut _ (Nat.le_of_lt c)).2
      have v := (cut _ (Nat.le_of_lt d)).2
      unfold label
      rw [show p.x/p.d=q.x/q.d by omega,show p.y/p.d=q.y/q.d by omega]
    · intro eq i _
      have e := recover k p hp
      rw [eq,(recover k q hq).1,(recover k q hq).2] at e
      simp only [← Nat.div_lt_iff_lt_mul hp.1, ← Nat.div_lt_iff_lt_mul hq.1,e.1,e.2, and_self]
  · intro n hn
    have hx := (Nat.div_lt_iff_lt_mul hk).mpr hn
    have hy := Nat.mod_lt n hk
    refine ⟨⟨2*(n/k)+1,2*(n%k)+1,2⟩, ?_, ?_⟩
    · unfold inside
      dsimp
      omega
    · unfold label
      dsimp
      rw [show (2*(n/k)+1)/2=n/k by omega,show (2*(n%k)+1)/2=n%k by omega]
      exact Nat.div_add_mod n k

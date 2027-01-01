import OMAStatements.S_oeis_a395754_c2
import Mathlib.Init

open OMA.S_oeis_a395754_c2

private theorem memCand (k m : Nat) : k ∈ candidates m ↔
    k < m^2 ∧ 0 < k ∧ smooth k m ∧ smooth (k+1) m := by
  simp [candidates]

private theorem oddPow (m : Nat) (hm : m%2 = 1) (t : Nat) :
    (m^t)%2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hm]

private theorem smoothOdd (m : Nat) (hm : m%2 = 1) (k : Nat)
    (hk : smooth k m) : ¬ 2 ∣ k := by
  obtain ⟨t,ht⟩ := hk
  intro hd
  have := Nat.dvd_trans hd ht
  have hpow := oddPow m hm t
  omega

private theorem vanishes (m : Nat) (hm : 0 < m) :
    (candidates m).length = 0 ↔ m%2 = 1 := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h
    by_cases he : 2 ∣ m
    · have h2 : 2 ≤ m := by omega
      have hsq := Nat.mul_le_mul h2 h2
      apply False.elim
      apply h 1
      exact (memCand 1 m).mpr ⟨by rw [Nat.pow_two]; omega, by decide,
        ⟨0, Nat.one_dvd _⟩, ⟨1, by rw [Nat.pow_one]; exact he⟩⟩
    · omega
  · intro ho k hk
    obtain ⟨_,_,a,b⟩ := (memCand k m).mp hk
    have h1 := smoothOdd m ho k a
    have h2 := smoothOdd m ho (k+1) b
    omega

private theorem twoCase : (candidates 2).length = 1 := by
  have h3 : ¬ smooth 3 2 := by
    have hpow (t : Nat) : ¬ 3 ∣ 2^t := by
      induction t with
      | zero => decide
      | succ t ih =>
        rw [Nat.pow_succ]
        omega
    rintro ⟨t,ht⟩
    exact hpow t ht
  have h1 : smooth 1 2 := ⟨0, by decide⟩
  have h2 : smooth 2 2 := ⟨1, by decide⟩
  have hr : List.range (2^2) = [0,1,2,3] := by decide
  unfold candidates
  rw [hr]
  simp [h1,h2,h3]

theorem OMA.solution : type_of% @OMA.S_oeis_a395754_c2.main := by
  refine ⟨vanishes,?_⟩
  intro p hp
  by_cases he : p = 2
  · rw [if_pos he, he]
    exact twoCase
  · rw [if_neg he]
    apply (vanishes p (by have := hp.1; omega)).mpr
    by_cases hd : 2 ∣ p
    · have := hp.2 2 hd
      omega
    · omega

import OMAStatements.S_oeis_a395896_c2
import Mathlib.Init

open OMA.S_oeis_a395896_c2

private theorem twoPrime : isPrime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hpos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
  omega

private theorem zeroCriterion (m : Nat) (hm : 0 < m) :
    count m = 0 ↔ m%2 = 1 := by
  unfold count
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    by_cases he : m%2 = 1
    · exact he
    have hlarge : 2 ≤ m := by omega
    have hs := Nat.mul_le_mul hlarge hlarge
    apply False.elim
    apply h 1
    refine ⟨by omega, by decide, ?_, ?_⟩
    · intro p hp hd
      have h1 := hp.1
      have h2 := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
    · intro p hp hd
      have hp1 := hp.1
      have hp2 := Nat.le_of_dvd (by decide : 0 < 1+1) hd
      have h2 : p = 2 := by omega
      rw [h2]
      omega
  · rintro h k ⟨_,_,h1,h2⟩
    have hh : 2 ∣ k ∨ 2 ∣ k+1 := by omega
    have hd : 2 ∣ m := hh.elim (h1 2 twoPrime) (h2 2 twoPrime)
    omega

private theorem oddWeights (n : Nat) (weights : List Nat)
    (hw : ∀ p ∈ weights, p%2 = 1) : product n weights % 2 = 1 := by
  induction weights generalizing n with
  | nil => rfl
  | cons p ps ih =>
    have hp := hw p (by simp)
    have hps := ih (n/2) (fun q hq => hw q (by simp [hq]))
    rw [product, Nat.mul_mod, hps]
    split <;> simp [hp]

theorem OMA.solution : type_of% @OMA.S_oeis_a395896_c2.main := by
  refine ⟨zeroCriterion,?_⟩
  intro n weights hw
  have ht := oddWeights (n/2) weights hw
  rw [product]
  split
  · rw [zeroCriterion _ (by omega)]
    omega
  · rw [Nat.one_mul, zeroCriterion _ (by omega)]
    omega

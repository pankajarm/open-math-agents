import OMAStatements.S_oeis_a203521_c2
import Mathlib.Init

open OMA.S_oeis_a203521_c2

private theorem oddPrime (p : Nat) (h : prime p = true ∧ 2 < p) :
    p%2 = 1 := by
  have hp := h.1
  simp only [prime,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  have he := hp.2 2 h.2
  omega

private theorem rowPow (p : Nat) (ps : List Nat) (hp : p%2 = 1)
    (h : ∀ q ∈ ps, q%2 = 1) : 2^ps.length ∣ row p ps := by
  induction ps with
  | nil => exact Nat.dvd_refl _
  | cons q ps ih =>
    have hq := h q (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (2^ps.length),row]
    exact Nat.mul_dvd_mul (by omega) ht

private theorem pairPow (ps : List Nat) (h : ∀ q ∈ ps, q%2 = 1) :
    2^(edges ps.length) ∣ product ps := by
  induction ps with
  | nil => exact Nat.dvd_refl _
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, q%2 = 1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.length_cons,edges,Nat.pow_add,product]
    exact Nat.mul_dvd_mul (rowPow p ps hp ht) (ih ht)

theorem OMA.solution : type_of% @OMA.S_oeis_a203521_c2.main := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · decide +kernel
  · intro ps h
    rw [product]
    exact Nat.dvd_mul_left_of_dvd (pairPow ps (fun p hp => oddPrime p (h p hp))) _

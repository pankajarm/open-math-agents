import OMAStatements.S_oeis_a143226_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a143226_c2

private theorem hasPrime (l r : Nat) :
    0 < (primesBetween l r).length ↔ ∃ p : Nat, p.Prime ∧ l < p ∧ p < r := by
  rw [List.length_pos_iff_exists_mem]
  simp only [primesBetween,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨i,hi,he⟩,hp⟩
    exact ⟨p,hp,by omega,by omega⟩
  · rintro ⟨p,hp,hl,hr⟩
    exact ⟨p,⟨p-l-1,by omega,by omega⟩,hp⟩

private def trial (x : Nat) :=
  decide (2 ≤ x) && (List.range 60).all (fun d => decide (2 ≤ d → d < x → ¬ d ∣ x))

private theorem efficient (l r : Nat) (hr : r ≤ 3600) :
    primesBetween l r =
      ((List.range (r-l-1)).map (fun i => l+i+1)).filter trial := by
  unfold primesBetween
  apply List.filter_congr
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
  have hl := List.mem_range.mp hi
  have hu : Nat.sqrt x < 60 := Nat.sqrt_lt.mpr (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [trial,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro hp
    exact ⟨hp.two_le,fun d _ => (Nat.prime_def_lt'.mp hp).2 d⟩
  · rintro ⟨h2,hs⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h2,?_⟩
    intro d hd hsqrt
    exact hs d (by omega) hd (Nat.lt_of_le_of_lt hsqrt (Nat.sqrt_lt_self (by omega)))

private theorem calcAt (n : Nat) (h : n ≤ 56) :
    countsAt n =
      ((((List.range (2*n-n-1)).map (fun i => n+i+1)).filter trial).length,
      (((List.range ((n+1)^2-n^2-1)).map (fun i => n^2+i+1)).filter trial).length) := by
  have h2 : (n+1)^2 ≤ 3600 := Nat.pow_le_pow_left (by omega : n+1 ≤ 60) 2
  unfold countsAt
  rw [efficient n _ (by omega),efficient _ _ h2]

theorem OMA.solution : type_of% @OMA.S_oeis_a143226_c2.main := by
  rw [calcAt 42 (by decide),calcAt 55 (by decide),calcAt 56 (by decide)]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro bertrand ⟨B,hB⟩
  refine ⟨B+2,?_⟩
  intro n hn
  have hx : ¬exceptionAt n := by
    intro h
    have hb := hB n h
    omega
  have h1 := (hasPrime n (2*n)).mpr (bertrand n (by omega))
  apply (hasPrime _ _).mp
  have hle : (primesBetween n (2*n)).length ≤
      (primesBetween (n^2) ((n+1)^2)).length := Nat.le_of_not_gt hx
  omega

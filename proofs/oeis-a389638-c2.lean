import OMAStatements.S_oeis_a389638_c2
import Mathlib.Init

open OMA.S_oeis_a389638_c2

private theorem primeSpec (p : Nat) : primeTest p = true ↔ prime p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,ht⟩
    refine ⟨h,?_⟩
    intro d hd
    have := Nat.le_of_dvd (by omega : 0 < p) hd
    by_cases he : d = p
    · exact Or.inr he
    exact Or.inl (ht d (by omega) hd)
  · rintro ⟨h,ht⟩
    refine ⟨h,?_⟩
    intro d hlt hd
    exact (ht d hd).resolve_right (by omega)

private theorem pairSpec (n x : Nat) : x ∈ squares n ↔
    ∃ p, (p < n+1 ∧ prime p) ∧ ∃ q, (q < n+1 ∧ prime q) ∧ p^2+q^2 = x := by
  simp only [squares,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,primeSpec]

private theorem squareForm (p : Nat) (hp : prime p) :
    p^2 = 4 ∨ (p^2)%8 = 1 := by
  by_cases hd : 2 ∣ p
  · have h := hp.2 2 hd
    have e : p = 2 := by omega
    rw [e]
    decide
  · right
    rw [Nat.pow_two,Nat.mul_mod]
    have hh : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    rcases hh with h|h|h|h <;> rw [h] <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a389638_c2.main := by
  constructor
  · intro k
    simp only [member,List.any_eq_true,decide_eq_true_eq,pairSpec]
    constructor
    · rintro ⟨x,⟨p,⟨_,hp⟩,q,⟨_,hq⟩,hx⟩,y,⟨r,⟨_,hr⟩,s,⟨_,hs⟩,hy⟩,h⟩
      exact ⟨p,q,r,s,hp,hq,hr,hs,by omega⟩
    · rintro ⟨p,q,r,s,hp,hq,hr,hs,h⟩
      have hle (a : Nat) : a ≤ a^2 := Nat.le_self_pow (by decide) a
      have hp' := hle p
      have hq' := hle q
      have hr' := hle r
      have hs' := hle s
      exact ⟨_,⟨p,⟨by omega,hp⟩,q,⟨by omega,hq⟩,rfl⟩,
        _,⟨r,⟨by omega,hr⟩,s,⟨by omega,hs⟩,rfl⟩,by omega⟩
  · rintro k ⟨p,q,r,s,hp,hq,hr,hs,h⟩
    have a := squareForm p hp
    have b := squareForm q hq
    have c := squareForm r hr
    have d := squareForm s hs
    omega

import OMAStatements.S_oeis_a174350_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a174350_c2

private theorem later (p : Nat) : ∃ q, p < q ∧ Nat.Prime q := by
  have h := Nat.factorial_pos p
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (n := Nat.factorial p + 1) (by omega)
  refine ⟨q,?_,hq⟩
  by_cases he : q ≤ p
  · have hf := Nat.dvd_factorial hq.pos he
    exact False.elim (hq.not_dvd_one ((Nat.dvd_add_iff_right hf).mpr hd))
  · omega

private theorem oddPrime (p : Nat) (hp : Nat.Prime p) (h : 2 < p) : p%2 = 1 := by
  by_cases he : 2 ∣ p
  · have := hp.eq_one_or_self_of_dvd 2 he
    omega
  · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a174350_c2.main := by
  intro p hp h
  let q := Nat.find (later p)
  have hq : p < q ∧ Nat.Prime q := Nat.find_spec (later p)
  have hm (r : Nat) (hr : p < r) (hpr : Nat.Prime r) : q ≤ r :=
    Nat.find_min' (later p) ⟨hr,hpr⟩
  have ho := oddPrime p hp h
  have ho' := oddPrime q hq.2 (by omega)
  have he : p + 2*((q-p)/2) = q := by omega
  refine ⟨q,⟨hq.1,hq.2,hm⟩,by omega,?_⟩
  intro n
  constructor
  · rintro ⟨hn,_,hnp,hgap⟩
    have hl := hm (p+2*n) (by omega) hnp
    by_cases hs : q < p+2*n
    · exact False.elim (hgap q hq.1 hs hq.2)
    · omega
  · intro hn
    unfold row
    rw [hn,he]
    refine ⟨by omega,hp,hq.2,?_⟩
    intro r hr hlt hpr
    have := hm r hr hpr
    omega

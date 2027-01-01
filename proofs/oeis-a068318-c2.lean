import OMAStatements.S_oeis_a068318_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_oeis_a068318_c2

private theorem info {X p q : Nat} (h : (p,q) ∈ pairs X) :
    p < q ∧ q < X ∧ p%2 = 1 ∧ q%2 = 1 := by
  obtain ⟨hq,hlt⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,hs⟩ := Finset.mem_product.mp hq
  obtain ⟨_,_,ha⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr,_,hb⟩ := Finset.mem_filter.mp hs
  exact ⟨hlt,Finset.mem_range.mp hr,ha,hb⟩

private theorem rightSum {X p q n : Nat} (h : (p,q) ∈ bucket X n) :
    p < q ∧ p+q = 2*n := by
  obtain ⟨hh,he⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,_,ha,hb⟩ := info hh
  change (p+q)/2 = n at he
  exact ⟨hp,by omega⟩

private theorem separate (p q r s : Nat) (hpr : p < r) (hrs : r < s)
    (hs : p+q = r+s) : p*q ≠ r*s := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hpr)
  have he : q = d+s := by omega
  have hpos : 0 < d * (s-p) := Nat.mul_pos (by omega) (by omega)
  have ht : p*q + d * (s-p) = r*s := by
    have hm : s = p + (s-p) := by omega
    grind
  omega

private theorem count (X n : Nat) : (hits X n).card = (bucket X n).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨p,q⟩ hp ⟨r,s⟩ hr he
  change p*q = r*s at he
  obtain ⟨h₁,h₂⟩ := rightSum hp
  obtain ⟨h₃,h₄⟩ := rightSum hr
  by_cases h : p < r
  · exact False.elim (separate p q r s h h₃ (by omega) he)
  by_cases h' : r < p
  · exact False.elim (separate r s p q h' h₁ (by omega) he.symm)
  rw [show p=r by omega,show q=s by omega]

private theorem total (X : Nat) :
    (∑ n ∈ Finset.range X, (hits X n).card) = (primes X).card.choose 2 := by
  have maps : (↑(pairs X) : Set (Nat × Nat)).MapsTo
      (fun t => (t.1+t.2)/2) (Finset.range X) := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq,_,_⟩ := info h
    exact Finset.mem_range.mpr (show (p+q)/2 < X by omega)
  have hc := Finset.card_eq_sum_card_fiberwise maps
  simp only [count,bucket]
  rw [← hc]
  exact Finset.card_product_filter_lt (s := primes X)

private theorem bounded (f : Nat → Nat) (m b : Nat) (h : ∀ i, i < m → f i ≤ b) :
    (∑ i ∈ Finset.range m, f i) ≤ m*b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a068318_c2.main := by
  intro X
  refine ⟨total X,?_⟩
  intro B hb
  apply Classical.byContradiction
  intro h
  have ht := bounded (fun i => (hits X i).card) X B
    (fun i hi => Nat.le_of_not_lt (fun he => h ⟨i,hi,he⟩))
  rw [total] at ht
  omega

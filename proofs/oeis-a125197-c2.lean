import OMAStatements.S_oeis_a125197_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a125197_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a125197_c2.main := by
  have nz : ∀ p : Nat, 3 < p → p.Prime → p%3 ≠ 0 := by
    intro p h hp hm
    exact (Nat.prime_def_lt'.mp hp).2 3 (by decide) h (Nat.dvd_of_mod_eq_zero hm)
  have dec : ∀ k : Nat, 10^k % 3 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have rule : ∀ n a : Nat, 3 < n → 3 < a → n.Prime → a.Prime →
      compatible n a → n%3 = a%3 := by
    rintro n a hn ha np ap ⟨i,j,_,_,hp,_⟩
    have hn' := nz n hn np
    have ha' := nz a ha ap
    have hc := nz _ (by omega : 3 < n*10^j+a) hp
    rw [Nat.add_mod, Nat.mul_mod, dec, Nat.mul_one] at hc
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro a b c ha hb hc ap bp cp h
    obtain ⟨n,hn,np,hna,hnb,hnc⟩ := h 3
    have A := rule n a hn ha np ap hna
    have B := rule n b hn hb np bp hnb
    have C := rule n c hn hc np cp hnc
    exact ⟨A.symm.trans B, B.symm.trans C⟩
  · rintro n hn ⟨np,hn7,_⟩
    exact rule n 7 hn (by decide) np (by decide) hn7
  · refine ⟨by decide, ⟨2,1,?_,?_,?_,?_⟩, ⟨2,2,?_,?_,?_,?_⟩, ⟨2,2,?_,?_,?_,?_⟩⟩
    all_goals first | (unfold width; decide +kernel) | (rw [Nat.prime_def_minFac]; decide +kernel)

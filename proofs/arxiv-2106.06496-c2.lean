import OMAStatements.S_arxiv_2106_06496_c2
import Mathlib.Init

open OMA.S_arxiv_2106_06496_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06496_c2.main := by
  intro N j lo hi odd period
  have hN : 0 < 2*N := by omega
  have hj : j < 2*N := by omega
  have twice : (j+j) % (2*N) = 0 ↔ j = N := by
    constructor
    · intro h
      by_cases small : j+j < 2*N
      · rw [Nat.mod_eq_of_lt small] at h
        omega
      rw [Nat.mod_eq_sub_mod (by omega : 2*N ≤ j+j),
        Nat.mod_eq_of_lt (by omega : j+j-2*N < 2*N)] at h
      omega
    · rintro rfl
      rw [← Nat.two_mul, Nat.mod_self]
  have back (k) : same (rot N j k) (0,j) ↔ period k := by
    simp only [same, rot, Prod.mk.injEq, Prod.swap_prod_mk]
    rw [← Nat.mod_add_mod k (2*N) j]
    constructor
    · rintro (⟨hz,_⟩ | ⟨hk, hs⟩)
      · exact Or.inl hz
      · rw [hk] at hs
        have eq := twice.mp hs
        exact Or.inr ⟨eq, by omega, by omega⟩
    · rintro (hz | ⟨eq, _, hk⟩)
      · exact Or.inl ⟨hz, by rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hj]⟩
      · have hh : k % (2*N) = j := hk.trans eq.symm
        exact Or.inr ⟨hh, by rw [hh, twice]; exact eq⟩
  refine ⟨back, ?_⟩
  intro X A Ω labels step k
  have it (n) : iterate Ω (A 0) n = A n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate, ih, step]
  have start : rot N j 0 = (0,j) := by simp [rot, Nat.mod_eq_of_lt hj]
  rw [it, labels, start, back]

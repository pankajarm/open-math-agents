import OMAStatements.S_oeis_a112826_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a112826_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a112826_c2.main := by
  have nz : ∀ p : Nat, 3 < p → p.Prime → p%3 ≠ 0 := by
    intro p h hp hm
    exact (Nat.prime_def_lt'.mp hp).2 3 (by decide) h (Nat.dvd_of_mod_eq_zero hm)
  have res : ∀ N p, N%3 ≠ 0 → eligible N p → 3 < p → N%3 = (2*p)%3 := by
    rintro N p h ⟨h1,h2,h3⟩ h4
    have ha := nz _ h4 h2
    have hb := nz _ (by omega) h3
    have he : N%3 = (p%3 + (N-p)%3)%3 := by
      rw [← Nat.add_mod, Nat.add_sub_of_le (by omega : p ≤ N)]
    rw [Nat.mul_mod]
    have hx : p%3=1 ∨ p%3=2 := by omega
    have hy : (N-p)%3=1 ∨ (N-p)%3=2 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at he <;> rw [hx] <;> omega
  have rule : ∀ N m, gap N m → N%3 ≠ 0 → m%3 ≠ 0 →
      eligible N 3 ∧ N%3 = (2*m)%3 := by
    rintro N m ⟨h4,h2,p,q,hp,hq,_,eq⟩ hn hm
    have pl := hp.2.1.two_le
    have ql := hq.1
    have p3 : 3 ≤ p := by
      by_contra hh
      have hv : 2 ∣ N-p := Nat.dvd_of_mod_eq_zero (by omega)
      exact (Nat.prime_def_lt'.mp hp.2.2).2 2 (by decide) (by omega) hv
    have rq := res N q hn hq (by omega)
    have pe : p = 3 := by
      by_contra hh
      have rp := res N p hn hp (by omega)
      omega
    exact ⟨pe ▸ hp, by omega⟩
  refine ⟨rule, ?_, ?_, by decide, by decide, 3, 47, ?_, ?_, ?_, rfl⟩
  · intro N hn hg
    have := (rule _ _ hg (by omega) (by decide)).2
    omega
  · intro N hn hg
    have := (rule _ _ hg (by omega) (by decide)).2
    omega
  · unfold eligible
    decide +kernel
  · unfold eligible
    decide +kernel
  · intro r hr
    have tab : ∀ i : Fin 51, i.val.Prime → (100-i.val).Prime →
        3 ≤ i.val ∧ i.val ≤ 47 := by decide +kernel
    have := hr.1
    exact tab ⟨r,by omega⟩ hr.2.1 hr.2.2

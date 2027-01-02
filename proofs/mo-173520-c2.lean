import OMAStatements.S_mo_173520_c2
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_173520_c2

theorem OMA.solution : type_of% @OMA.S_mo_173520_c2.main := by
  intro C F d g n hn add bound witness
  have upper (X : C) (p : hasDeg d X 2) (q : hasDeg d X (2*n+1))
      (m : ℕ) (hm : 0 < m) (e : 2 ∣ m ∨ 2*n+1 ≤ m) : hasDeg d X m := by
    have step (a : ℕ) (h : hasDeg d X a) (k : ℕ) : hasDeg d X (a+2*k) := by
      induction k with
      | zero => exact h
      | succ k ih =>
        obtain ⟨f,hf⟩ := ih
        obtain ⟨t,ht⟩ := p
        obtain ⟨u,hu⟩ := add X f t
        exact ⟨u,by rw [hu,hf,ht]; omega⟩
    by_cases ev : 2 ∣ m
    · have h := step _ p (m/2-1)
      rwa [show 2+2*(m/2-1)=m by omega] at h
    · have h := step _ q (m/2-n)
      rwa [show 2*n+1+2*(m/2-n)=m by omega] at h
  constructor
  · intro X p q m h
    by_contra ht
    exact h (upper X p q m (by omega) (by omega))
  obtain ⟨X,gx,p,q⟩ := witness
  have low (m : ℕ) (h : hasDeg d X m) : 2 ∣ m ∨ 2*n+1 ≤ m := by
    by_cases ev : 2 ∣ m
    · exact .inl ev
    obtain ⟨u,hu⟩ := p
    obtain ⟨v,hv⟩ := h
    have e := bound X u v (by
      rw [hu,hv,Nat.coprime_two_left]
      exact ⟨m/2,by omega⟩)
    rw [hu,hv,gx,show (2:ℕ) - 1 = 1 by decide,one_mul] at e
    omega
  refine ⟨X,p,q,?_,fun m hm => ⟨low m,upper X p q m hm⟩⟩
  intro h
  have := low _ h
  omega

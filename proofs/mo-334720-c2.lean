import OMAStatements.S_mo_334720_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.ExistsUnique
import Mathlib.Data.Int.Basic

open OMA.S_mo_334720_c2

theorem OMA.solution : type_of% @OMA.S_mo_334720_c2.main := by
  intro K _ R z v zr hz hv order split
  have descend (m : ℕ) (hm : 0 < m) (x : K) (hx : x^m = 1) : x ∈ R := by
    obtain ⟨s,hs⟩ := split m hm
    have zero := (hs x).symm.trans (sub_eq_zero.mpr hx)
    obtain ⟨a,_,ha⟩ := Finset.prod_eq_zero_iff.mp zero
    rw [sub_eq_zero.mp ha]
    exact a.property
  refine ⟨?_,?_,?_⟩
  · intro m n hm _ u
    have calcRoot (h : u^m = z^n) :
        ∃ k : ℕ, n = m*k ∧ ∃! c : R, c^m = 1 ∧ (c:K)*z^k = u := by
      have hu : u ≠ 0 := by
        intro e
        rw [e,zero_pow hm.ne'] at h
        exact pow_ne_zero n hz h.symm
      have val := congrArg v h
      rw [order u hu,order z hz,hv,mul_one] at val
      have dvd : m ∣ n := Int.natCast_dvd_natCast.mp ⟨v u,val.symm⟩
      obtain ⟨k,hk⟩ := dvd
      have root : (u/z^k)^m = 1 := by
        rw [div_pow,h,hk,mul_comm m k,pow_mul,div_self (pow_ne_zero m (pow_ne_zero k hz))]
      let c : R := ⟨_,descend m hm _ root⟩
      refine ⟨k,hk,c,⟨?_,div_mul_cancel₀ u (pow_ne_zero k hz)⟩,?_⟩
      · apply Subtype.ext
        simpa [c] using root
      · intro d hd
        apply Subtype.ext
        exact (eq_div_iff (pow_ne_zero k hz)).2 hd.2
    refine ⟨⟨calcRoot,?_⟩,?_⟩
    · rintro ⟨k,hk,c,⟨hc,h⟩,_⟩
      have e : (c:K)^m = 1 := by simpa using congrArg (fun a : R => (a:K)) hc
      rw [← h,mul_pow,e,one_mul,← pow_mul,mul_comm k m,← hk]
    · intro h
      obtain ⟨k,_,c,⟨_,hc⟩,_⟩ := calcRoot h
      rw [← hc]
      exact R.mul_mem c.property (R.pow_mem zr _)
  · rintro a ⟨a0,h⟩
    have mem (n : ℕ) : a n ∈ R := by
      cases n with
      | zero => rw [a0]; exact R.one_mem
      | succ k => exact descend _ (Nat.succ_pos k) _ (h _ (Nat.succ_pos k)).1
    let b := fun n => (⟨a n,mem n⟩ : R)
    refine ⟨b,⟨⟨?_,?_⟩,fun _ => rfl⟩,?_⟩
    · exact Subtype.ext a0
    · intro n hn
      constructor
      · apply Subtype.ext
        simpa [b] using (h n hn).1
      intro d hd
      apply Subtype.ext
      simpa [b] using (h n hn).2 d hd
    · intro c hc
      exact funext (fun n => Subtype.ext (hc.2 n))
  · rintro b ⟨b0,h⟩
    refine ⟨by simp [b0],fun n hn => ⟨?_,?_⟩⟩
    · simpa using congrArg (fun a : R => (a:K)) (h n hn).1
    intro d hd
    simpa using congrArg (fun a : R => (a:K)) ((h n hn).2 d hd)

import OMAStatements.S_mo_245145_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas

open OMA.S_mo_245145_c2

private theorem iterate_cycle (m k : ℕ) (x : ZMod m) :
    (⇑(cycle m))^[k] x = x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change x + (k : ZMod m) + 1 = _
    rw [Nat.cast_succ, add_assoc]

private theorem fixed_cycle (m k : ℕ) [NeZero m] :
    fixedNumber (cycle m) k = if m ∣ k then m else 0 := by
  classical
  unfold fixedNumber
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : m ∣ k
  · simp [iterate_cycle, ZMod.natCast_eq_zero_iff, h, ZMod.card]
  · simp [iterate_cycle, ZMod.natCast_eq_zero_iff, h]

private theorem split_product {R : Type*} [CommRing R] (E : EtaleClasses R)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hd : n ∣ m) :
    extClass E n * extClass E m = (n : R) * extClass E m := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  let f := ZMod.castHom hd (ZMod n)
  let e : (ZMod n × ZMod m) ≃ (ZMod n × ZMod m) :=
    { toFun := fun p => (p.1 - f p.2, p.2)
      invFun := fun p => (p.1 + f p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := E.iso _ _ ((cycle n).prodCongr (cycle m))
    ((Equiv.refl (ZMod n)).prodCongr (cycle m)) e (by
      rintro ⟨x,y⟩
      change (x + 1 - f (y + 1), y + 1) = (x - f y, y + 1)
      rw [map_add, map_one, add_sub_add_right_eq_sub])
  rw [← E.prod, ← E.prod, E.split, ZMod.card] at h
  simpa only [extClass, dif_neg hn.ne', dif_neg hm.ne'] using h

theorem OMA.solution : type_of% @OMA.S_mo_245145_c2.main := by
  intro R _ E
  have hcount (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
      E.count k hk (extClass E m) = if m ∣ k then (m : ℤ) else 0 := by
    letI : NeZero m := ⟨hm.ne'⟩
    simp only [extClass, dif_neg hm.ne', E.points, fixed_cycle]
    split <;> simp
  have hv (m : ℕ) (hm : 2 ≤ m) :
      extClass E m ≠ 0 ∧ extClass E m - (m : R) ≠ 0 ∧
      extClass E m * (extClass E m - (m : R)) = 0 := by
    have hp : 0 < m := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have e := hcount m m hp hp
      rw [h, map_zero, if_pos (dvd_refl _)] at e
      omega
    · intro h
      have e := hcount m 1 hp (by decide)
      rw [sub_eq_zero.mp h, map_natCast, if_neg (by rw [Nat.dvd_one]; omega)] at e
      omega
    · rw [mul_sub, split_product E m m hp hp (dvd_refl _), mul_comm (extClass E m),
        sub_self]
  refine ⟨hcount, split_product E, ?_, hv, ?_⟩
  · intro S b hS hsum m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hp : 0 < m := Nat.pos_of_ne_zero (fun he => hS (he ▸ hm))
      have e := congrArg (E.count m hp) hsum
      rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m hm] at e
      · rw [map_mul, map_intCast, hcount m m hp hp, if_pos (dvd_refl _)] at e
        simpa using (mul_eq_zero.mp e).resolve_right (by omega)
      · intro n hn hne
        have hn' : 0 < n := Nat.pos_of_ne_zero (fun he => hS (he ▸ hn))
        rw [map_mul, map_intCast, hcount n m hn' hp]
        by_cases hd : n ∣ m
        · have hlt : n < m := lt_of_le_of_ne (Nat.le_of_dvd hp hd) hne
          rw [ih n hlt hn]
          simp
        · rw [if_neg hd, mul_zero]
  · intro h
    letI := h
    obtain ⟨ha, hb, hc⟩ := hv 2 le_rfl
    exact (mul_eq_zero.mp hc).elim ha hb

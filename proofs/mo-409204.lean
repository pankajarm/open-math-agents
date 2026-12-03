import OMAStatements.S_mo_409204
import Mathlib

namespace OMA.W225P

open OMA.S_mo_409204

theorem circ (r s : ℚ) (n : ℤ) (h : r = s + n) :
    ((r : ℚ) : AddCircle (1 : ℚ)) = ((s : ℚ) : AddCircle (1 : ℚ)) := by
  subst h
  rw [AddCircle.coe_add]
  have : ((n : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1:ℚ))).2 ⟨n, by simp⟩
  rw [this, add_zero]

theorem dval (a : ℕ) (ha : 0 < a) (w : ℤ) :
    discriminantValue a (w : ZMod (a * 2)) =
      (((w : ℚ) ^ 2 / (4 * (a : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by
  unfold discriminantValue
  have hne : NeZero (a * 2) := ⟨by omega⟩
  have hv : (((w : ZMod (a * 2)).val : ℕ) : ℤ) = w % ((a * 2 : ℕ) : ℤ) := ZMod.val_intCast w
  have hdiv := Int.mul_ediv_add_emod w ((a * 2 : ℕ) : ℤ)
  generalize w / ((a * 2 : ℕ) : ℤ) = k at hdiv
  have hr : (((w : ZMod (a * 2)).val : ℕ) : ℚ) = (w : ℚ) - 2 * (a : ℚ) * (k : ℚ) := by
    have : (((w : ZMod (a * 2)).val : ℕ) : ℤ) = w - 2 * (a : ℤ) * k := by
      rw [hv]; push_cast at hdiv ⊢; linarith
    exact_mod_cast this
  apply circ _ _ (-(w * k) + a * k ^ 2)
  rw [hr]
  have : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp
  ring

theorem two (a : ℕ) (ha : Odd a) : TwoSummands a := by
  have hpos : 0 < a := ha.pos
  have hc : a.Coprime 2 := Nat.coprime_two_right.2 ha
  have hu : IsUnit (2 : ZMod a) := by
    have : ((2 : ℕ) : ZMod a) = 2 := by norm_num
    rw [← this, ZMod.isUnit_iff_coprime]; exact hc.symm
  have hb : Function.Bijective (fun x : ZMod a => 2 * x) := by
    obtain ⟨u, hu⟩ := hu
    refine ⟨fun x y h => ?_, fun y => ⟨(u⁻¹ : (ZMod a)ˣ) * y, ?_⟩⟩
    · simp only at h
      rw [← hu] at h
      exact (Units.mul_right_inj u).1 h
    · simp only; rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  let m : ZMod a ≃+ ZMod a := AddEquiv.ofBijective
    (AddMonoidHom.mulLeft (2 : ZMod a)) hb
  let e : ZMod a × ZMod 2 ≃+ ZMod (a * 2) :=
    (AddEquiv.prodCongr m (AddEquiv.refl _)).trans
      (ZMod.chineseRemainder hc).symm.toAddEquiv
  have he : ∀ x y : ℤ, e ((x : ZMod a), (y : ZMod 2)) = (2 * x + (a : ℤ) * y : ℤ) := by
    intro x y
    change (ZMod.chineseRemainder hc).symm (m (x : ZMod a), (y : ZMod 2)) = _
    rw [RingEquiv.symm_apply_eq]
    simp only [map_intCast]
    ext
    · simp [m]; rfl
    · obtain ⟨j, hj⟩ := ha
      simp [hj]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this]; ring
  refine ⟨e, fun x y => ⟨he x y, ?_⟩⟩
  rw [he, dval a hpos]
  apply circ _ _ (x * y)
  have : (a : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp
  ring


theorem mulb (m c : ℕ) (hc : c.Coprime m) :
    Function.Bijective (fun x : ZMod m => (c : ZMod m) * x) := by
  have hu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).2 hc
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun x y h => ?_, fun y => ⟨(u⁻¹ : (ZMod m)ˣ) * y, ?_⟩⟩
  · simp only at h
    rw [← hu] at h
    exact (Units.mul_right_inj u).1 h
  · simp only; rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

theorem three (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : Odd p) (hq2 : Odd q)
    (hpq : p ≠ q) : ThreeSummands p q := by
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hc : (p * q).Coprime 2 := Nat.coprime_two_right.2 (hp2.mul hq2)
  have hc2 : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have h1 : (2 * q).Coprime p := Nat.Coprime.mul_left
    (Nat.coprime_two_left.2 hp2) hc2.symm
  have h2 : (2 * p).Coprime q := Nat.Coprime.mul_left
    (Nat.coprime_two_left.2 hq2) hc2
  let m1 : ZMod p ≃+ ZMod p := AddEquiv.ofBijective
    (AddMonoidHom.mulLeft ((2 * q : ℕ) : ZMod p)) (mulb p _ h1)
  let m2 : ZMod q ≃+ ZMod q := AddEquiv.ofBijective
    (AddMonoidHom.mulLeft ((2 * p : ℕ) : ZMod q)) (mulb q _ h2)
  let e : (ZMod p × ZMod q) × ZMod 2 ≃+ ZMod ((p * q) * 2) :=
    (AddEquiv.prodCongr ((AddEquiv.prodCongr m1 m2).trans
      (ZMod.chineseRemainder hc2).symm.toAddEquiv) (AddEquiv.refl _)).trans
      (ZMod.chineseRemainder hc).symm.toAddEquiv
  have he : ∀ x y z : ℤ, e (((x : ZMod p), (y : ZMod q)), (z : ZMod 2)) =
      (2 * ((q : ℤ) * x + (p : ℤ) * y) + (p : ℤ) * (q : ℤ) * z : ℤ) := by
    intro x y z
    change (ZMod.chineseRemainder hc).symm
      ((ZMod.chineseRemainder hc2).symm (m1 (x : ZMod p), m2 (y : ZMod q)), (z : ZMod 2)) = _
    rw [RingEquiv.symm_apply_eq]
    simp only [map_intCast]
    ext
    · simp only [Prod.fst_intCast]
      rw [RingEquiv.symm_apply_eq]
      simp only [map_intCast]
      ext
      · simp [m1]
        ring
      · simp [m2]
        ring
    · obtain ⟨j, hj⟩ := hp2
      obtain ⟨l, hl⟩ := hq2
      simp [hj, hl]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this]; ring
  refine ⟨e, fun x y z => ⟨he x y z, ?_⟩⟩
  rw [he, dval (p * q) hpos]
  apply circ _ _ (2 * x * y + q * x * z + p * y * z)
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hq.pos.ne'
  push_cast
  field_simp
  ring

end OMA.W225P

theorem OMA.solution : type_of% @OMA.S_mo_409204.main := by
  refine ⟨OMA.W225P.two 3 (by decide), fun p hp hp2 => OMA.W225P.two p hp2, ?_⟩
  intro p q hp hq hp2 hq2
  split_ifs with h
  · exact OMA.W225P.two _ (by subst h; exact hp2.mul hp2)
  · exact OMA.W225P.three p q hp hq hp2 hq2 h


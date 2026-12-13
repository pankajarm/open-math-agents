import OMAStatements.S_mo_453821
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214W6D

variable {M : Type} [Ring M]

theorem lmul {p : M} (hp : p * p = p) (x : {x : M // p * x * p = x}) : p * x.1 = x.1 := by
  conv_rhs => rw [← x.2]
  conv_lhs => rw [← x.2]
  rw [← mul_assoc, ← mul_assoc, hp]

theorem rmul {p : M} (hp : p * p = p) (x : {x : M // p * x * p = x}) : x.1 * p = x.1 := by
  conv_rhs => rw [← x.2]
  conv_lhs => rw [← x.2]
  rw [mul_assoc, hp]

def cring (p : M) (hp : p * p = p) : Ring {x : M // p * x * p = x} :=
  letI : Add {x : M // p * x * p = x} :=
    ⟨fun a b => ⟨a.1 + b.1, by rw [mul_add, add_mul, a.2, b.2]⟩⟩
  letI : Zero {x : M // p * x * p = x} := ⟨⟨0, by simp⟩⟩
  letI : Neg {x : M // p * x * p = x} := ⟨fun a => ⟨-a.1, by rw [mul_neg, neg_mul, a.2]⟩⟩
  letI : Sub {x : M // p * x * p = x} :=
    ⟨fun a b => ⟨a.1 - b.1, by rw [mul_sub, sub_mul, a.2, b.2]⟩⟩
  letI : Mul {x : M // p * x * p = x} :=
    ⟨fun a b => ⟨a.1 * b.1, by rw [← mul_assoc, lmul hp a, mul_assoc, rmul hp b]⟩⟩
  letI : One {x : M // p * x * p = x} := ⟨⟨p, by rw [hp, hp]⟩⟩
  letI : NatCast {x : M // p * x * p = x} :=
    ⟨fun n => ⟨n • p, by rw [mul_smul_comm, smul_mul_assoc, hp, hp]⟩⟩
  letI : IntCast {x : M // p * x * p = x} :=
    ⟨fun z => ⟨z • p, by rw [mul_smul_comm, smul_mul_assoc, hp, hp]⟩⟩
  letI : SMul ℕ {x : M // p * x * p = x} :=
    ⟨fun n a => ⟨n • a.1, by rw [mul_smul_comm, smul_mul_assoc, a.2]⟩⟩
  letI : SMul ℤ {x : M // p * x * p = x} :=
    ⟨fun n a => ⟨n • a.1, by rw [mul_smul_comm, smul_mul_assoc, a.2]⟩⟩
  { add_assoc := fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1)
    zero_add := fun a => Subtype.ext (zero_add a.1)
    add_zero := fun a => Subtype.ext (add_zero a.1)
    add_comm := fun a b => Subtype.ext (add_comm a.1 b.1)
    nsmul := fun n a => n • a
    nsmul_zero := fun a => Subtype.ext (zero_smul ℕ a.1)
    nsmul_succ := fun n a => Subtype.ext (succ_nsmul a.1 n)
    zsmul := fun n a => n • a
    zsmul_zero' := fun a => Subtype.ext (zero_smul ℤ a.1)
    zsmul_succ' := fun n a => Subtype.ext (by
      change ((n.succ : ℤ)) • a.1 = (n : ℤ) • a.1 + a.1
      rw [Nat.cast_succ, add_smul, one_smul])
    zsmul_neg' := fun n a => Subtype.ext (by
      change (Int.negSucc n) • a.1 = -(((n.succ : ℕ) : ℤ) • a.1)
      rw [negSucc_zsmul, natCast_zsmul])
    sub_eq_add_neg := fun a b => Subtype.ext (sub_eq_add_neg a.1 b.1)
    left_distrib := fun a b c => Subtype.ext (mul_add a.1 b.1 c.1)
    right_distrib := fun a b c => Subtype.ext (add_mul a.1 b.1 c.1)
    zero_mul := fun a => Subtype.ext (zero_mul a.1)
    mul_zero := fun a => Subtype.ext (mul_zero a.1)
    mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)
    one_mul := fun a => Subtype.ext (lmul hp a)
    mul_one := fun a => Subtype.ext (rmul hp a)
    natCast_zero := Subtype.ext (zero_smul ℕ p)
    natCast_succ := fun n => Subtype.ext (succ_nsmul p n)
    neg_add_cancel := fun a => Subtype.ext (neg_add_cancel a.1)
    intCast_ofNat := fun n => Subtype.ext (natCast_zsmul p n)
    intCast_negSucc := fun n => Subtype.ext (negSucc_zsmul p n) }

def cstar [StarRing M] (p : M) (hp : p * p = p) (hs : star p = p) :
    @StarRing {x : M // p * x * p = x} (cring p hp).toNonUnitalNonAssocSemiring :=
  letI := cring p hp
  { star := fun a => ⟨star a.1, by
        conv_rhs => rw [← a.2]
        rw [star_mul, star_mul, hs, mul_assoc]⟩
    star_involutive := fun a => Subtype.ext (star_star a.1)
    star_mul := fun a b => Subtype.ext (star_mul a.1 b.1)
    star_add := fun a b => Subtype.ext (star_add a.1 b.1) }

end OMA.X214W6D

open OMA.X214W6D in
theorem OMA.solution : type_of% @OMA.S_mo_453821.main := by
  intro M _ _ p hp hs
  refine ⟨cring p hp, cstar p hp hs, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by rfl,
    fun x => ⟨lmul hp x, rmul hp x⟩, ?_⟩
  intro N hN hpN
  letI : Ring {x : M // p * x * p = x} := cring p hp
  refine ⟨{ carrier := {x | x.1 ∈ N}
            mul_mem' := fun ha hb => N.mul_mem ha hb
            one_mem' := hpN
            add_mem' := fun ha hb => N.add_mem ha hb
            zero_mem' := N.zero_mem
            neg_mem' := fun ha => N.neg_mem ha }, fun x => Iff.rfl, fun x hx => hN _ hx⟩

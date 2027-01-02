import OMAStatements.S_mo_277134_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel

open OMA.S_mo_277134_c2

theorem OMA.solution : type_of% @OMA.S_mo_277134_c2.main := by
  intro G X P _ _ q o onto inv trans
  constructor
  · intro a
    constructor
    · intro h
      refine ⟨a (q o),?_,fun t ht => (ht _).symm⟩
      intro p
      obtain ⟨x,rfl⟩ := onto p
      exact sub_eq_zero.mp (h o x)
    · rintro ⟨t,ht,_⟩ x y
      rw [ht, ht,sub_self]
  intro c stable finite
  constructor
  · intro coc
    have add (x y z : X) : c x z = c x y + c y z := by
      have h := coc x y z
      calc
        c x z = (c x y + c y z) - (c y z - c x z + c x y) := by abel
        _ = _ := by rw [h,sub_zero]
    have zero : c o o = 0 := by simpa using coc o o o
    have orbit (g : G) : c o (g • o) = 0 := by
      obtain ⟨vals,hv⟩ := finite
      let f : ℕ → ↥vals := fun n => ⟨c o ((g^n) • o),hv _ (inv _ _)⟩
      have power (n : ℕ) : (f n).val = n * c o (g • o) := by
        change c o ((g^n) • o) = _
        induction n with
        | zero => simp [zero]
        | succ n ih =>
          rw [pow_succ,mul_smul,add o ((g^n) • o),stable,ih,
            Nat.cast_succ,add_mul,one_mul]
      by_contra hn
      apply not_injective_infinite_finite f
      intro m n eq
      have h := congrArg Subtype.val eq
      rw [power,power] at h
      exact Nat.cast_injective (mul_right_cancel₀ hn h)
    have constant (x y : X) (h : q x = q y) : c o x = c o y := by
      obtain ⟨g,rfl⟩ := trans x y h
      rw [add o (g • o) (g • x),orbit,zero_add,stable]
    choose s hs using onto
    let b (p : P) := c o (s p)
    have lift (x : X) : b (q x) = c o x := constant _ _ (hs _)
    refine ⟨b,⟨(lift o).trans zero,?_⟩,?_⟩
    · intro x y
      rw [lift,lift,add o x y]
      abel
    · rintro u ⟨hu,h⟩
      funext p
      obtain ⟨x,rfl⟩ := (show ∃ x, q x = p from ⟨s p,hs p⟩)
      rw [lift,h,hu,sub_zero]
  · rintro ⟨b,⟨_,hb⟩,_⟩ x y z
    rw [hb,hb,hb]
    abel

import OMAStatements.S_oeis_a000001_c2
import Mathlib.Algebra.Group.Prod

open OMA.S_oeis_a000001_c2

private theorem gcdPow {A : Type} [Group A] (x : A) (m n : Nat)
    (hm : x^m = 1) (hn : x^n = 1) : x^(Nat.gcd m n) = 1 := by
  induction m,n using Nat.gcd.induction with
  | H0 n => simpa using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    calc
      x^(n%m) = x^(n%m)*(x^m)^(n/m) := by rw [hm,one_pow,mul_one]
      _ = x^n := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ = 1 := hn

variable {A B C D : Type} [Group A] [Group B] [Group C] [Group D]

private theorem lands {m n : Nat} (co : Nat.Coprime m n)
    (ha : ∀ a : A, a^m = 1) (hd : ∀ d : D, d^n = 1)
    (f : (A × B) ≃* (C × D)) (a : A) : (f (a,1)).2 = 1 := by
  have h₁ : (a,(1:B))^m = 1 := Prod.ext (ha a) (one_pow m)
  have h₂ : (f (a,1))^m = 1 := by rw [← map_pow,h₁,map_one]
  have h₃ : (f (a,1)).2^m = 1 := congrArg Prod.snd h₂
  have he := gcdPow _ _ _ h₃ (hd _)
  rw [show Nat.gcd m n = 1 from co,pow_one] at he
  exact he

private def restrictFirst {m n : Nat} (co : Nat.Coprime m n)
    (ha : ∀ a : A, a^m = 1) (hb : ∀ b : B, b^n = 1)
    (hc : ∀ c : C, c^m = 1) (hd : ∀ d : D, d^n = 1)
    (f : (A × B) ≃* (C × D)) : A ≃* C where
  toFun a := (f (a,1)).1
  invFun c := (f.symm (c,1)).1
  left_inv a := by
    have he : ((f (a,1)).1,1) = f (a,1) := Prod.ext rfl (lands co ha hd f a).symm
    change (f.symm ((f (a,1)).1,1)).1 = a
    rw [he,f.symm_apply_apply]
  right_inv c := by
    have he : ((f.symm (c,1)).1,1) = f.symm (c,1) :=
      Prod.ext rfl (lands co hc hb f.symm c).symm
    change (f ((f.symm (c,1)).1,1)).1 = c
    rw [he,f.apply_symm_apply]
  map_mul' a b := by
    have he : (a*b,(1:B)) = (a,1)*(b,1) := Prod.ext rfl (one_mul _).symm
    rw [he,map_mul]
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a000001_c2.main := by
  intro A B C D _ _ _ _ m n co ha hb hc hd
  constructor
  · rintro ⟨f⟩
    have g : (B × A) ≃* (D × C) :=
      (MulEquiv.prodComm.trans f).trans MulEquiv.prodComm
    exact ⟨⟨restrictFirst co ha hb hc hd f⟩,⟨restrictFirst co.symm hb ha hd hc g⟩⟩
  · rintro ⟨⟨f⟩,⟨g⟩⟩
    exact ⟨f.prodCongr g⟩

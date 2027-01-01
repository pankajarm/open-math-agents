import OMAStatements.S_mo_95225_c2
import Mathlib.Tactic.NormNum

open OMA.S_mo_95225_c2

private theorem oddProd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    a * b % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

private theorem squareMod (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Nat.mul_mod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega

private theorem normMod {u : ℤ × ℤ} (h : norm u % 2 = 1) : norm u % 4 = 1 := by
  unfold norm at h ⊢
  have r := Nat.add_mod (u.1.natAbs^2) (u.2.natAbs^2) 4
  rw [squareMod, squareMod] at r
  omega

private theorem removeNorm (x y : I4) : rayNorm x y ↔ ray x y := by
  constructor
  · rintro ⟨a,b,u,v,ha,hb,hab,hu,hv,h⟩
    refine ⟨a * norm u,b * norm v,oddProd ha hu,oddProd hb hv,?_,h⟩
    rw [Nat.mul_mod, Nat.mul_mod b, normMod hu, normMod hv, hab]
  · rintro ⟨a,b,ha,hb,hab,h⟩
    refine ⟨a,b,(1,0),(1,0),ha,hb,hab,rfl,rfl,?_⟩
    rw [show norm (1,0) = 1 by rfl, mul_one, mul_one]
    exact h

private theorem equivRay : Equivalence ray := by
  constructor
  · exact fun x => ⟨1,1,rfl,rfl,rfl,rfl⟩
  · rintro x y ⟨a,b,ha,hb,hab,h⟩
    exact ⟨b,a,hb,ha,hab.symm,h.symm⟩
  · rintro x y z ⟨a,b,ha,hb,hab,h⟩ ⟨c,d,hc,hd,hcd,k⟩
    refine ⟨a*c,b*d,oddProd ha hc,oddProd hb hd,?_,?_⟩
    · rw [Nat.mul_mod, Nat.mul_mod b, hab, hcd]
    · simp only [Nat.cast_mul]
      rw [← mul_assoc, h, mul_right_comm, k, mul_right_comm, mul_assoc]

private theorem repsDiffer : ¬ ray (rep false) (rep true) := by
  rintro ⟨a,b,ha,_,hab,h⟩
  change (1 : ℚ) * b = 3 * (a : ℚ) at h
  rw [one_mul] at h
  have e : b = 3 * a := by exact_mod_cast h
  omega

private theorem reduceIdeal (x : I4) : ∃ i, ray x (rep i) := by
  obtain ⟨a,b,ha,hb,h⟩ := x.property
  by_cases eq : a % 4 = b % 4
  · refine ⟨false,a,b,ha,hb,eq,?_⟩
    change x.val * b = (1:ℚ) * a
    rw [h, one_mul]
  · refine ⟨true,a,3*b,ha,by omega,by omega,?_⟩
    change x.val * ↑(3*b) = (3:ℚ) * a
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm, h]

theorem OMA.solution : type_of% @OMA.S_mo_95225_c2.main := by
  let S : Setoid I4 := ⟨ray, equivRay⟩
  let f := fun i => Quotient.mk S (rep i)
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      cases i <;> cases j
      · rfl
      · exact (repsDiffer (Quotient.exact h)).elim
      · exact (repsDiffer (Quotient.exact h.symm)).elim
      · rfl
    · intro q
      refine Quotient.inductionOn q ?_
      intro x
      obtain ⟨i,h⟩ := reduceIdeal x
      exact ⟨i,(Quotient.sound (s := S) h).symm⟩
  refine ⟨removeNorm,S,fun x y => (removeNorm x y).symm,bij,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card]
  exact Fintype.card_bool

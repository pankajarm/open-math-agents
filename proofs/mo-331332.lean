import OMAStatements.S_mo_331332
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo331332_he {R : Type} [Ring R] (p : R) (hp : p * p = p) :
    (1 - p) * (1 - p) = 1 - p := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hp]
  abel

theorem OMA.mo331332_hc {R : Type} [Ring R] (p : R) (hcomm : ∀ r : R, p * r = r * p) :
    ∀ r : R, (1 - p) * r = r * (1 - p) := by
  intro r
  rw [sub_mul, mul_sub, one_mul, mul_one, hcomm r]

def OMA.mo331332_f {R : Type} [Ring R] (p : R) (hp : p * p = p)
    (hcomm : ∀ r : R, p * r = r * p) :
    letI : Ring (OMA.S_mo_331332.Corner R (1 - p)) :=
      OMA.S_mo_331332.cornerRing (1 - p) (OMA.mo331332_he p hp) (OMA.mo331332_hc p hcomm)
    R →+* OMA.S_mo_331332.Corner R (1 - p) :=
  letI : Ring (OMA.S_mo_331332.Corner R (1 - p)) :=
    OMA.S_mo_331332.cornerRing (1 - p) (OMA.mo331332_he p hp) (OMA.mo331332_hc p hcomm)
  { toFun := fun x => ⟨(1 - p) * x, by rw [← mul_assoc, OMA.mo331332_he p hp]⟩
    map_one' := Subtype.ext (mul_one _)
    map_mul' := fun x y => Subtype.ext (by
      change (1 - p) * (x * y) = ((1 - p) * x) * ((1 - p) * y)
      rw [← mul_assoc ((1 - p) * x) (1 - p) y, mul_assoc (1 - p) x (1 - p),
        ← OMA.mo331332_hc p hcomm x, ← mul_assoc (1 - p) (1 - p) x, OMA.mo331332_he p hp,
        mul_assoc])
    map_zero' := Subtype.ext (mul_zero _)
    map_add' := fun x y => Subtype.ext (mul_add _ x y) }

theorem OMA.solution : type_of% @OMA.S_mo_331332.main := by
  intro R _ p hp hcomm
  refine ⟨OMA.mo331332_he p hp, OMA.mo331332_hc p hcomm, ?_⟩
  let : Ring (OMA.S_mo_331332.Corner R (1 - p)) :=
    OMA.S_mo_331332.cornerRing (1 - p) (OMA.mo331332_he p hp) (OMA.mo331332_hc p hcomm)
  let f := OMA.mo331332_f p hp hcomm
  have hf : ∀ x : R, (f x).1 = (1 - p) * x := fun x => rfl
  have H : OMA.S_mo_331332.idealCon p hcomm ≤ RingCon.ker f := by
    intro x y ⟨r, hr⟩
    show f x = f y
    apply Subtype.ext
    rw [hf, hf, ← sub_eq_zero, ← mul_sub, hr, ← mul_assoc, sub_mul, one_mul, hp, sub_self,
      zero_mul]
  let g := (OMA.S_mo_331332.idealCon p hcomm).lift f H
  refine ⟨RingEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro a b hab
    induction a using Quotient.inductionOn' with | h x => ?_
    induction b using Quotient.inductionOn' with | h y => ?_
    have h1 : (f x).1 = (f y).1 := congrArg Subtype.val hab
    rw [hf, hf] at h1
    apply Quot.sound
    refine ⟨x - y, ?_⟩
    have h2 : (1 - p) * (x - y) = 0 := by rw [mul_sub, h1, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    exact h2
  · intro c
    refine ⟨((c.1 : R) : (OMA.S_mo_331332.idealCon p hcomm).Quotient), ?_⟩
    apply Subtype.ext
    exact c.2

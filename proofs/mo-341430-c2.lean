import OMAStatements.S_mo_341430_c2
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Degree.Units

open OMA.S_mo_341430_c2

open Polynomial

section
variable {R : Type} [CommRing R]

private lemma laws (t : R) : groupLaws t := by
  have mult (x y : R) : embed t (starT t x y) = compose (embed t x) (embed t y) := by
    simp only [embed,starT,compose,Prod.mk.injEq]
    constructor <;> ring
  refine ⟨isUnit_one,?_,fun p q hp hq => IsUnit.mul hp hq,?_,?_,?_,?_,mult,?_,?_⟩
  · intro p q r
    simp only [compose,Prod.mk.injEq]
    constructor <;> ring
  · intro p
    simp [compose]
  · rintro ⟨a,b⟩ h
    obtain ⟨u,hu⟩ := IsUnit.exists_right_inv (show IsUnit a from h)
    have e : u*a=1 := (mul_comm _ _).trans hu
    refine ⟨(u,-u*b), isUnit_iff_exists_inv.mpr ⟨a,e⟩,?_,?_⟩
    · simp [compose, ← mul_assoc,hu]
    · simp [compose,e]
  · simp [member]
  · simp [embed]
  · intro x y hx hy
    change affine (embed t (starT t x y))
    rw [mult]
    exact IsUnit.mul hx hy
  · intro x hx
    obtain ⟨u,hu⟩ := IsUnit.exists_right_inv (show IsUnit (1+t*x) from hx)
    have e : 1+t*(-u*x) = u := by linear_combination -hu
    refine ⟨-u*x, ?_, ?_, ?_⟩
    · rw [member,e]
      exact isUnit_iff_exists_inv.mpr ⟨1+t*x,(mul_comm _ _).trans hu⟩
    · unfold starT
      linear_combination -x * hu
    · unfold starT
      linear_combination -x * hu

private lemma fibres (t : R) (p q : R × R) (hp : affine p) (hq : affine q) :
    project t p = project t q ↔ ∃! x, member t x ∧ compose p (embed t x) = q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change IsUnit a at hp
  change IsUnit c at hq
  constructor
  · intro e
    change a - t*b = c - t*d at e
    obtain ⟨u,hu⟩ := hp.exists_right_inv
    let x := u*(d-b)
    have hx : a*x = d-b := by dsimp [x]; rw [← mul_assoc,hu,one_mul]
    have hk : a*(1+t*x)=c := by linear_combination e + t*hx
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · have he : 1+t*x = u*c := by
        apply hp.mul_left_cancel
        rw [hk,← mul_assoc, hu,one_mul]
      rw [member, he]
      exact IsUnit.mul (isUnit_iff_exists_inv.mpr ⟨a,(mul_comm _ _).trans hu⟩) hq
    · simp only [compose,embed,Prod.mk.injEq]
      exact ⟨hk, by rw [hx, sub_add_cancel]⟩
    · intro y hy
      have h : a*y+b = d := congrArg Prod.snd hy.2
      apply hp.mul_left_cancel
      rw [hx,eq_sub_iff_add_eq]
      exact h
  · rintro ⟨x,⟨_,e⟩,_⟩
    rw [← e]
    simp only [project,compose,embed]
    ring

private lemma charts (t d : R) : liftsOver t d t ∧ liftsOver t d d := by
  constructor
  · let f := algebraMap R (Localization.Away t)
    have h : IsUnit (f t) := IsLocalization.Away.algebraMap_isUnit t
    obtain ⟨u,hu⟩ := h.exists_right_inv
    refine ⟨(1,u*(1-f d)), isUnit_one, ?_⟩
    change 1-f t*(u*(1-f d))=f d
    rw [← mul_assoc, hu, one_mul, sub_sub_cancel]
  · let f := algebraMap R (Localization.Away d)
    have h : IsUnit (f d) := IsLocalization.Away.algebraMap_isUnit d
    refine ⟨(f d,0),h,?_⟩
    simp [project,f]

end

theorem OMA.solution : type_of% @OMA.S_mo_341430_c2.main := by
  constructor
  · intro R _ t
    refine ⟨laws t, fun x y h => congrArg Prod.snd h, ?_, ?_, ?_, ?_, fibres t,
      fun d _ => charts t d, ?_⟩
    · rintro ⟨a,b⟩ h
      constructor
      · rintro ⟨x,hx,e⟩
        rw [e]
        simp [project,embed]
      · intro e
        change a-t*b=1 at e
        have h1 := sub_eq_iff_eq_add.mp e
        exact ⟨b,by rw [member,← h1];exact h,by rw [embed,← h1]⟩
    · intro x y
      simp [member,starT]
    · intro ht a ha
      obtain ⟨u,hu⟩ := ht.exists_right_inv
      have he : 1+t*(u*(a-1))=a := by rw [← mul_assoc,hu,one_mul];ring
      refine ⟨_,⟨?_,he⟩,?_⟩
      · rw [member,he]
        exact ha
      · intro y hy
        exact ht.mul_left_cancel (add_left_cancel (hy.2.trans he.symm))
    · rintro ⟨a,b⟩ ha
      obtain ⟨u,hu⟩ := IsUnit.exists_right_inv (show IsUnit a from ha)
      refine ⟨u,b*u,?_⟩
      simp only [project]
      linear_combination hu
    · intro S _ f x p
      refine ⟨by simp [embed],by simp [project],?_,?_⟩
      · intro hx
        simpa [member] using IsUnit.map f (show IsUnit (1+t*x) from hx)
      · intro hp
        exact IsUnit.map f hp
  · intro k _
    dsimp only
    refine ⟨⟨1-X,1,by ring⟩, ?_⟩
    rintro ⟨⟨p,q⟩,hp,e⟩
    have h0 : p.coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_eq_zero_of_isUnit hp];decide)
    change p-X^2*q = 1 + X at e
    have h1 := congrArg (fun z : k[X] => z.coeff 1) e
    simp [h0,sq,mul_assoc,coeff_X_mul,coeff_one] at h1

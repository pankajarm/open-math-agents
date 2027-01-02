import OMAStatements.S_mo_401373_c2
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_401373_c2

variable {M : Type} [CommMonoidWithZero M] [Nontrivial M]

private theorem liftS (sur : Function.Surjective (shear : smash M → smash M)) :
    ∀ x : M, x ≠ 0 → ∃ y, x*y = 1 := by
  intro x hx
  obtain ⟨p,h⟩ := sur (some (⟨x,hx⟩,⟨1,one_ne_zero⟩))
  rcases p with _ | ⟨a,b⟩
  · cases h
  simp only [shear] at h
  split at h
  · cases h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  rw [← show a.val = x from congrArg Subtype.val h.1]
  exact ⟨b.val,congrArg Subtype.val h.2⟩

omit [Nontrivial M] in
private theorem left (h : ∀ x : M, x ≠ 0 → ∃ y, x*y = 1)
    (x : nz M) {a b : M} (e : x.val*a = x.val*b) : a = b := by
  obtain ⟨z,hz⟩ := h _ x.property
  have eq := congrArg (fun y => z*y) e
  simpa [← mul_assoc,mul_comm z x.val,hz] using eq

theorem OMA.solution : type_of% @OMA.S_mo_401373_c2.main := by
  intro A _ _
  classical
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro a b
    cases a <;> cases b <;> simp [point,product]
  · intro h
    constructor
    · rintro (_|a) (_|b) e
      · rfl
      · exact False.elim (b.ne_zero e.symm)
      · exact False.elim (a.ne_zero e)
      exact congrArg some (Units.ext e)
    · intro x
      by_cases hx : x = 0
      · exact ⟨none,hx.symm⟩
      obtain ⟨y,hy⟩ := liftS h x hx
      exact ⟨some ⟨x,y,hy,(mul_comm _ _).trans hy⟩,rfl⟩
  · rintro h (_|⟨x,y⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨_|a,e⟩ := h.2 x.val
    · exact False.elim (x.property e.symm)
    change a.val = x.val at e
    have t : x.val * (a.inv * y.val) = y.val := by
      rw [← e,← mul_assoc,a.val_inv,one_mul]
    have n : x.val * (a.inv * y.val) ≠ 0 := by rw [t]; exact y.property
    have n' : a.inv * y.val ≠ 0 := fun k => n (by rw [k,mul_zero])
    refine ⟨some (x,⟨_,n'⟩),?_⟩
    simp only [shear,dif_neg n,Option.some.injEq,Prod.mk.injEq]
    exact ⟨by trivial,Subtype.ext t⟩
  intro h
  have inv := liftS h
  have n (x y : nz A) : x.val * y.val ≠ 0 := fun e =>
    y.property (left inv x (e.trans (mul_zero _).symm))
  refine ⟨⟨?_,h⟩,?_⟩
  · rintro (_|⟨a,b⟩) (_|⟨c,d⟩) e
    · rfl
    · simp [shear,n] at e
    · simp [shear,n] at e
    simp only [shear,dif_neg (n a b),dif_neg (n c d),Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,hb⟩ := e
    have : b = d := Subtype.ext (left inv a (congrArg Subtype.val hb))
    rw [this]
  let S := fun x : A => if h : x = 0 then 0 else (inv x h).choose
  have t (x : A) (hx : x ≠ 0) : x*S x = 1 := by
    rw [show S x = (inv x hx).choose by simp [S,hx]]
    exact (inv x hx).choose_spec
  refine ⟨S,⟨by simp [S],t⟩,?_⟩
  rintro f ⟨f0,fe⟩
  funext x
  by_cases hx : x = 0
  · simp [hx,f0,S]
  exact left inv ⟨x,hx⟩ ((fe x hx).trans (t x hx).symm)

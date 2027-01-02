import OMAStatements.S_mo_355810_c2
open Polynomial OMA.S_mo_355810_c2

namespace CurveExample
variable {K : Type} [Field K]

lemma degree_f : (f K).natDegree = 3 := by
  unfold f
  rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp

lemma anisotropic (r s : K[X]) (h : r*r+r*s-f K*s*s = 0) : r = 0 ∧ s = 0 := by
  have e := sub_eq_zero.mp h
  have ff : f K ≠ 0 := fun hh => by simpa [hh] using (degree_f (K:=K))
  by_cases hs : s = 0
  · simp [hs] at h
    exact ⟨h,hs⟩
  by_cases hr : r = 0
  · simp [hr,hs,ff] at e
  have de := congrArg Polynomial.natDegree e
  rw [natDegree_mul (mul_ne_zero ff hs) hs,natDegree_mul ff hs,degree_f] at de
  by_cases hl : s.natDegree < r.natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_mul hr hr] at de
    · omega
    · rw [natDegree_mul hr hs,natDegree_mul hr hr]
      omega
  · have b := natDegree_add_le (r*r) (r*s)
    rw [natDegree_mul hr hs, natDegree_mul hr hr] at b
    omega

lemma norm1 (x : B K) (hx : x.norm = 0) : x = 0 := by
  rw [QuadraticAlgebra.norm_def, one_mul] at hx
  have h := anisotropic x.re x.im hx
  exact QuadraticAlgebra.ext h.1 h.2

private lemma domain {R : Type} [CommRing R] [IsDomain R] {a : R}
    (h : ∀ x : QuadraticAlgebra R a 1, x.norm = 0 → x = 0) :
    IsDomain (QuadraticAlgebra R a 1) := by
  let _ : NoZeroDivisors (QuadraticAlgebra R a 1) := ⟨by
    intro x y he
    have hxy := congrArg QuadraticAlgebra.norm he
    rw [map_mul, QuadraticAlgebra.norm_zero] at hxy
    exact (mul_eq_zero.mp hxy).imp (h x) (h y)⟩
  exact NoZeroDivisors.to_isDomain _

lemma norm2 [CharP K 2] (x : A K) (hx : x.norm = 0) : x = 0 := by
  let _ : IsDomain (B K) := domain norm1
  rw [QuadraticAlgebra.norm_def,one_mul] at hx
  let r := x.re * star x.im
  let n := x.im.norm
  have e : r*r + r*(algebraMap K[X] (B K) n) - fy K *
      algebraMap K[X] (B K) n * algebraMap K[X] (B K) n = 0 := by
    dsimp [r,n]
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    linear_combination (star x.im)^2 * hx
  have ei := congrArg QuadraticAlgebra.im e
  simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.algebraMap_re, mul_zero, one_mul,
    add_zero, zero_add, QuadraticAlgebra.im_zero] at ei
  have q : r.re*r.im + r.im*r.re = 0 := by
    rw [mul_comm r.im, ← two_mul, show (2:K[X]) = 0 from by exact_mod_cast (CharP.cast_eq_zero K[X] 2), zero_mul]
  rw [q,zero_add] at ei
  have hi : x.im = 0 := norm1 _ (anisotropic r.im n ei).2
  have hr : x.re = 0 := by simpa [hi] using hx
  exact QuadraticAlgebra.ext hr hi


lemma basis (R : Type) [CommRing R] (h : (2:R) = 0) (x y z : R) :
    rowsBasis R x y z := by
  unfold rowsBasis
  simp only [h,zero_mul,zero_sub,neg_mul,one_mul,neg_neg]
  refine ⟨True.intro,?_⟩
  rintro ⟨a,b,c⟩
  let u := 3*x^2 + 0
  let F := x^3 + x^2
  let m := F*c-b
  refine ⟨(a + u*m - u*y*c,m,-c),?_,?_⟩
  · simp only [Prod.mk.injEq]
    dsimp [m,u,F]
    constructor
    · ring
    constructor <;> ring
  · rintro ⟨d,e,g⟩ he
    obtain ⟨h₁,h₂,h₃⟩ := (show a = d-u*e-u*y*g ∧ b = -e-F*g ∧ c = -g from by
      simpa only [Prod.mk.injEq] using he)
    simp only [Prod.mk.injEq,m,h₁,h₂,h₃]
    constructor
    · ring
    constructor <;> ring

open scoped QuadraticAlgebra

def extend {R : Type} [CommRing R] {a : R} (e : R →+* k)
    (t : k) (ha : e a = 0) (ht : t*t = t) : QuadraticAlgebra R a 1 →+* k where
  toFun b := e b.re + e b.im * t
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp; ring
  map_mul' := by
    intro x y
    simp [ha]
    linear_combination -e x.im * e y.im * ht

lemma points (x y z : k) :
    ∃ e : A k →+* k, e (xcoord k) = x ∧ e (ycoord k) = y ∧ e (zcoord k) = z := by
  have h : ∀ t : k, t*t = t := by decide
  let p := Polynomial.evalRingHom x
  have hf : p (f k) = 0 := by
    simp [p,f]
    exact (show ∀ t : k, t^3+t^2 = 0 from by decide) x
  let q : B k →+* k := extend p y hf (h y)
  have hfy : q (fy k) = 0 := by
    change p 0 + p (f k) * y = 0
    simp [hf]
  refine ⟨extend q z hfy (h z),?_,?_,?_⟩ <;>
    simp [xcoord,ycoord,zcoord,extend,q,p]


lemma obstruction : ¬ ∃ i : (A k →+* k) → Plane, Function.Injective i := by
  rintro ⟨i,hi⟩
  choose e hx hy hz using points
  let r : k × k × k → (A k →+* k) := fun p => e p.1 p.2.1 p.2.2
  have hr : Function.Injective r := by
    rintro ⟨a,b,c⟩ ⟨d,g,j⟩ he
    change e a b c = e d g j at he
    have h₁ := DFunLike.congr_fun he (xcoord k)
    have h₂ := DFunLike.congr_fun he (ycoord k)
    have h₃ := DFunLike.congr_fun he (zcoord k)
    rw [hx, hx] at h₁
    rw [hy, hy] at h₂
    rw [hz, hz] at h₃
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  let m : k × k × k → k × k × k := fun p => (i (r p)).val
  have hm : Function.Injective m := Subtype.val_injective.comp (hi.comp hr)
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective hm 0
  exact (i (r p)).property hp

end CurveExample

open CurveExample in
theorem OMA.solution : type_of% @OMA.S_mo_355810_c2.main := by
  refine ⟨?_,basis,points,obstruction⟩
  intro K _ _
  let _ : IsDomain (B K) := domain norm1
  exact ⟨domain norm2,inferInstance,inferInstance,inferInstance,inferInstance⟩




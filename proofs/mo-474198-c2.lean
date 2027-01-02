import OMAStatements.S_mo_474198_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_474198_c2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_474198_c2.main := by
  intro K fk
  let I : Mat K := diag 1
  let J : Mat K := ⟨0,1,-1,0⟩
  let inv : Mat K → Mat K := fun X => ⟨X.d,-X.b,-X.c,X.a⟩
  have assoc (X Y Z : Mat K) : mul (mul X Y) Z = mul X (mul Y Z) := by
    simp only [mul, Mat.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring⟩
  have dm (X Y : Mat K) : det (mul X Y) = det X * det Y := by
    unfold det mul
    ring
  have di : det I = 1 := by simp [I,det,diag]
  have dj : det J = 1 := by simp [J,det]
  have left (A : Mat K) : mul I A = A := by cases A; simp [I,mul,diag]
  have right (A : Mat K) : mul A I = A := by cases A; simp [I,mul,diag]
  have back (A : Mat K) (ha : det A = 1) :
      det (inv A) = 1 ∧ mul (inv A) A = I ∧ mul A (inv A) = I := by
    simp only [inv,I,diag,det,mul,Mat.mk.injEq] at *
    refine ⟨?_, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩⟩ <;> first | ring1 | (rw [← ha]; ring)
  have trans {A B C : Mat K} (h : orbit A B) (k : orbit B C) : orbit A C := by
    obtain ⟨P,Q,p,q,rfl⟩ := h
    obtain ⟨U,V,u,v,rfl⟩ := k
    exact ⟨mul U P,mul Q V,by rw [dm,u,p,one_mul],by rw [dm,q,v,one_mul],
      by simp only [assoc]⟩
  have rev {A B : Mat K} (h : orbit A B) : orbit B A := by
    obtain ⟨P,Q,p,q,rfl⟩ := h
    refine ⟨inv P,inv Q,(back P p).1,(back Q q).1,?_⟩
    rw [assoc,assoc,(back Q q).2.2,right,← assoc,(back P p).2.1,left]
  have pivot (X : Mat K) (hx : X.a ≠ 0) : orbit X (diag (det X)) := by
    refine ⟨⟨X.a⁻¹,0,-X.c,X.a⟩, ⟨1,-X.b/X.a,0,1⟩,
      by simp [det,hx], by simp [det],?_⟩
    simp [det,diag,mul,hx,div_eq_inv_mul]
    <;> constructor <;> ring
  have norm (X : Mat K) (hx : X ≠ O K) : orbit X (diag (det X)) := by
    have liftP (P Q : Mat K) (p : det P = 1) (q : det Q = 1)
        (nz : (mul (mul P X) Q).a ≠ 0) : orbit X (diag (det X)) := by
      have h := pivot _ nz
      rw [dm, dm, p, q, one_mul, mul_one] at h
      exact trans ⟨P,Q,p,q,rfl⟩ h
    by_cases a : X.a = 0
    · by_cases b : X.b = 0
      · by_cases c : X.c = 0
        · have d : X.d ≠ 0 := by
            intro d
            apply hx
            cases X
            simp [O] at *
            exact ⟨a,b,c,d⟩
          exact liftP J J dj dj (by simp [mul,J,d])
        · exact liftP J I dj di (by simp [mul,J,I,diag,c])
      · exact liftP I J di dj (by simp [mul,J,I,diag,b])
    · exact pivot X a
  have zero {A B : Mat K} (h : orbit A B) (e : A = O K) : B = O K := by
    obtain ⟨P,Q,_,_,rfl⟩ := h
    simp [e,mul,O]
  refine ⟨norm, fun A B => ⟨fun h => ⟨?_,zero h,zero (rev h)⟩,?_⟩⟩
  · obtain ⟨P,Q,p,q,rfl⟩ := h
    rw [dm,dm,p,q,one_mul,mul_one]
  · rintro ⟨h,e⟩
    by_cases a : A = O K
    · exact ⟨I,I,di,di,by rw [left,right,a,e.mp a]⟩
    · have ha := norm A a
      rw [h] at ha
      exact trans ha (rev (norm B (mt e.mpr a)))

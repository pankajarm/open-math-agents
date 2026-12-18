import OMAStatements.S_mo_473025
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_473025.Pf

open OMA.S_mo_473025

lemma mat_ext {A : Type} {M N : Mat2 A} (h1 : M.a = N.a) (h2 : M.b = N.b) (h3 : M.c = N.c)
    (h4 : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

lemma inv_mul_self {A : Type} [CommRing A] (P : GL2 A) : P.inv.mat.mul P.mat = Mat2.one := by
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  apply mat_ext <;> simp only [GL2.inv, Mat2.mul, Mat2.one] <;> first | ring1 | linear_combination (P.detUnit.inv) * hdet + hinv

lemma mul_inv_self {A : Type} [CommRing A] (P : GL2 A) : P.mat.mul P.inv.mat = Mat2.one := by
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  apply mat_ext <;> simp only [GL2.inv, Mat2.mul, Mat2.one] <;> first | ring1 | linear_combination (P.detUnit.inv) * hdet + hinv

lemma mul_assoc' {A : Type} [CommRing A] (M N R : Mat2 A) : (M.mul N).mul R = M.mul (N.mul R) := by
  apply mat_ext <;> simp only [Mat2.mul] <;> ring

lemma one_mul' {A : Type} [CommRing A] (M : Mat2 A) : Mat2.one.mul M = M := by
  apply mat_ext <;> simp only [Mat2.mul, Mat2.one] <;> ring

lemma mul_one' {A : Type} [CommRing A] (M : Mat2 A) : M.mul Mat2.one = M := by
  apply mat_ext <;> simp only [Mat2.mul, Mat2.one] <;> ring

lemma det_mul {A : Type} [CommRing A] (M N : Mat2 A) : (M.mul N).det = M.det * N.det := by
  simp only [Mat2.mul, Mat2.det]; ring

lemma det_conj {A : Type} [CommRing A] (P : GL2 A) (N : Mat2 A) :
    ((P.inv.mat.mul N).mul P.mat).det = N.det := by
  rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, mul_inv_self]
  simp [Mat2.det, Mat2.one]

/-- from conjugated form back -/
lemma conj_eq {A : Type} [CommRing A] (P : GL2 A) (N M : Mat2 A)
    (h : (P.inv.mat.mul N).mul P.mat = M) : N.mul P.mat = P.mat.mul M := by
  rw [← h, ← mul_assoc', ← mul_assoc', mul_inv_self, one_mul']

lemma first_col {A : Type} [CommRing A] (P : GL2 A) (N : Mat2 A) (x : A)
    (h : N.mulVec (P.mat.a, P.mat.c) = (x * P.mat.a, x * P.mat.c)) :
    ((P.inv.mat.mul N).mul P.mat).a = x ∧ ((P.inv.mat.mul N).mul P.mat).c = 0 := by
  have e := inv_mul_self P
  have ea : (P.inv.mat.mul P.mat).a = 1 := by rw [e]; rfl
  have ec : (P.inv.mat.mul P.mat).c = 0 := by rw [e]; rfl
  simp only [Mat2.mul] at ea ec ⊢
  simp only [Mat2.mulVec, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · linear_combination P.inv.mat.a * h1 + P.inv.mat.b * h2 + x * ea
  · linear_combination P.inv.mat.c * h1 + P.inv.mat.d * h2 + x * ec

lemma local_unit_add {A : Type} [CommRing A] (hA : IsLocalCommRing A) (x y : A)
    (hx : IsUnit x) (hy : ¬ IsUnit y) : IsUnit (x + y) := by
  rcases hA.2 (x + y) (-y) (by simpa using hx) with h | h
  · exact h
  · exact absurd (by simpa using h.neg) hy

lemma part1 (I : Type) [Group I] (A : Type) [CommRing A] (hA : IsLocalCommRing A)
    (ρ : Rep2 I A) (χ : I → Aˣ) :
    IsOrdinary ρ χ ↔
      (∃ v : A × A, IsUnimodular v ∧
        ∀ g : I, (ρ.toFun g).mat.mulVec v = ((χ g).1 * v.1, (χ g).1 * v.2) ∧
          (ρ.toFun g).mat.det = (χ g).1) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨(P.mat.a, P.mat.c), ?_, fun g => ?_⟩
    · have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
      have hu : IsUnit (P.mat.a * P.mat.d + (-(P.mat.b * P.mat.c))) := by
        rw [← sub_eq_add_neg, hdet]; exact P.detUnit.isUnit
      rcases hA.2 _ _ hu with h | h
      · exact Or.inl (isUnit_of_mul_isUnit_left h)
      · exact Or.inr (isUnit_of_mul_isUnit_right (by simpa using h.neg))
    · obtain ⟨ha, hc, hd⟩ := hP g
      have e := conj_eq P (ρ.toFun g).mat _ rfl
      have e1 := congrArg Mat2.a e
      have e3 := congrArg Mat2.c e
      have edet := det_conj P (ρ.toFun g).mat
      simp only [Mat2.mul] at e1 e3 ha hc hd
      simp only [Mat2.mul, Mat2.det] at edet
      refine ⟨?_, ?_⟩
      · simp only [Mat2.mulVec, Prod.mk.injEq]
        rw [ha, hc] at e1 e3
        constructor
        · linear_combination e1
        · linear_combination e3
      · rw [Mat2.det, ← edet, ha, hc, hd]; ring
  · rintro ⟨v, hv, hg⟩
    have key : ∀ P : GL2 A, P.mat.a = v.1 → P.mat.c = v.2 → IsOrdinary ρ χ := by
      intro P hPa hPc
      refine ⟨P, fun g => ?_⟩
      have hfc := first_col P (ρ.toFun g).mat (χ g).1 (by rw [hPa, hPc]; exact (hg g).1)
      have edet := det_conj P (ρ.toFun g).mat
      refine ⟨hfc.1, hfc.2, ?_⟩
      have h2 : (χ g).1 * ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).d = (χ g).1 * 1 := by
        rw [(hg g).2] at edet
        unfold Mat2.det at edet
        rw [hfc.1, hfc.2] at edet
        linear_combination edet
      exact (Units.mul_right_inj (χ g)).mp h2
    rcases hv with hu | hu
    · exact key ⟨⟨v.1, 0, v.2, 1⟩, hu.unit, by simp [Mat2.det]⟩ rfl rfl
    · exact key ⟨⟨v.1, -1, v.2, 0⟩, hu.unit, by simp [Mat2.det]⟩ rfl rfl

lemma conj_eq2 {A : Type} [CommRing A] (P : GL2 A) (N M : Mat2 A)
    (h : (P.inv.mat.mul N).mul P.mat = M) : M.mul P.inv.mat = P.inv.mat.mul N := by
  rw [← h, mul_assoc', mul_inv_self, mul_one']

lemma part2 (I : Type) [Group I] (A : Type) [CommRing A]
    (ρ : Rep2 I A) (χ : I → Aˣ) (P : GL2 A)
    (hP : ∀ g : I,
        let M := (P.inv.mat.mul (ρ.toFun g).mat).mul P.mat
        M.a = (χ g).1 ∧ M.c = 0 ∧ M.d = 1)
    (h0 : ∃ g₀ : I, IsUnit ((χ g₀).1 - 1)) (w : A × A)
    (hw : ∀ g : I, (ρ.toFun g).mat.mulVec w = ((χ g).1 * w.1, (χ g).1 * w.2)) :
    ∃ t : A, w = (t * P.mat.a, t * P.mat.c) := by
  obtain ⟨g, hu⟩ := h0
  obtain ⟨ha, hc, hd⟩ := hP g
  have e := conj_eq2 P (ρ.toFun g).mat _ rfl
  have ec := congrArg Mat2.c e
  have ed := congrArg Mat2.d e
  simp only [Mat2.mul] at ec ed ha hc hd
  rw [hc, hd] at ec ed
  have hw' := hw g
  simp only [Mat2.mulVec, Prod.mk.injEq] at hw'
  obtain ⟨hw1, hw2⟩ := hw'
  have hPQ := mul_inv_self P
  have q1 := congrArg Mat2.a hPQ
  have q2 := congrArg Mat2.b hPQ
  have q3 := congrArg Mat2.c hPQ
  have q4 := congrArg Mat2.d hPQ
  simp only [Mat2.mul, Mat2.one] at q1 q2 q3 q4
  set Q := P.inv.mat
  have hu2 : ((χ g).1 - 1) * (Q.c * w.1 + Q.d * w.2) = 0 := by
    linear_combination (-w.1) * ec - w.2 * ed - Q.c * hw1 - Q.d * hw2
  have hu2' : Q.c * w.1 + Q.d * w.2 = 0 := (hu.mul_right_eq_zero).mp hu2
  refine ⟨Q.a * w.1 + Q.b * w.2, ?_⟩
  ext
  · simp only
    linear_combination (-w.1) * q1 - w.2 * q2 + P.mat.b * hu2'
  · simp only
    linear_combination (-w.1) * q3 - w.2 * q4 + P.mat.d * hu2'

lemma from_comm {A : Type} [CommRing A] (P : GL2 A) (N D : Mat2 A)
    (h : N.mul P.mat = P.mat.mul D) : (P.inv.mat.mul N).mul P.mat = D := by
  rw [mul_assoc', h, ← mul_assoc', inv_mul_self, one_mul']

lemma part3 (A : Type) [CommRing A] (hA : IsLocalCommRing A)
    (M : GL2 A) (χ₀ : Aˣ) (hdet : M.mat.det = χ₀.1) (htr : M.mat.trace = χ₀.1 + 1)
    (ha : IsUnit (M.mat.a - 1)) (hd : IsUnit (χ₀.1 - M.mat.d)) (hc : ¬ IsUnit M.mat.c) :
    ∃ P : GL2 A, (P.inv.mat.mul M.mat).mul P.mat = ⟨χ₀.1, 0, 0, 1⟩ := by
  unfold Mat2.det at hdet
  unfold Mat2.trace at htr
  have hd' : IsUnit (M.mat.d - χ₀.1) := by simpa using hd.neg
  have hu : IsUnit ((M.mat.d - χ₀.1) * (M.mat.a - 1) + -(M.mat.b * M.mat.c)) := by
    refine local_unit_add hA _ _ (hd'.mul ha) ?_
    intro h
    exact hc (isUnit_of_mul_isUnit_right (by simpa using h.neg))
  refine ⟨⟨⟨M.mat.d - χ₀.1, -M.mat.b, -M.mat.c, M.mat.a - 1⟩, hu.unit, ?_⟩, ?_⟩
  · simp only [Mat2.det, IsUnit.unit_spec]; ring
  · apply from_comm
    apply mat_ext <;> simp only [Mat2.mul]
    · linear_combination hdet - χ₀.1 * htr
    · ring
    · ring
    · linear_combination hdet - htr

lemma dn_ext {k : Type} {x y : DualNum k} (h1 : x.re = y.re) (h2 : x.eps = y.eps) : x = y := by
  cases x; cases y; simp_all

lemma dn_mul_re {k : Type} [CommRing k] (x y : DualNum k) : (x * y).re = x.re * y.re := rfl
lemma dn_mul_eps {k : Type} [CommRing k] (x y : DualNum k) :
    (x * y).eps = x.re * y.eps + x.eps * y.re := rfl
lemma dn_add_re {k : Type} [CommRing k] (x y : DualNum k) : (x + y).re = x.re + y.re := rfl
lemma dn_add_eps {k : Type} [CommRing k] (x y : DualNum k) : (x + y).eps = x.eps + y.eps := rfl
lemma dn_sub_re {k : Type} [CommRing k] (x y : DualNum k) : (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
lemma dn_sub_eps {k : Type} [CommRing k] (x y : DualNum k) : (x - y).eps = x.eps - y.eps := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
lemma dn_neg_re {k : Type} [CommRing k] (x : DualNum k) : (-x).re = -x.re := rfl
lemma dn_zero_re {k : Type} [CommRing k] : (0 : DualNum k).re = 0 := rfl
lemma dn_zero_eps {k : Type} [CommRing k] : (0 : DualNum k).eps = 0 := rfl
lemma dn_one_re {k : Type} [CommRing k] : (1 : DualNum k).re = 1 := rfl
lemma dn_one_eps {k : Type} [CommRing k] : (1 : DualNum k).eps = 0 := rfl

def rhoMat (k : Type) [CommRing k] (n : ℤ) : Mat2 (DualNum k) :=
  ⟨⟨1, (n : k)⟩, 0, 0, ⟨1, -(n : k)⟩⟩

lemma rhoMat_det (k : Type) [CommRing k] (n : ℤ) : (rhoMat k n).det = 1 := by
  apply dn_ext
  · simp only [rhoMat, Mat2.det, dn_sub_re, dn_mul_re, dn_zero_re, dn_one_re]; ring
  · simp only [rhoMat, Mat2.det, dn_sub_eps, dn_mul_eps, dn_mul_re, dn_zero_re, dn_zero_eps,
      dn_one_eps]; ring

def rhoRep (k : Type) [CommRing k] : Rep2 ZGroup (DualNum k) where
  toFun g := ⟨rhoMat k g.val, 1, by rw [rhoMat_det]; rfl⟩
  map_one := by
    have h1 : (1 : ZGroup).val = 0 := rfl
    apply mat_ext
    · apply dn_ext <;> simp [rhoMat, Mat2.one, dn_one_re, dn_one_eps, h1]
    · rfl
    · rfl
    · apply dn_ext <;> simp [rhoMat, Mat2.one, dn_one_re, dn_one_eps, h1]
  map_mul g h := by
    have hv : (g * h).val = g.val + h.val := rfl
    simp only [hv]
    apply mat_ext <;> simp only [rhoMat, Mat2.mul] <;> apply dn_ext <;>
      simp only [dn_add_re, dn_add_eps, dn_mul_re, dn_mul_eps, dn_zero_re, dn_zero_eps,
        Int.cast_add] <;> ring

lemma part4 (k : Type) [CommRing k] (hk : (1 : k) ≠ 0) :
    ∃ ρ : Rep2 ZGroup (DualNum k),
      (∀ g : ZGroup, matRed (ρ.toFun g).mat = Mat2.one) ∧
      (∀ g : ZGroup, (ρ.toFun g).mat.det = 1) ∧
      ¬ IsOrdinary ρ (fun _ => 1) := by
  refine ⟨rhoRep k, fun g => rfl, fun g => rhoMat_det k g.val, ?_⟩
  rintro ⟨P, hP⟩
  obtain ⟨ha, hc, hd⟩ := hP ⟨1⟩
  have e := conj_eq P ((rhoRep k).toFun ⟨1⟩).mat _ rfl
  have e1 := congrArg (fun M => (Mat2.a M).eps) e
  have e3 := congrArg (fun M => (Mat2.c M).eps) e
  simp only [Mat2.mul] at e1 e3 ha hc hd
  rw [ha, hc] at e1 e3
  simp only [rhoRep, rhoMat, dn_add_eps, dn_mul_eps, dn_mul_re, dn_zero_re, dn_zero_eps,
    dn_one_re, dn_one_eps, Int.cast_one, Units.val_one] at e1 e3
  have hPa : P.mat.a.re = 0 := by linear_combination e1
  have hPc : P.mat.c.re = 0 := by linear_combination -e3
  have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
  have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
  have h1 := congrArg DualNum.re hdet
  have h2 := congrArg DualNum.re hinv
  rw [dn_sub_re, dn_mul_re, dn_mul_re, hPa, hPc] at h1
  rw [dn_mul_re, ← h1, dn_one_re] at h2
  apply hk
  rw [← h2]; ring

end OMA.S_mo_473025.Pf

theorem OMA.solution : type_of% @OMA.S_mo_473025.main :=
  ⟨fun I _ A _ hA ρ χ => OMA.S_mo_473025.Pf.part1 I A hA ρ χ,
   fun I _ A _ ρ χ P hP h0 w hw => OMA.S_mo_473025.Pf.part2 I A ρ χ P hP h0 w hw,
   fun A _ hA M χ₀ h1 h2 h3 h4 h5 => OMA.S_mo_473025.Pf.part3 A hA M χ₀ h1 h2 h3 h4 h5,
   fun k _ hk => OMA.S_mo_473025.Pf.part4 k hk⟩

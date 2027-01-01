import OMAStatements.S_mo_118045_c2
import Mathlib

namespace P118045
open OMA.S_mo_118045_c2

variable {C : Type} {P : AddSubgroup (C →₀ ℤ)} (hP : P ≤ (divDeg C).ker)

private lemma crs_apply (a b x : CH P) : cross hP a b x = pair hP x a • b := rfl

private lemma deg_pt (e : C) :
    deg hP (QuotientAddGroup.mk (Finsupp.single e 1) : Pic P) = 1 := by
  show divDeg C (Finsupp.single e 1) = 1
  simp [divDeg]

private lemma comp (a b c d : CH P) :
    cross hP c d * cross hP a b = pair hP b c • cross hP a d := by
  ext1 x
  show cross hP c d (cross hP a b x) = pair hP b c • cross hP a d x
  rw [crs_apply, crs_apply, crs_apply, smul_smul]
  congr 1
  simp only [pair, Prod.smul_fst, Prod.smul_snd, map_zsmul, smul_eq_mul]
  ring

private lemma pww : pair hP (whole : CH P) whole = 0 := by simp [pair, whole]
private lemma ppp (e : C) : pair hP (pt e : CH P) (pt e) = 0 := by simp [pair, pt]
private lemma pwp (e : C) : pair hP (whole : CH P) (pt e) = 1 := by
  simp [pair, whole, pt, deg_pt]
private lemma ppw (e : C) : pair hP (pt e : CH P) whole = 1 := by
  simp [pair, whole, pt, deg_pt]

private lemma tr11 {R : Type} [Ring R] {p q : R} (a : p * p = p) (b : q * q = q) (c : p * q = 0)
    (d : q * p = 0) : (1 - p - q) * (1 - p - q) = 1 - p - q := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, a, b, c, d]; abel

private lemma tr1 {R : Type} [Ring R] {p q : R} (a : p * p = p) (c : p * q = 0) :
    p * (1 - p - q) = 0 := by
  simp [mul_sub, a, c]

private lemma tr2 {R : Type} [Ring R] {p q : R} (a : p * p = p) (c : q * p = 0) :
    (1 - p - q) * p = 0 := by
  simp [sub_mul, a, c]

private lemma tr3 {R : Type} [Ring R] {p q : R} (b : q * q = q) (c : q * p = 0) :
    q * (1 - p - q) = 0 := by
  simp [mul_sub, b, c]

private lemma tr4 {R : Type} [Ring R] {p q : R} (b : q * q = q) (c : p * q = 0) :
    (1 - p - q) * q = 0 := by
  simp [sub_mul, b, c]

private lemma p1_apply (e : C) (x : CH P) : π hP e 1 x =
    (0, x.2 - deg hP x.2 • (QuotientAddGroup.mk (Finsupp.single e 1) : Pic P)) := by
  show x - cross hP (pt e) whole x - cross hP whole (pt e) x = _
  rw [crs_apply, crs_apply]
  ext1
  · simp [pair, whole, pt, deg_pt]
  · simp [pair, whole, pt, deg_pt]

end P118045

theorem OMA.solution : type_of% @OMA.S_mo_118045_c2.main := by
  open OMA.S_mo_118045_c2 P118045 in
  intro C P hP
  refine ⟨comp hP, fun e => ?_, fun e e' => ?_⟩
  · have h00 : cross hP (pt e) whole * cross hP (pt e) whole = cross hP (pt e) whole := by
      rw [comp, pwp, one_zsmul]
    have h22 : cross hP whole (pt e) * cross hP whole (pt e) = cross hP whole (pt e) := by
      rw [comp, ppw, one_zsmul]
    have h02 : cross hP (pt e) whole * cross hP whole (pt e) = 0 := by
      rw [comp, ppp, zero_zsmul]
    have h20 : cross hP whole (pt e) * cross hP (pt e) whole = 0 := by
      rw [comp, pww, zero_zsmul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact h00
      · exact tr11 (R := AddMonoid.End (CH P)) h00 h22 h02 h20
      · exact h22
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact tr1 (R := AddMonoid.End (CH P)) h00 h02
      · exact h02
      · exact tr2 (R := AddMonoid.End (CH P)) h00 h20
      · exact tr4 (R := AddMonoid.End (CH P)) h22 h02
      · exact h20
      · exact tr3 (R := AddMonoid.End (CH P)) h22 h20
    · rw [Fin.sum_univ_three]
      show cross hP (pt e) whole + (1 - cross hP (pt e) whole - cross hP whole (pt e))
        + cross hP whole (pt e) = 1
      abel
    · intro x
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨_, crs_apply hP _ _ y⟩
      · rintro ⟨n, rfl⟩
        refine ⟨n • whole, ?_⟩
        rw [map_zsmul]
        congr 1
        show cross hP (pt e) whole whole = whole
        rw [crs_apply, pwp, one_zsmul]
    · intro x
      constructor
      · rintro ⟨y, rfl⟩
        rw [p1_apply]
        exact ⟨rfl, by simp [deg_pt]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨x, ?_⟩
        rw [p1_apply, h2, zero_zsmul, sub_zero, ← h1]
    · intro x
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨_, crs_apply hP _ _ y⟩
      · rintro ⟨n, rfl⟩
        refine ⟨n • pt e, ?_⟩
        rw [map_zsmul]
        congr 1
        show cross hP whole (pt e) (pt e) = pt e
        rw [crs_apply, ppw, one_zsmul]
  · have key : (QuotientAddGroup.mk (Finsupp.single e 1) : Pic P)
        = QuotientAddGroup.mk (Finsupp.single e' 1) ↔
        Finsupp.single e 1 - Finsupp.single e' 1 ∈ P := by
      rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
    rw [← key]
    constructor
    · intro h
      have := congrArg Prod.snd (DFunLike.congr_fun h (pt e))
      rw [p1_apply, p1_apply] at this
      simp only [pt, deg_pt, one_zsmul, sub_self] at this
      exact sub_eq_zero.1 this.symm
    · intro h
      ext1 x
      rw [p1_apply, p1_apply, h]

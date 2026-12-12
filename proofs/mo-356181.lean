import OMAStatements.S_mo_356181
import Mathlib
-- Credit: @pankajarm

open ComplexConjugate

namespace OMA.X188w1A

structure Tw where
  a : ℂ
  x : ℂ

theorem twext {p q : Tw} (h1 : p.a = q.a) (h2 : p.x = q.x) : p = q := by
  cases p; cases q; simp_all

instance : Zero Tw := ⟨⟨0, 0⟩⟩
instance : One Tw := ⟨⟨1, 0⟩⟩
instance : Add Tw := ⟨fun p q => ⟨p.a + q.a, p.x + q.x⟩⟩
instance : Neg Tw := ⟨fun p => ⟨-p.a, -p.x⟩⟩
instance : Sub Tw := ⟨fun p q => ⟨p.a - q.a, p.x - q.x⟩⟩
instance : Mul Tw := ⟨fun p q => ⟨p.a * q.a, p.a * q.x + p.x * conj q.a⟩⟩

@[simp] lemma zero_a : (0 : Tw).a = 0 := rfl
@[simp] lemma zero_x : (0 : Tw).x = 0 := rfl
@[simp] lemma one_a : (1 : Tw).a = 1 := rfl
@[simp] lemma one_x : (1 : Tw).x = 0 := rfl
@[simp] lemma add_a (p q : Tw) : (p + q).a = p.a + q.a := rfl
@[simp] lemma add_x (p q : Tw) : (p + q).x = p.x + q.x := rfl
@[simp] lemma neg_a (p : Tw) : (-p).a = -p.a := rfl
@[simp] lemma neg_x (p : Tw) : (-p).x = -p.x := rfl
@[simp] lemma sub_a (p q : Tw) : (p - q).a = p.a - q.a := rfl
@[simp] lemma sub_x (p q : Tw) : (p - q).x = p.x - q.x := rfl
@[simp] lemma mul_a (p q : Tw) : (p * q).a = p.a * q.a := rfl
@[simp] lemma mul_x (p q : Tw) : (p * q).x = p.a * q.x + p.x * conj q.a := rfl

instance twRing : Ring Tw where
  add_assoc p q r := by refine twext ?_ ?_ <;> simp [add_assoc]
  zero_add p := by refine twext ?_ ?_ <;> simp
  add_zero p := by refine twext ?_ ?_ <;> simp
  add_comm p q := by refine twext ?_ ?_ <;> simp [add_comm]
  mul_assoc p q r := by refine twext ?_ ?_ <;> simp [map_mul] <;> ring
  one_mul p := by refine twext ?_ ?_ <;> simp
  mul_one p := by refine twext ?_ ?_ <;> simp
  zero_mul p := by refine twext ?_ ?_ <;> simp
  mul_zero p := by refine twext ?_ ?_ <;> simp
  left_distrib p q r := by refine twext ?_ ?_ <;> simp <;> ring
  right_distrib p q r := by refine twext ?_ ?_ <;> simp <;> ring
  neg_add_cancel p := by refine twext ?_ ?_ <;> simp
  sub_eq_add_neg p q := by refine twext ?_ ?_ <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

end OMA.X188w1A

open OMA.S_mo_356181 in
theorem OMA.X188w1A.part1 (R : Type) [Ring R] (J : R → Prop) (hJ : IsTwoSidedIdeal J)
    (h1 : ¬ J 1) :
    (IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1) := by
  classical
  constructor
  · rintro ⟨-, -, hL, hR⟩ r hr
    have hl : ∃ s, s * r = 1 := by
      by_contra hne
      push Not at hne
      apply hr
      refine hL (fun y => ∃ s, y = s * r) ⟨⟨0, by simp⟩, ?_, ?_, ?_⟩ ?_ r ⟨1, by simp⟩
      · rintro x y ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, by rw [add_mul]⟩
      · rintro x ⟨s, rfl⟩; exact ⟨-s, by rw [neg_mul]⟩
      · rintro q x ⟨s, rfl⟩; exact ⟨q * s, by rw [mul_assoc]⟩
      · rintro ⟨s, hs⟩; exact hne s hs.symm
    have hr' : ∃ s, r * s = 1 := by
      by_contra hne
      push Not at hne
      apply hr
      refine hR (fun y => ∃ s, y = r * s) ⟨⟨0, by simp⟩, ?_, ?_, ?_⟩ ?_ r ⟨1, by simp⟩
      · rintro x y ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, by rw [mul_add]⟩
      · rintro x ⟨s, rfl⟩; exact ⟨-s, by rw [mul_neg]⟩
      · rintro q x ⟨s, rfl⟩; exact ⟨s * q, by rw [mul_assoc]⟩
      · rintro ⟨s, hs⟩; exact hne s hs.symm
    obtain ⟨s, hs⟩ := hl
    obtain ⟨t, ht⟩ := hr'
    have : s = t := by
      calc s = s * (r * t) := by rw [ht, mul_one]
        _ = (s * r) * t := by rw [mul_assoc]
        _ = t := by rw [hs, one_mul]
    subst this
    exact ⟨s, ht, hs⟩
  · intro hu
    refine ⟨hJ, h1, ?_, ?_⟩
    · intro I hI hI1 x hx
      by_contra hJx
      obtain ⟨s, -, hs⟩ := hu x hJx
      exact hI1 (hs ▸ hI.2.2.2 s x hx)
    · intro I hI hI1 x hx
      by_contra hJx
      obtain ⟨s, hs, -⟩ := hu x hJx
      exact hI1 (hs ▸ hI.2.2.2 s x hx)

open OMA.S_mo_356181 in
theorem OMA.X188w1A.part2 (A : Type) [CommRing A] (J S : A → Prop) (f : A → A)
    (h : IsLeftQuotIso J S f) : IsBimoduleQuotIso J S f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5⟩, h1, h2, ?_, h4, h5⟩
  intro r x
  rw [mul_comm, h3, mul_comm]

open OMA.S_mo_356181 OMA.X188w1A ComplexConjugate in
theorem OMA.X188w1A.part3 : ∃ (R : Type) (_ : Ring R) (J : R → Prop),
      IsUniqueMaxIdeal J ∧
      IsUniqueMinIdeal J ∧
      (∃ fL : R → R, IsLeftQuotIso J J fL) ∧
      (∃ fR : R → R, IsRightQuotIso J J fR) ∧
      ¬ ∃ fBi : R → R, IsBimoduleQuotIso J J fBi := by
  classical
  have hJ : IsTwoSidedIdeal (fun p : Tw => p.a = 0) := by
    refine ⟨⟨by simp, ?_, ?_, ?_⟩, ⟨by simp, ?_, ?_, ?_⟩⟩ <;> intros <;> simp_all
  have hJ1 : ¬ (fun p : Tw => p.a = 0) 1 := by simp
  have hunit : ∀ r : Tw, ¬ r.a = 0 → ∃ s : Tw, r * s = 1 ∧ s * r = 1 := by
    intro r hr
    refine ⟨⟨r.a⁻¹, -(r.x * conj r.a⁻¹) / r.a⟩, ?_, ?_⟩
    · refine twext ?_ ?_ <;> simp [hr]; field_simp; ring
    · have : conj r.a ≠ 0 := by simpa using hr
      refine twext ?_ ?_ <;> simp [hr]
      field_simp
      try ring
  refine ⟨Tw, twRing, fun p => p.a = 0, (part1 Tw _ hJ hJ1).2 hunit, ?_, ?_, ?_, ?_⟩
  · refine ⟨hJ, ⟨⟨0, 1⟩, rfl, ?_⟩, ?_, ?_⟩
    · intro h; have := congrArg Tw.x h; simp at this
    · rintro I hI ⟨y, hy, hy0⟩ s hs
      by_cases hya : y.a = 0
      · have hyx : y.x ≠ 0 := by
          intro h; exact hy0 (twext hya h)
        have := hI.2.2.2 ⟨s.x / y.x, 0⟩ y hy
        convert this using 1
        refine twext ?_ ?_ <;> simp [hya, hs, hyx]
      · obtain ⟨t, -, ht⟩ := hunit y hya
        have h1 : I 1 := ht ▸ hI.2.2.2 t y hy
        have := hI.2.2.2 s 1 h1
        simpa using this
    · rintro I hI ⟨y, hy, hy0⟩ s hs
      by_cases hya : y.a = 0
      · have hyx : y.x ≠ 0 := by
          intro h; exact hy0 (twext hya h)
        have := hI.2.2.2 ⟨conj (s.x / y.x), 0⟩ y hy
        convert this using 1
        refine twext ?_ ?_ <;> simp [hya, hs, hyx, mul_div_cancel₀]
      · obtain ⟨t, ht, -⟩ := hunit y hya
        have h1 : I 1 := ht ▸ hI.2.2.2 t y hy
        have := hI.2.2.2 s 1 h1
        simpa using this
  · refine ⟨fun p => ⟨0, p.a⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; rfl
    · intro x y; refine twext ?_ ?_ <;> simp
    · intro r x; refine twext ?_ ?_ <;> simp
    · intro x; constructor
      · intro h; simpa using congrArg Tw.x h
      · intro h; refine twext ?_ ?_ <;> simp [h]
    · intro s hs; exact ⟨⟨s.x, 0⟩, by refine twext ?_ ?_ <;> simp [hs]⟩
  · refine ⟨fun p => ⟨0, conj p.a⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; rfl
    · intro x y; refine twext ?_ ?_ <;> simp
    · intro r x; refine twext ?_ ?_ <;> simp
    · intro x; constructor
      · intro h; simpa using congrArg Tw.x h
      · intro h; refine twext ?_ ?_ <;> simp [h]
    · intro s hs; exact ⟨⟨conj s.x, 0⟩, by refine twext ?_ ?_ <;> simp [hs]⟩
  · rintro ⟨f, ⟨-, -, hl, hk, -⟩, ⟨hS, -, hr, -, -⟩⟩
    have hc : (f 1).a = 0 := hS 1
    have hc0 : (f 1).x ≠ 0 := by
      intro h
      exact hJ1 ((hk 1).1 (twext hc h))
    have e : f (⟨Complex.I, 0⟩ * 1) = f (1 * ⟨Complex.I, 0⟩) := by simp
    rw [hl, hr] at e
    have := congrArg Tw.x e
    simp [hc] at this
    apply hc0
    have h2 : (2 * Complex.I) * (f 1).x = 0 := by linear_combination this
    simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_356181.main :=
  ⟨OMA.X188w1A.part1, OMA.X188w1A.part2, OMA.X188w1A.part3⟩

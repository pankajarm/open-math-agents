import OMAStatements.S_mo_256361
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace OMA.X274w3A

theorem coeff0_CX_mul {R : Type} [CommRing R] (a : Polynomial (Polynomial R)) :
    (C X * a).coeff 0 = X * a.coeff 0 := by
  simp

theorem X_dvd_of_X_dvd_CX_mul {R : Type} [CommRing R] [IsDomain R]
    (a : Polynomial (Polynomial R)) (h : (X : Polynomial (Polynomial R)) ∣ C X * a) :
    (X : Polynomial (Polynomial R)) ∣ a := by
  rw [Polynomial.X_dvd_iff] at h ⊢
  rw [coeff0_CX_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero

theorem decomp {R : Type} [CommRing R] (f : Polynomial R) :
    ∃ g : Polynomial R, f = C (f.coeff 0) + X * g := by
  have : (X : Polynomial R) ∣ f - C (f.coeff 0) := by
    rw [Polynomial.X_dvd_iff]; simp
  obtain ⟨g, hg⟩ := this
  exact ⟨g, by rw [← hg]; ring⟩

theorem part2 {R : Type} [CommRing R] (f : OMA.S_mo_256361.S R) :
    OMA.S_mo_256361.diag f = 0 ↔ ∃ a b : OMA.S_mo_256361.S R,
      f = OMA.S_mo_256361.u * a + OMA.S_mo_256361.v * b := by
  unfold OMA.S_mo_256361.diag OMA.S_mo_256361.u OMA.S_mo_256361.v
  constructor
  · intro h
    obtain ⟨g, hg⟩ := decomp f
    obtain ⟨h1, hh⟩ := decomp (f.coeff 0)
    rw [h, map_zero, zero_add] at hh
    refine ⟨C h1, g, ?_⟩
    rw [hg, hh]; simp
  · rintro ⟨a, b, rfl⟩
    simp

theorem part3 {R : Type} [CommRing R] [IsDomain R] (a b : OMA.S_mo_256361.S R) :
    OMA.S_mo_256361.u * a + OMA.S_mo_256361.v * b = 0 ↔
      ∃ t : OMA.S_mo_256361.S R, a = -OMA.S_mo_256361.v * t ∧ b = OMA.S_mo_256361.u * t := by
  unfold OMA.S_mo_256361.u OMA.S_mo_256361.v
  constructor
  · intro h
    have hd : (X : Polynomial (Polynomial R)) ∣ C X * a := by
      refine ⟨-b, ?_⟩
      linear_combination h
    obtain ⟨a', rfl⟩ := X_dvd_of_X_dvd_CX_mul a hd
    have : (X : Polynomial (Polynomial R)) * (C X * a' + b) = 0 := by linear_combination h
    have hb : C X * a' + b = 0 := (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
    refine ⟨-a', by ring, by linear_combination hb⟩
  · rintro ⟨t, rfl, rfl⟩; ring

theorem part5 {R : Type} [CommRing R] [IsDomain R] (a b : OMA.S_mo_256361.S R) :
    -OMA.S_mo_256361.v * a + OMA.S_mo_256361.u * b = 0 ↔
      ∃ t : OMA.S_mo_256361.S R, a = OMA.S_mo_256361.u * t ∧ b = OMA.S_mo_256361.v * t := by
  unfold OMA.S_mo_256361.u OMA.S_mo_256361.v
  constructor
  · intro h
    have hd : (X : Polynomial (Polynomial R)) ∣ C X * b := by
      refine ⟨a, ?_⟩
      linear_combination h
    obtain ⟨b', rfl⟩ := X_dvd_of_X_dvd_CX_mul b hd
    have : (X : Polynomial (Polynomial R)) * (C X * b' - a) = 0 := by linear_combination h
    have hb : C X * b' - a = 0 := (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
    refine ⟨b', by linear_combination -hb, by ring⟩
  · rintro ⟨t, rfl, rfl⟩; ring

theorem allParts : ∀ (R : Type) [CommRing R] [IsDomain R],
    Function.Surjective (OMA.S_mo_256361.diag (R := R)) ∧
    (∀ f : OMA.S_mo_256361.S R, OMA.S_mo_256361.diag f = 0 ↔ ∃ a b : OMA.S_mo_256361.S R,
      f = OMA.S_mo_256361.u * a + OMA.S_mo_256361.v * b) ∧
    (∀ a b : OMA.S_mo_256361.S R, OMA.S_mo_256361.u * a + OMA.S_mo_256361.v * b = 0 ↔
      ∃ t : OMA.S_mo_256361.S R, a = -OMA.S_mo_256361.v * t ∧ b = OMA.S_mo_256361.u * t) ∧
    Function.Injective (fun t : OMA.S_mo_256361.S R =>
      (-OMA.S_mo_256361.v * t, OMA.S_mo_256361.u * t)) ∧
    (∀ a b : OMA.S_mo_256361.S R, -OMA.S_mo_256361.v * a + OMA.S_mo_256361.u * b = 0 ↔
      ∃ t : OMA.S_mo_256361.S R, a = OMA.S_mo_256361.u * t ∧ b = OMA.S_mo_256361.v * t) ∧
    ¬ Nonempty (R ≃ {t : OMA.S_mo_256361.S R //
      OMA.S_mo_256361.u * t = 0 ∧ OMA.S_mo_256361.v * t = 0}) := by
  intro R _ _
  refine ⟨?_, part2, part3, ?_, part5, ?_⟩
  · intro r
    exact ⟨C (C r), by simp [OMA.S_mo_256361.diag]⟩
  · intro s t hst
    have h := congrArg Prod.snd hst
    simp only [OMA.S_mo_256361.u] at h
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero) h
  · rintro ⟨e⟩
    have hsub : Subsingleton {t : OMA.S_mo_256361.S R //
        OMA.S_mo_256361.u * t = 0 ∧ OMA.S_mo_256361.v * t = 0} := by
      constructor
      rintro ⟨s, hs1, hs2⟩ ⟨t, ht1, ht2⟩
      simp only [OMA.S_mo_256361.v] at hs2 ht2
      have h1 : s = 0 := (mul_eq_zero.mp hs2).resolve_left Polynomial.X_ne_zero
      have h2 : t = 0 := (mul_eq_zero.mp ht2).resolve_left Polynomial.X_ne_zero
      subst h1 h2; rfl
    exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))

end OMA.X274w3A

theorem OMA.solution : type_of% @OMA.S_mo_256361.main := OMA.X274w3A.allParts

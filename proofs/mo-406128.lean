import OMAStatements.S_mo_406128
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

namespace OMA.X406128

/-- The polynomial `1 + X 0` in two variables over `ℚ`. -/
noncomputable abbrev q : MvPolynomial (Fin 2) ℚ := 1 + X 0

theorem q_ne_zero : q ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h
  simp at this

theorem totalDegree_q : q.totalDegree = 1 := by
  unfold q
  rw [totalDegree_add_eq_right_of_totalDegree_lt] <;> simp [totalDegree_X]

theorem poly_notsq (a b : MvPolynomial (Fin 2) ℚ) (h : a ^ 2 = q * b ^ 2) : b = 0 := by
  by_contra hb
  have ha : a ≠ 0 := by
    rintro rfl
    have : q * b ^ 2 = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact q_ne_zero h1
    · exact hb (pow_eq_zero_iff (by norm_num) |>.mp h1)
  have h2 := congrArg MvPolynomial.totalDegree h
  rw [sq, sq, totalDegree_mul_of_isDomain ha ha, totalDegree_mul_of_isDomain q_ne_zero
    (mul_ne_zero hb hb), totalDegree_mul_of_isDomain hb hb, totalDegree_q] at h2
  omega

theorem loc_notsq (h : MvPolynomial (Fin 2) ℚ) (hh : h ≠ 0)
    (a b : Localization.Away h)
    (hab : a ^ 2 = algebraMap _ (Localization.Away h) q * b ^ 2) : b = 0 := by
  have hle : Submonoid.powers h ≤ nonZeroDivisors (MvPolynomial (Fin 2) ℚ) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h)) :=
    IsLocalization.injective _ hle
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers h) a
  obtain ⟨⟨y, t⟩, hy⟩ := IsLocalization.surj (Submonoid.powers h) b
  simp only at hx hy
  have key : algebraMap _ (Localization.Away h) ((x * t) ^ 2) =
      algebraMap _ (Localization.Away h) (q * (y * s) ^ 2) := by
    simp only [map_pow, map_mul]
    rw [← hx, ← hy]
    calc (a * algebraMap _ _ (s : MvPolynomial (Fin 2) ℚ) * algebraMap _ _ (t : MvPolynomial (Fin 2) ℚ)) ^ 2
        = a ^ 2 * (algebraMap _ _ (s : MvPolynomial (Fin 2) ℚ) * algebraMap _ _ (t : MvPolynomial (Fin 2) ℚ)) ^ 2 := by ring
      _ = _ := by rw [hab]; ring
  have hys := poly_notsq _ _ (hinj key)
  have hs : (s : MvPolynomial (Fin 2) ℚ) ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨_, hle s.2⟩
  have hy0 : y = 0 := by
    rcases mul_eq_zero.mp hys with h1 | h1
    · exact h1
    · exact absurd h1 hs
  rw [hy0, map_zero] at hy
  have hu : IsUnit (algebraMap _ (Localization.Away h) (t : MvPolynomial (Fin 2) ℚ)) :=
    IsLocalization.map_units _ t
  exact (hu.mul_left_eq_zero).mp hy

theorem quad_ext {A : Type} [CommRing A] {f : A} (x y : OMA.S_mo_406128.QuadCover A f)
    (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

theorem quad_domain (h : MvPolynomial (Fin 2) ℚ) (hh : h ≠ 0) :
    IsDomain (OMA.S_mo_406128.QuadCover (Localization.Away h)
      (algebraMap _ (Localization.Away h) q)) := by
  have hle : Submonoid.powers h ≤ nonZeroDivisors (MvPolynomial (Fin 2) ℚ) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh
  haveI : IsDomain (Localization.Away h) := IsLocalization.isDomain_localization hle
  set f := algebraMap _ (Localization.Away h) q
  have norm_zero : ∀ x : OMA.S_mo_406128.QuadCover (Localization.Away h) f,
      x.re ^ 2 - f * x.im ^ 2 = 0 → x = 0 := by
    intro x hx
    have him : x.im = 0 := loc_notsq h hh x.re x.im (by linear_combination hx)
    have hre : x.re = 0 := by
      rw [him] at hx
      have hx2 : x.re ^ 2 = 0 := by linear_combination hx
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hx2
    exact quad_ext _ _ hre him
  haveI : Nontrivial (OMA.S_mo_406128.QuadCover (Localization.Away h) f) := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro e
    have := congrArg OMA.S_mo_406128.QuadCover.re e
    exact zero_ne_one this
  haveI : NoZeroDivisors (OMA.S_mo_406128.QuadCover (Localization.Away h) f) := by
    constructor
    intro x y hxy
    have h1 : (x * y).re = 0 := by rw [hxy]; rfl
    have h2 : (x * y).im = 0 := by rw [hxy]; rfl
    change x.re * y.re + f * x.im * y.im = 0 at h1
    change x.re * y.im + x.im * y.re = 0 at h2
    have hN : (x.re ^ 2 - f * x.im ^ 2) * (y.re ^ 2 - f * y.im ^ 2) = 0 := by
      linear_combination (x.re * y.re + f * x.im * y.im - 0) * h1 -
        f * (x.re * y.im + x.im * y.re) * h2
    rcases mul_eq_zero.mp hN with h3 | h3
    · exact Or.inl (norm_zero x h3)
    · exact Or.inr (norm_zero y h3)
  exact NoZeroDivisors.to_isDomain _

end OMA.X406128

open OMA.X406128 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406128.main) := by
  intro H
  obtain ⟨g, hg0, hg⟩ := H ℚ (by norm_num) 2 le_rfl
  have hh : MvPolynomial.eval 0 (g * q) ≠ 0 := by simpa [q] using hg0
  have hne : g * q ≠ 0 := by
    rintro e; rw [e] at hh; simp at hh
  refine hg (g * q) hh (dvd_mul_right _ _) (algebraMap _ _ q) ?_ (quad_domain _ hne)
  have hu : IsUnit (algebraMap _ (Localization.Away (g * q)) (g * q)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

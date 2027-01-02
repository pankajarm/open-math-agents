import OMAStatements.S_arxiv_1908_10766_c2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_1908_10766_c2

private theorem deficit (P T a R : ℝ) :
    coeff P T * (R-a)^2 * (R^2+2*R*a+3*a^2) =
      coeff P T * (R^4 - 4*R*a^3 + 3*a^4) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10766_c2.main := by
  intro P T V hP hT ht hV
  have hp : 0 < P := by linarith
  have hc : 0 < coeff P T := by unfold coeff; positivity
  have hlt : coeff P T < 2*P := by
    have : T < 2 := by nlinarith
    unfold coeff
    linarith
  let a := Real.sqrt (Real.sqrt (4*V/(3*coeff P T)))
  have ha : 0 < a := by unfold a; positivity
  have h4 : 3 * coeff P T * a^4 = 4*V := by
    have h : a^4 = 4*V/(3*coeff P T) := by
      unfold a
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [h, mul_div_cancel₀ _ (by positivity)]
  have hv : area P T a 0 (T*a/2) = V := by
    unfold area
    rw [div_pow, mul_pow T, ht]
    unfold coeff at h4
    linarith only [h4]
  have hvp : perimeter P T a 0 (T*a/2) = 4 * coeff P T * a^3 := by
    unfold perimeter coeff
    rw [div_pow, mul_pow T, ht]
    ring
  refine ⟨a, ha, hv, ?_, ?_⟩
  · intro R u h hR hr hl
    have hd : R * (perimeter P T R u h - perimeter P T a 0 (T*a/2)) =
        coeff P T * (R-a)^2 * (R^2+2*R*a+3*a^2) := by
      rw [deficit, hvp]
      unfold area at hr hl
      unfold perimeter coeff
      unfold coeff at h4
      linarith only [hr, hl, h4]
    refine ⟨hd, ?_, ?_⟩
    · apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ hR
      rw [hd]
      positivity
    constructor
    · intro he
      have heq : R = a := by
        by_contra hn
        have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
        have hpos : 0 < coeff P T * (R-a)^2 * (R^2+2*R*a+3*a^2) := by positivity
        rw [he, sub_self, mul_zero] at hd
        exact (ne_of_gt hpos) hd.symm
      subst R
      have hu : u = 0 := by
        have hz : 4*(P/3+3*T/8)*a^3*u = 0 := by
          unfold area at hr hl
          linarith only [hr,hl]
        exact (mul_eq_zero.mp hz).resolve_left (by positivity)
      subst u
      have hh : (2*P/3+T/4)*a^2*(h^2-(T*a/2)^2) = 0 := by
        unfold area at hr hv
        linarith only [hr,hv]
      exact ⟨rfl, rfl, sq_eq_sq_iff_eq_or_eq_neg.mp
        (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity)))⟩
    · rintro ⟨rfl,rfl,rfl|rfl⟩
      · rfl
      · simp [perimeter]
  · intro r d s e hr _ hs _ hrd hse
    have one (x y : ℝ) (hx : 0 < x) (hxy : diskA P x y = V) :
        perimeter P T a 0 (T*a/2) < 2 * diskP P x y := by
      apply lt_of_mul_lt_mul_left _ hx.le
      rw [hvp]
      have hdef : 0 ≤ coeff P T * (x-a)^2 * (x^2+2*x*a+3*a^2) := by positivity
      rw [deficit] at hdef
      unfold diskA at hxy
      unfold diskP
      linarith only [hxy, h4, hdef, mul_lt_mul_of_pos_right hlt (show 0 < x^4 by positivity)]
    linarith only [one r d hr hrd, one s e hs hse]

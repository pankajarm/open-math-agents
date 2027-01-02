import OMAStatements.S_mo_219943_c2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_219943_c2

private lemma pell12 (n : ℕ) :
    ∃ p q : ℕ, 0 < p ∧ n < q ∧ (p+q)^2 = 3*q^2 + 1 := by
  induction n with
  | zero => exact ⟨1,1,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨p,q,hp,hq,h⟩ := ih
    refine ⟨p+2*q,p+3*q,by omega,by omega,?_⟩
    calc
      _ = 3*(p+3*q)^2 + 1 := by nlinarith

private lemma reduced12 (p q : ℕ) (h : (p+q)^2 = 3*q^2 + 1) : p.Coprime q := by
  have a : p.gcd q ∣ (p+q)^2 :=
    dvd_pow (dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)) (by decide)
  have b : p.gcd q ∣ 3*q^2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right p q) (by decide)) _
  rw [h, Nat.dvd_add_right b] at a
  exact Nat.dvd_one.mp a

private lemma factor12 (r u v : ℝ) (hr : r^2 = 3) (hv : 0 < v) :
    (u/v - (r-1)) * v^2 * (u/v + 1 + r) = (u+v)^2 - 3*v^2 := by
  rw [← hr]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_219943_c2.main := by
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by unfold r; positivity
  have hr3 : 3 < 2*r := by nlinarith
  refine ⟨?_,hr3,⟨by positivity,?_⟩,?_⟩
  · intro t
    change 0 < t ∧ 1 / (1 + 1 / (2 + t)) = t ↔ t = r - 1
    constructor
    · rintro ⟨h,hfix⟩
      field_simp at hfix
      nlinarith
    · rintro rfl
      have h : 0 < r-1 := by linarith
      refine ⟨h,?_⟩
      field_simp
      nlinarith
  · intro n
    obtain ⟨p,q,hp,hq,he⟩ := pell12 n
    refine ⟨p,q,hp,hq,reduced12 p q he,?_⟩
    have v : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
    have he' : ((p:ℝ)+q)^2 = 3*(q:ℝ)^2+1 := by exact_mod_cast he
    have f := factor12 r p q hr v
    rw [he', add_sub_cancel_left] at f
    have hpos : 0 < (p:ℝ)/q - (r-1) := by
      by_contra! hc
      have h := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (q:ℝ)))
        (show 0 ≤ (p:ℝ)/q + 1 + r by positivity)
      linarith
    rw [abs_sub_comm, abs_of_pos hpos, lt_div_iff₀ (by positivity)]
    refine lt_of_lt_of_eq ?_ f
    change _ * (2*r * _) < _
    rw [mul_comm (2*r), ← mul_assoc]
    exact mul_lt_mul_of_pos_left (show 2*r < (p:ℝ)/q + 1 + r by linarith) (mul_pos hpos (sq_pos_of_pos v))
  · rintro L ⟨hL,h⟩
    by_contra! hbig
    have hδ : 0 < L - 2*r := sub_pos.mpr hbig
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / (L - 2*r))
    obtain ⟨p,q,_,hq,hcop,happrox⟩ := h (n+1)
    have hq' : 1 < q := by omega
    have v1 : (1:ℝ) < q := by exact_mod_cast hq'
    have v : (0:ℝ) < q := by linarith
    have ne : (p+q)^2 ≠ 3*q^2 := by
      intro he
      have hd : q ∣ (p+q)^2 := he ▸ dvd_mul_of_dvd_right (dvd_pow (dvd_refl q) (by decide)) 3
      have hc := ((Nat.coprime_add_self_left.mpr hcop).pow_left 2).gcd_eq_one
      rw [Nat.gcd_eq_right hd] at hc
      omega
    have bound : 1 ≤ |((p:ℝ)+q)^2 - 3*(q:ℝ)^2| := by
      rcases lt_or_gt_of_ne ne with hl|hl
      · have ha : ((p:ℝ)+q)^2 + 1 ≤ 3*(q:ℝ)^2 := by exact_mod_cast hl
        exact le_trans (by linarith) (neg_le_abs _)
      · have ha : 3*(q:ℝ)^2 + 1 ≤ ((p:ℝ)+q)^2 := by exact_mod_cast hl
        exact le_trans (by linarith) (le_abs_self _)
    rw [← factor12 r p q hr v, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q:ℝ)),
      abs_of_pos (show 0 < (p:ℝ)/q + 1 + r by positivity)] at bound
    rw [abs_sub_comm, lt_div_iff₀ (by positivity), mul_comm L, ← mul_assoc] at happrox
    have hsmall : |(p:ℝ)/q - (r-1)| < L - 2*r := by
      apply lt_of_mul_lt_mul_right _ v.le
      have hlarge : 1 < (L - 2*r) * q := by
        rw [mul_comm, ← div_lt_iff₀ hδ]
        exact lt_trans hn (by exact_mod_cast (show n < q by omega))
      refine lt_trans (lt_of_le_of_lt ?_ happrox) hlarge
      rw [mul_assoc]
      have hle := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) (sq_nonneg (q:ℝ))
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have hfin : (p:ℝ)/q + 1 + r ≤ L := by linarith [(abs_lt.mp hsmall).2]
    exact (not_lt_of_ge bound) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfin
      (by positivity)) happrox)

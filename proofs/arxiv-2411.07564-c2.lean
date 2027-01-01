import OMAStatements.S_arxiv_2411_07564_c2
import Mathlib

namespace Plate
open OMA.S_arxiv_2411_07564_c2

private noncomputable def c (ν : ℝ) (k : ℕ) : ℝ := 1 / ((k.factorial : ℝ) * Real.Gamma (ν + k + 1))

private noncomputable def S (ν y : ℝ) : ℝ := ∑' k : ℕ, c ν k * y ^ k

private lemma gpos {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) : 0 < Real.Gamma (ν + k + 1) :=
  Real.Gamma_pos_of_pos (by positivity)

private lemma gmono {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) : Real.Gamma (ν + 1) ≤ Real.Gamma (ν + k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : Real.Gamma (ν + (n + 1 : ℕ) + 1) = (ν + n + 1) * Real.Gamma (ν + n + 1) := by
      rw [← Real.Gamma_add_one (by positivity)]; push_cast; ring_nf
    rw [h1]
    have := gpos h n
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg (add_nonneg h hn) this.le]

private lemma cpos {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) : 0 < c ν k := by
  have := gpos h k
  unfold c; positivity

private lemma cle {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) : c ν k ≤ (Real.Gamma (ν + 1))⁻¹ * (1 / k.factorial) := by
  have h1 := gmono h k
  have h0 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [c, ← one_div, div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private lemma summ {ν : ℝ} (h : 0 ≤ ν) (y : ℝ) : Summable (fun k : ℕ => c ν k * y ^ k) := by
  apply Summable.of_norm_bounded
    (g := fun k : ℕ => (Real.Gamma (ν + 1))⁻¹ * (|y| ^ k / k.factorial))
    ((Real.summable_pow_div_factorial |y|).mul_left _)
  intro k
  rw [norm_mul, Real.norm_of_nonneg (cpos h k).le, norm_pow, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right (cle h k) (pow_nonneg (abs_nonneg y) k)
  calc _ ≤ _ := this
    _ = _ := by ring

private lemma csucc {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) : c ν (k + 1) * (k + 1) = c (ν + 1) k := by
  have := gpos (ν := ν + 1) (by linarith) k
  have e : ν + ((k + 1 : ℕ) : ℝ) + 1 = ν + 1 + k + 1 := by push_cast; ring
  unfold c
  rw [e, Nat.factorial_succ]; push_cast
  field_simp

private lemma crec {ν : ℝ} (h : 0 ≤ ν) (k : ℕ) :
    c ν (k + 1) = (ν + 1) * c (ν + 1) (k + 1) + c (ν + 2) k := by
  have h2 := gpos (ν := ν + 2) (by linarith) k
  have e : ν + ((k + 1 : ℕ) : ℝ) + 1 = ν + k + 2 := by push_cast; ring
  have e1 : ν + 1 + ((k + 1 : ℕ) : ℝ) + 1 = ν + 2 + k + 1 := by push_cast; ring
  have hk : (0 : ℝ) ≤ k := by positivity
  have hp : 0 < ν + k + 2 := by linarith
  have e2 : Real.Gamma (ν + 2 + k + 1) = (ν + k + 2) * Real.Gamma (ν + k + 2) := by
    rw [← Real.Gamma_add_one hp.ne']; ring_nf
  have h3 : 0 < Real.Gamma (ν + k + 2) := Real.Gamma_pos_of_pos hp
  unfold c
  rw [e, e1, e2, Nat.factorial_succ]; push_cast
  field_simp
  ring

private lemma crec0 {ν : ℝ} (h : 0 ≤ ν) : c ν 0 = (ν + 1) * c (ν + 1) 0 := by
  have h3 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hp : 0 < ν + 1 := by linarith
  have e2 : Real.Gamma (ν + 1 + 1) = (ν + 1) * Real.Gamma (ν + 1) := Real.Gamma_add_one hp.ne'
  unfold c
  simp only [Nat.factorial_zero, Nat.cast_zero, add_zero, Nat.cast_one, one_mul]
  rw [e2]; field_simp

private lemma Srec {ν : ℝ} (h : 0 ≤ ν) (y : ℝ) :
    S ν y = (ν + 1) * S (ν + 1) y + y * S (ν + 2) y := by
  have h1 : 0 ≤ ν + 1 := by linarith
  have h2 : 0 ≤ ν + 2 := by linarith
  have s0 := (summ h y); have s1 := summ h1 y; have s2 := summ h2 y
  unfold S
  rw [s0.tsum_eq_zero_add, s1.tsum_eq_zero_add, mul_add, ← tsum_mul_left, ← tsum_mul_left, add_assoc,
    ← Summable.tsum_add (((summable_nat_add_iff 1).2 s1).mul_left _) (s2.mul_left _)]
  congr 1
  · rw [crec0 h]; ring
  · apply tsum_congr; intro k; rw [crec h]; ring

private lemma Spos {ν y : ℝ} (h : 0 ≤ ν) (hy : 0 < y) : 0 < S ν y :=
  (summ h y).tsum_pos (fun k => (mul_pos (cpos h k) (pow_pos hy k)).le) 0
    (mul_pos (cpos h 0) (pow_pos hy 0))

private lemma Sderiv {ν : ℝ} (h : 0 ≤ ν) (y : ℝ) : HasDerivAt (S ν) (S (ν + 1) y) y := by
  have h1 : 0 ≤ ν + 1 := by linarith
  set M := |y| + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have key : HasDerivAt (fun z => ∑' k : ℕ, c ν k * z ^ k)
      (∑' k : ℕ, c ν k * (k * y ^ (k - 1))) y := by
    have hu : Summable (fun k : ℕ => c ν k * (k * M ^ (k - 1))) := by
      rw [← summable_nat_add_iff 1]
      refine (summ h1 M).congr fun k => ?_
      rw [← csucc h, Nat.add_sub_cancel]; push_cast; ring
    suffices hb : ∀ (k : ℕ) (z : ℝ), z ∈ Metric.ball (0 : ℝ) M →
        ‖c ν k * (k * z ^ (k - 1))‖ ≤ c ν k * (k * M ^ (k - 1)) by
      have hpos : (0 : ℝ) < M := by positivity
      exact hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (z : ℝ) => c ν k * z ^ k)
        (g' := fun (k : ℕ) (z : ℝ) => c ν k * (k * z ^ (k - 1))) (t := Metric.ball 0 M)
        hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
        (fun k z _ => (hasDerivAt_pow k z).const_mul _) hb
        (Metric.mem_ball_self hpos) (summ h 0) (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)
    intro k z hz
    rw [norm_mul, Real.norm_of_nonneg (cpos h k).le, norm_mul, norm_pow, Real.norm_natCast]
    have : ‖z‖ ≤ M := by simpa using (mem_ball_zero_iff.1 hz).le
    gcongr
    exact (cpos h k).le
  change HasDerivAt (fun z => ∑' k : ℕ, c ν k * z ^ k) _ y
  refine key.congr_deriv ?_
  have hs : Summable (fun k : ℕ => c ν k * (k * y ^ (k - 1))) := by
    rw [← summable_nat_add_iff 1]
    refine (summ h1 y).congr fun k => ?_
    rw [← csucc h, Nat.add_sub_cancel]; push_cast; ring
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  unfold S
  apply tsum_congr; intro k
  rw [← csucc h, Nat.add_sub_cancel]; push_cast; ring

private lemma notallzero {Y ν : ℝ} (hY : 0 < Y) (h : 0 ≤ ν) (hz : ∀ n : ℕ, S (ν + n) (-Y) = 0) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp Y)
  set μ := ν + n with hμ
  have hm : 0 ≤ μ := by positivity
  have hg : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : 0 ≤ μ + 1 := by linarith
  have h0 := hz n
  rw [← hμ] at h0
  unfold S at h0
  rw [(summ hm _).tsum_eq_zero_add] at h0
  have hb : ‖∑' k : ℕ, c μ (k + 1) * (-Y) ^ (k + 1)‖ ≤ ((μ + 1) * Real.Gamma (μ + 1))⁻¹ * Real.exp Y := by
    have hE : HasSum (fun k : ℕ => Y ^ k / k.factorial) (Real.exp Y) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp Y
    have hE' : Summable (fun k : ℕ => Y ^ (k + 1) / (k + 1).factorial) :=
      (summable_nat_add_iff (f := fun k : ℕ => Y ^ k / k.factorial) 1).2 hE.summable
    have hle : ∑' k : ℕ, Y ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp Y := by
      rw [← hE.tsum_eq, hE.summable.tsum_eq_zero_add]
      simp
    refine le_trans (tsum_of_norm_bounded (hE'.hasSum.mul_left (((μ + 1) * Real.Gamma (μ + 1))⁻¹)) ?_)
      (mul_le_mul_of_nonneg_left hle (by positivity))
    intro k
    rw [norm_mul, Real.norm_of_nonneg (cpos hm _).le, norm_pow, norm_neg, Real.norm_of_nonneg hY.le]
    have e : μ + ((k + 1 : ℕ) : ℝ) + 1 = μ + 1 + k + 1 := by push_cast; ring
    have g1 := gmono h1 k
    rw [Real.Gamma_add_one (by linarith : μ + 1 ≠ 0)] at g1
    have hc : c μ (k + 1) ≤ ((μ + 1) * Real.Gamma (μ + 1))⁻¹ * (1 / (k + 1).factorial) := by
      rw [c, e, ← one_div, div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by positivity)
      rw [mul_comm]; gcongr
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hY.le _)
      _ = _ := by ring
  have e0 : c μ 0 * (-Y) ^ 0 = (Real.Gamma (μ + 1))⁻¹ := by simp [c]
  rw [e0] at h0
  have h5 : ‖∑' k : ℕ, c μ (k + 1) * (-Y) ^ (k + 1)‖ = (Real.Gamma (μ + 1))⁻¹ := by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [h5, mul_inv, mul_assoc] at hb
  have h6 : (μ + 1)⁻¹ * Real.exp Y < 1 := by
    rw [inv_mul_lt_iff₀ (by linarith)]
    linarith
  have h7 : 0 < (Real.Gamma (μ + 1))⁻¹ := by positivity
  nlinarith

private lemma nocommon {Y ν : ℝ} (hY : 0 < Y) (h : 0 ≤ ν) (h0 : S ν (-Y) = 0) (h1 : S (ν + 1) (-Y) = 0) :
    False := by
  refine notallzero hY h (fun n => ?_)
  have : S (ν + n) (-Y) = 0 ∧ S (ν + n + 1) (-Y) = 0 := by
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have r := Srec (ν := ν + n) (by positivity) (-Y)
      have e : ν + ((n + 1 : ℕ) : ℝ) = ν + n + 1 := by push_cast; ring
      have e' : ν + n + 1 + 1 = ν + n + 2 := by ring
      rw [e, e']
      refine ⟨ih.2, ?_⟩
      rw [ih.1, ih.2] at r
      have : Y * S (ν + n + 2) (-Y) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hY.ne'
  exact this.1

private noncomputable def A (ν Y : ℝ) : ℝ := S ν (-Y) * S (ν + 1) Y + S ν Y * S (ν + 1) (-Y)

private lemma gap1 {Y ν : ℝ} (hY : 0 < Y) (h : 0 ≤ ν) (h0 : A ν Y = 0) (h1 : A (ν + 1) Y = 0) : False := by
  have r := Srec h (-Y); have r' := Srec h Y
  have q0 := Spos h hY
  have q1 := Spos (ν := ν + 1) (by linarith) hY
  unfold A at h0 h1
  rw [show ν + 1 + 1 = ν + 2 by ring] at h1
  have k : S (ν + 1) (-Y) * S ν Y = 0 := by
    linear_combination (1 / 2) * h0 + (Y / 2) * h1 - (1 / 2) * S (ν + 1) Y * r + (1 / 2) * S (ν + 1) (-Y) * r'
  have p1 := (mul_eq_zero.1 k).resolve_right q0.ne'
  rw [p1] at h0
  have p0 : S ν (-Y) = 0 := by
    have : S ν (-Y) * S (ν + 1) Y = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right q1.ne'
  exact nocommon hY h p0 p1

private lemma gap2 {Y ν : ℝ} (hY : 0 < Y) (h : 0 ≤ ν) (h0 : A ν Y = 0) (h2 : A (ν + 2) Y = 0) : False := by
  have hν1 : 0 ≤ ν + 1 := by linarith
  have r := Srec h (-Y); have r' := Srec h Y
  have s := Srec hν1 (-Y); have s' := Srec hν1 Y
  have q0 := Spos h hY
  have q1 := Spos hν1 hY
  have q2 := Spos (ν := ν + 2) (by linarith) hY
  unfold A at h0 h2
  rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 2 + 1 by ring] at s s'
  -- the intermediate cross product
  have a1 : S (ν + 1) (-Y) * S (ν + 2) Y + S (ν + 1) Y * S (ν + 2) (-Y) = 2 * S (ν + 2) (-Y) * S (ν + 1) Y := by
    linear_combination (-Y) * h2 + S (ν + 2) Y * s - S (ν + 2) (-Y) * s'
  have a2 : S ν (-Y) * S (ν + 1) Y + S ν Y * S (ν + 1) (-Y)
      - Y * (S (ν + 1) (-Y) * S (ν + 2) Y + S (ν + 1) Y * S (ν + 2) (-Y)) = 2 * S (ν + 1) Y * S ν (-Y) := by
    linear_combination S (ν + 1) (-Y) * r' - S (ν + 1) Y * r
  have a3 : S (ν + 1) Y * ((ν + 1) * S (ν + 1) (-Y)) = 0 := by
    linear_combination (1 / 2) * h0 - (Y / 2) * a1 - (1 / 2) * a2 - S (ν + 1) Y * r
  have p1 : S (ν + 1) (-Y) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 a3).resolve_left q1.ne')).resolve_left (by linarith)
  rw [p1] at a1
  have p2 : S (ν + 2) (-Y) = 0 := by
    have : S (ν + 1) Y * S (ν + 2) (-Y) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left q1.ne'
  exact nocommon hY hν1 p1 (by rw [show ν + 1 + 1 = ν + 2 by ring]; exact p2)

private lemma J_eq (ν x : ℝ) : besselJ ν x = (x / 2) ^ ν * S ν (-(x / 2) ^ 2) := by
  unfold besselJ S c
  congr 1; apply tsum_congr; intro k
  rw [neg_pow ((x / 2) ^ 2), pow_mul]; ring

private lemma I_eq (ν x : ℝ) : besselI ν x = (x / 2) ^ ν * S ν ((x / 2) ^ 2) := by
  unfold besselI S c
  congr 1; apply tsum_congr; intro k
  rw [pow_mul]

private lemma Jd {ν x : ℝ} (h : 0 ≤ ν) (hx : 0 < x) :
    HasDerivAt (besselJ ν) (ν / x * besselJ ν x - (x / 2) ^ ν * (x / 2) * S (ν + 1) (-(x / 2) ^ 2)) x := by
  have hf : besselJ ν = fun x => (x / 2) ^ ν * S ν (-(x / 2) ^ 2) := funext (J_eq ν)
  have d0 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have d1 := d0.rpow_const (p := ν) (Or.inl (by positivity))
  have d2 := (Sderiv h (-(x / 2) ^ 2)).comp x ((d0.pow 2).neg)
  rw [J_eq, hf]
  refine (d1.mul d2).congr_deriv ?_
  rw [Real.rpow_sub_one (by positivity)]
  simp
  field_simp
  ring

private lemma Id {ν x : ℝ} (h : 0 ≤ ν) (hx : 0 < x) :
    HasDerivAt (besselI ν) (ν / x * besselI ν x + (x / 2) ^ ν * (x / 2) * S (ν + 1) ((x / 2) ^ 2)) x := by
  have hf : besselI ν = fun x => (x / 2) ^ ν * S ν ((x / 2) ^ 2) := funext (I_eq ν)
  have d0 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have d1 := d0.rpow_const (p := ν) (Or.inl (by positivity))
  have d2 := (Sderiv h ((x / 2) ^ 2)).comp x (d0.pow 2)
  rw [I_eq, hf]
  refine (d1.mul d2).congr_deriv ?_
  rw [Real.rpow_sub_one (by positivity)]
  simp
  field_simp

private lemma W_eq {ν w : ℝ} (h : 0 ≤ ν) (hw : 0 < w) :
    deriv (besselI ν) w * besselJ ν w - besselI ν w * deriv (besselJ ν) w
      = ((w / 2) ^ ν) ^ 2 * (w / 2) * A ν ((w / 2) ^ 2) := by
  rw [(Id h hw).deriv, (Jd h hw).deriv, I_eq, J_eq, A]; ring

private lemma clamped_iff {d l : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : 0 < w) :
    0 ≤ order d l ∧ (Clamped d l w ↔
      deriv (besselI (order d l)) w * besselJ (order d l) w
        - besselI (order d l) w * deriv (besselJ (order d l)) w = 0) := by
  have hν : 0 ≤ order d l := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hl : (0 : ℝ) ≤ l := by positivity
    unfold order; linarith
  refine ⟨hν, ?_⟩
  have hI : 0 < besselI (order d l) w := by
    rw [I_eq]; exact mul_pos (by positivity) (Spos hν (by positivity))
  have v1 : ∀ a b, radial d l w a b 1 = a * besselJ (order d l) w + b * besselI (order d l) w := by
    intro a b; simp [radial]
  have dr : ∀ a b, deriv (radial d l w a b) 1 = (1 - (d : ℝ) / 2) * radial d l w a b 1
      + w * (a * deriv (besselJ (order d l)) w + b * deriv (besselI (order d l)) w) := by
    intro a b
    have d0 : HasDerivAt (fun r : ℝ => w * r) w 1 := by simpa using (hasDerivAt_id (1 : ℝ)).const_mul w
    have hJ := (Jd hν hw).differentiableAt.hasDerivAt
    have hI' := (Id hν hw).differentiableAt.hasDerivAt
    have hJ2 : HasDerivAt (fun r => besselJ (order d l) (w * r)) (deriv (besselJ (order d l)) w * w) 1 :=
      HasDerivAt.comp (h₂ := besselJ (order d l)) (1 : ℝ) (by rw [mul_one]; exact hJ) d0
    have hI2 : HasDerivAt (fun r => besselI (order d l) (w * r)) (deriv (besselI (order d l)) w * w) 1 :=
      HasDerivAt.comp (h₂ := besselI (order d l)) (1 : ℝ) (by rw [mul_one]; exact hI') d0
    have dp := Real.hasDerivAt_rpow_const (x := 1) (p := 1 - (d : ℝ) / 2) (Or.inl one_ne_zero)
    have := (dp.mul ((hJ2.const_mul a).add (hI2.const_mul b))).deriv
    rw [v1]
    refine Eq.trans this ?_
    simp
    ring
  constructor
  · rintro ⟨a, b, hab, h1, h2⟩
    rw [dr, h1, mul_zero, zero_add] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left hw.ne'
    rw [v1] at h1
    by_contra hne
    apply hab
    set P := besselJ (order d l) w
    set Q := besselI (order d l) w
    set P' := deriv (besselJ (order d l)) w
    set Q' := deriv (besselI (order d l)) w
    have ha : a * (Q' * P - Q * P') = 0 := by linear_combination Q' * h1 - Q * h3
    have hb : b * (Q' * P - Q * P') = 0 := by linear_combination P * h3 - P' * h1
    rw [(mul_eq_zero.1 ha).resolve_right hne, (mul_eq_zero.1 hb).resolve_right hne]
  · intro hW
    refine ⟨besselI (order d l) w, -besselJ (order d l) w, ?_, ?_, ?_⟩
    · intro h; exact hI.ne' (Prod.ext_iff.1 h).1
    · rw [v1]; ring
    · rw [dr, v1]; linear_combination (-w) * hW

private lemma clampedA {d l : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : 0 < w) (h : Clamped d l w) :
    A (order d l) ((w / 2) ^ 2) = 0 := by
  have h1 := (clamped_iff (l := l) hd hw).2.1 h
  rw [W_eq (clamped_iff (l := l) hd hw).1 hw] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

end Plate

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_07564_c2.main := by
  intro d hd w hw
  refine ⟨?_, fun l => (Plate.clamped_iff hd hw).2⟩
  rintro l l' hl hl' ⟨h, h'⟩
  have a := Plate.clampedA hd hw h
  have b := Plate.clampedA hd hw h'
  have hν := (Plate.clamped_iff (l := l) hd hw).1
  have hY : 0 < (w / 2) ^ 2 := by positivity
  obtain rfl | rfl : l' = l + 1 ∨ l' = l + 2 := by omega
  · refine Plate.gap1 hY hν a ?_
    convert b using 2
    unfold OMA.S_arxiv_2411_07564_c2.order; push_cast; ring
  · refine Plate.gap2 hY hν a ?_
    convert b using 2
    unfold OMA.S_arxiv_2411_07564_c2.order; push_cast; ring
